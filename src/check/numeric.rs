//! The independent check of guaranteed numbers. It shares only the question and answer types with
//! `numeric.rs`, and no arithmetic, series or log 2. It works out e^x alone, by halving x until it is tiny and then squaring, and turns every other claim into one about e^x.

use std::cell::RefCell;
use std::collections::BTreeMap;

use super::*;
use crate::numeric::{Answer, Bounds, End, Format, Function, Given, Inputs, Part, Question};

mod walk;
pub use walk::{check_compare_calls, check_expr_calls, check_expr_calls_error, CmpSide};

/// Bits kept after each squaring.
const KEEP: u64 = 256;
/// A halved x is at most 2^-80.
const TINY: i64 = 80;
/// Above 2^39, e^x is not worked out.
const VAST: i64 = 40;
/// The exponent of an upper end that nothing is known about.
const NO_END: i64 = i64::MAX / 4;

/// What a claim turned out to be; the worst of several is the largest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Claim {
    True,
    Unsure,
    False,
}
use Claim::{False, True, Unsure};

impl From<bool> for Claim {
    fn from(ok: bool) -> Claim {
        if ok { True } else { False }
    }
}

/// n/d, with d above 0.
pub(super) type Q = (Big, Big);

pub(super) fn one() -> Big {
    Big::of_u64(1)
}

pub(super) fn shl(m: &Big, k: i64) -> Big {
    let mut mag = m.mag.clone();
    shl_limbs(&mut mag, k as u64);
    Big { neg: m.neg, mag }
}

pub(super) fn size(m: &Big) -> Big {
    Big { neg: false, mag: m.mag.clone() }
}

/// x − y.
pub(super) fn less(x: &Q, y: &Q) -> Q {
    if x.1 == y.1 {
        return (x.0.add(&y.0.clone().neg()), x.1.clone());
    }
    let two = |d: &Big| d.mag.split_last().is_some_and(|(top, rest)| top.is_power_of_two() && rest.iter().all(|&l| l == 0));
    if two(&x.1) && two(&y.1) {
        // floats, and a hopeless class's 2^-14400
        let (i, j) = (x.1.bits() as i64, y.1.bits() as i64);
        let k = i.max(j);
        return (shl(&x.0, k - i).add(&shl(&y.0, k - j).neg()), if i > j { x.1.clone() } else { y.1.clone() });
    }
    (x.0.mul(&y.1).add(&y.0.mul(&x.1).neg()), x.1.mul(&y.1))
}

/// x·2^e against y·2^f, for x and y at least 0.
pub(super) fn cmp(x: &Big, e: i64, y: &Big, f: i64) -> Ordering {
    if x.is_zero() || y.is_zero() {
        return y.is_zero().cmp(&x.is_zero());
    }
    (x.bits() as i64 + e).cmp(&(y.bits() as i64 + f)).then_with(|| {
        let k = e.min(f);
        cmp_limbs(&shl(x, e - k).mag, &shl(y, f - k).mag)
    })
}

// ------------------------------------------------------------------ values at least 0, between two ends of 256 bits

/// m·2^e, with m ≥ 0.
#[derive(Clone)]
pub(super) struct F {
    m: Big,
    e: i64,
}

pub(super) type Pair = [F; 2];

/// m·2^e to 256 bits, rounded one way.
fn cut(m: &Big, e: i64, up: bool) -> F {
    let k = m.bits().saturating_sub(KEEP);
    let mut q = m.clone();
    if k > 0 {
        shr_limbs(&mut q.mag, k);
        if up && trailing_zeros_limbs(&m.mag) < k {
            q = q.add(&one());
        }
    }
    F { m: q, e: e + k as i64 }
}

pub(super) fn exactly(m: &Big) -> Pair {
    [false, true].map(|up| cut(m, 0, up))
}

pub(super) fn product(x: &Pair, y: &Pair) -> Pair {
    [cut(&x[0].m.mul(&y[0].m), x[0].e + y[0].e, false), cut(&x[1].m.mul(&y[1].m), x[1].e + y[1].e, true)]
}

/// n/d, for n at least 0.
pub(super) fn ratio(n: &Big, d: &Big) -> Pair {
    let k = (KEEP as i64 + d.bits() as i64 - n.bits() as i64).max(0);
    let top = shl(n, k);
    let q = if *d == one() { top.clone() } else { Big { neg: false, mag: div_exact_limbs(&top.mag, &d.mag) } };
    let above = if q.mul(d) == top { q.clone() } else { q.add(&one()) };
    [cut(&q, -k, false), cut(&above, -k, true)]
}

pub(super) fn times(x: &Pair, m: &Big, e: i64) -> Pair {
    [(&x[0], false), (&x[1], true)].map(|(x, up)| cut(&x.m.mul(m), x.e + e, up))
}

pub(super) fn plus(x: &Pair, y: &Pair) -> Pair {
    let add = |x: &F, y: &F, up| {
        if x.m.is_zero() || y.m.is_zero() {
            return if x.m.is_zero() { y.clone() } else { x.clone() };
        }
        let (x, y) = if x.m.bits() as i64 + x.e >= y.m.bits() as i64 + y.e { (x, y) } else { (y, x) };
        // the larger with all its 256 bits, and some to spare
        let room = 2 * KEEP as i64 - x.m.bits() as i64;
        let (m, e) = (shl(&x.m, room), x.e - room);
        if y.m.bits() as i64 + y.e < e {
            return cut(&if up { m.add(&one()) } else { m }, e, up);
        }
        let k = e.min(y.e);
        cut(&shl(&m, e - k).add(&shl(&y.m, y.e - k)), k, up)
    };
    [add(&x[0], &y[0], false), add(&x[1], &y[1], true)]
}

/// Whether x ≤ y (`at_most`), or x ≥ y.
pub(super) fn order(x: &Pair, y: &Pair, at_most: bool) -> Claim {
    let (x, y) = if at_most { (x, y) } else { (y, x) };
    if cmp(&x[1].m, x[1].e, &y[0].m, y[0].e).is_le() {
        True
    } else if cmp(&x[0].m, x[0].e, &y[1].m, y[1].e).is_gt() {
        False
    } else {
        Unsure
    }
}

/// Bounds on e^x, or on e^−x if `neg`, for x at least 0; or on e^x − 1 (`less_one`).
///
/// With t = x/2^s ≤ 2^-80 the terms missing after t² add up to less than t³/4, so
/// 1 + t + t²/2 ≤ e^t ≤ 1 + t + t²/2 + t³/4 and 1 − t + t²/2 − t³/4 ≤ e^−t ≤ 1 − t + t²/2. Squaring s times gives e^x.
pub(super) fn exp(neg: bool, x: &Pair, less_one: bool) -> Pair {
    let large = x[1].m.bits() as i64 + x[1].e; // x < 2^large, or x is 0
    // an upper end of 0 is never vast, whatever its exponent says
    if !x[1].m.is_zero() && large > VAST {
        // x is above 2^(VAST − 2), and e^x above 2^x
        let x = 1 << (VAST - 2);
        return if neg { [F { m: Big::zero(), e: 0 }, F { m: one(), e: -x }] } else { [F { m: one(), e: x }, F { m: one(), e: NO_END }] };
    }
    let s = if x[1].m.is_zero() { 0 } else { (large + TINY).max(0) };
    let t = x.clone().map(|x| F { e: if x.m.is_zero() { 0 } else { x.e - s }, m: x.m });
    // the polynomial in t = m·2^-g, in units of 2^(−3g − 2)
    let near = |t: &F, cubic: bool, up: bool| {
        let g = -t.e;
        let square = t.m.mul(&t.m);
        let mut odd = shl(&t.m, 2 * g + 2);
        if cubic {
            odd = odd.add(&square.mul(&t.m));
        }
        let mut v = shl(&square, g + 1).add(&if neg { odd.neg() } else { odd });
        if !less_one || s > 0 {
            v = v.add(&shl(&one(), 3 * g + 2));
        }
        cut(&v, -3 * g - 2, up)
    };
    // e^−t falls as t grows
    let mut v = if neg { [near(&t[1], true, false), near(&t[0], false, true)] } else { [near(&t[0], false, false), near(&t[1], true, true)] };
    for (v, up) in v.iter_mut().zip([false, true]) {
        for _ in 0..s {
            *v = cut(&v.m.mul(&v.m), 2 * v.e, up);
        }
        if less_one && s > 0 {
            // above 2^256 a whole unit is more than the 1
            let unit = shl(&one(), (-v.e).max(0));
            if v.e <= 0 || !up {
                v.m = v.m.add(&unit.neg());
            }
        }
    }
    v
}

// ------------------------------------------------------------------ the question

/// The bits written after `f32:` and the like.
pub(super) fn raw(text: &str) -> Option<(Format, u64)> {
    let (name, hex) = text.split_once(':')?;
    let f = match name {
        "f16" => Format::F16,
        "bf16" => Format::Bf16,
        "f32" => Format::F32,
        "f64" => Format::F64,
        _ => return None,
    };
    let digits = hex.chars().map(|c| c.to_digit(16)).collect::<Option<Vec<u32>>>()?;
    (digits.len() * 4 == shape_bits(f)).then(|| (f, digits.iter().fold(0, |b, &d| b << 4 | d as u64)))
}

pub(super) fn shape_bits(f: Format) -> usize {
    match f {
        Format::F16 | Format::Bf16 => 16,
        Format::F32 => 32,
        Format::F64 => 64,
    }
}

/// How many bits a float keeps after its leading one, and the power of two its smallest normal number has.
fn fields(f: Format) -> (u32, i64) {
    match f {
        Format::F16 => (10, -14),
        Format::Bf16 => (7, -126),
        Format::F32 => (23, -126),
        Format::F64 => (52, -1022),
    }
}

/// The value of a float without its sign: 1.part·2^(power − bias), or 0.part at the smallest power. Infinity's bits give the first number that is too large.
pub(super) fn value(f: Format, size: u64) -> Q {
    let (kept, normal) = fields(f);
    let (power, part) = (size >> kept, size % (1 << kept));
    let m = Big::of_u64(if power == 0 { part } else { part + (1 << kept) });
    let e = normal - kept as i64 + (power as i64 - 1).max(0);
    (shl(&m, e.max(0)), shl(&one(), (-e).max(0)))
}

/// `nan`, `inf` or `-inf`, or `number` for anything else that could be one.
pub(super) fn plain(text: &str) -> Option<&'static str> {
    let Some((f, bits)) = raw(text) else {
        return Some(match text.to_ascii_lowercase().as_str() {
            "nan" => "nan",
            "inf" | "infinity" => "inf",
            "-inf" | "-infinity" => "-inf",
            _ => "number",
        });
    };
    let (kept, sign) = (fields(f).0, bits >> (shape_bits(f) - 1) == 1);
    let power = (1u64 << (shape_bits(f) as u32 - 1 - kept)) - 1;
    let size = bits & !(1 << (shape_bits(f) - 1));
    Some(match (size >> kept == power, size % (1 << kept), sign) {
        (false, ..) => "number",
        (_, 0, false) => "inf",
        (_, 0, true) => "-inf",
        _ => "nan",
    })
}

thread_local! {
    /// The last few large powers of ten: classes that cannot be decided need the same ones over and over. `bounded` starts with none, so that a verdict never
    /// depends on the question before.
    pub(super) static KEPT: RefCell<Vec<(u64, Big)>> = const { RefCell::new(Vec::new()) };
}

fn power_of_ten(k: u64) -> Big {
    if k < 300 {
        return big_pow(&Big::of_u64(10), k);
    }
    if let Some(x) = KEPT.with_borrow(|p| p.iter().find(|p| p.0 == k).map(|p| p.1.clone())) {
        return x;
    }
    let x = big_pow(&Big::of_u64(10), k);
    KEPT.with_borrow_mut(|p| {
        p.truncate(15);
        p.insert(0, (k, x.clone()));
    });
    x
}

/// A number as written, moved `side` half units of its last digit.
pub(super) fn number(text: &str, side: i8) -> Option<Q> {
    if let Some((f, bits)) = raw(text).filter(|_| side == 0 && plain(text) == Some("number")) {
        let sign = 1 << (shape_bits(f) - 1);
        let (n, d) = value(f, bits & !sign);
        return Some((if bits & sign == 0 { n } else { n.neg() }, d));
    }
    let (neg, t) = text.strip_prefix('-').map_or((false, text), |t| (true, t));
    let whole = |s: &str| (!s.is_empty() && s.bytes().all(|c| c.is_ascii_digit())).then(|| Big::of_digits(&s.bytes().rev().map(|c| c - b'0').collect::<Vec<u8>>()));
    let signed = |n: Big| if neg { n.neg() } else { n };
    if let Some((n, d)) = t.split_once('/') {
        let d = whole(d).filter(|d| side == 0 && !d.is_zero())?;
        return Some((signed(whole(n)?), d));
    }
    let (m, e) = t.split_once(['e', 'E']).unwrap_or((t, "0"));
    let (i, f) = m.split_once('.').unwrap_or((m, ""));
    let k = e.parse().ok().filter(|k: &i64| k.unsigned_abs() < 40_000)? - f.len() as i64;
    let (mut n, mut d) = (signed(whole(&format!("{i}{f}"))?), one());
    if side != 0 {
        d = Big::of_u64(2);
        n = n.mul(&d).add(&Big::of_i64(side as i64));
    }
    let tens = power_of_ten(k.unsigned_abs());
    Some(if k >= 0 { (n.mul(&tens), d) } else { (n, d.mul(&tens)) })
}

pub(super) fn masked(text: &str) -> bool {
    plain(text) == Some("-inf")
}

/// The total of the losses, or of their sizes.
pub(super) fn total(losses: &[&str], side: i8, sizes: bool) -> Option<Q> {
    // one sum for each bottom; a fraction is refused, so there are few
    let mut sums: BTreeMap<Vec<u32>, Big> = BTreeMap::new();
    for t in losses {
        let (n, d) = number(t, side).filter(|_| !t.contains('/'))?;
        let sum = sums.entry(d.mag).or_insert_with(Big::zero);
        *sum = sum.add(&if sizes { size(&n) } else { n });
    }
    let negative = |(d, n): (Vec<u32>, Big)| (n.neg(), Big { neg: false, mag: d });
    Some(sums.into_iter().map(negative).fold((Big::zero(), one()), |sum, x| less(&sum, &x)))
}

/// What an answer is checked against: the question with every number at one end of its rounding.
enum At {
    Number(Q),
    /// The class's e^logit, the other classes' and the total, all over the largest other's; and how far it is below that one, if it is.
    Class { own: Pair, rest: Pair, total: Pair, below: Option<Q> },
    /// The product of the probabilities.
    Product(Pair, Pair),
    /// The exact total of the losses.
    Total(Q),
}

/// Every class's e^logit over the largest one's, and their running totals from both ends.
struct Classes<'a> {
    z: &'a [&'a str],
    /// Which way a class's own logit is moved by its rounding. The others go the other way.
    own: i8,
    largest: Q,
    top: usize,
    e: Vec<Pair>,
    before: Vec<Pair>,
    from: Vec<Pair>,
}

/// The loss and 1 − p fall as the class's own logit grows.
fn own_side(part: Part, side: i8) -> i8 {
    if matches!(part, Part::Rest | Part::Loss | Part::LossBits) { -side } else { side }
}

impl<'a> Classes<'a> {
    fn new(z: &'a [&'a str], own: i8) -> Option<Classes<'a>> {
        let x = z.iter().map(|t| if masked(t) { Some(None) } else { number(t, -own).map(Some) }).collect::<Option<Vec<Option<Q>>>>()?;
        let mut top = x.iter().position(|x| x.is_some())?;
        for (i, v) in x.iter().enumerate() {
            if v.as_ref().is_some_and(|v| less(v, x[top].as_ref().unwrap()).0.sign() > 0) {
                top = i;
            }
        }
        let largest = x[top].clone()?;
        let nothing = exactly(&Big::zero());
        // most logits share a few bottoms
        let mut bottoms: Vec<(Big, Pair)> = Vec::new();
        let mut e = Vec::with_capacity(z.len());
        for v in &x {
            let Some(v) = v else {
                e.push(nothing.clone());
                continue;
            };
            let gap = less(&largest, v);
            let known = bottoms.iter().position(|b| b.0 == gap.1).unwrap_or_else(|| {
                bottoms.truncate(63);
                bottoms.push((gap.1.clone(), ratio(&one(), &gap.1)));
                bottoms.len() - 1
            });
            e.push(if gap.0.is_zero() { exactly(&one()) } else { exp(true, &times(&bottoms[known].1, &gap.0, 0), false) });
        }
        let (mut before, mut from) = (vec![nothing.clone()], vec![nothing]);
        for i in 0..e.len() {
            before.push(plus(&before[i], &e[i]));
            from.push(plus(&from[i], &e[e.len() - 1 - i]));
        }
        from.reverse();
        Some(Classes { z, own, largest, top, e, before, from })
    }
    fn at(&self, i: usize) -> Option<At> {
        let text = self.z.get(i).filter(|t| !masked(t))?;
        let mine = number(text, self.own)?;
        let gap = less(&self.largest, &mine);
        let part = |gap: &Q| exp(!gap.0.neg, &ratio(&size(&gap.0), &gap.1), false);
        let far = self.own != 0 && gap.0.bits() > gap.1.bits() + 20;
        if far && i != self.top && gap.0.neg {
            // rounding lifts this logit far above the others, so they are measured from it
            let own = exactly(&one());
            let rest = product(&plus(&self.before[i], &self.from[i + 1]), &exp(true, &ratio(&size(&gap.0), &gap.1), false));
            return Some(At::Class { total: plus(&own, &rest), own, rest, below: None });
        }
        if far && i == self.top {
            // rounding moves the largest logit so far that a new one must be found
            let mut others = Vec::new();
            for (_, t) in self.z.iter().enumerate().filter(|(j, t)| *j != i && !masked(t)) {
                others.push(number(t, -self.own)?);
            }
            let largest = others.iter().fold(&mine, |m, x| if less(x, m).0.sign() > 0 { x } else { m });
            let below = less(largest, &mine);
            let rest = others.iter().fold(exactly(&Big::zero()), |sum, x| plus(&sum, &part(&less(largest, x))));
            let own = part(&below);
            return Some(At::Class { total: plus(&own, &rest), own, rest, below: (!below.0.is_zero()).then_some(below) });
        }
        let own = if self.own == 0 { self.e[i].clone() } else { part(&gap) };
        let rest = plus(&self.before[i], &self.from[i + 1]);
        Some(At::Class { total: plus(&own, &rest), own, rest, below: (i != self.top && gap.0.sign() > 0).then_some(gap) })
    }
}

/// `side` −1 is where the answer is lowest, 1 where it is highest.
fn at(q: &Question, side: i8) -> Option<At> {
    match *q {
        Question::Of(f, x) => {
            let x = number(x, side)?;
            if f == Function::Sqrt && x.0.neg && side < 0 {
                return Some(At::Number((Big::zero(), one())));
            }
            let outside = match f {
                Function::Exp => false,
                Function::Sqrt => x.0.neg,
                _ => x.0.sign() <= 0,
            };
            (!outside).then_some(At::Number(x))
        }
        Question::Class(part, z, y) => Classes::new(z, own_side(part, side))?.at(y),
        Question::BitsPerWord(Given::Losses, list, _) => Some(At::Total(total(list, side, false)?)),
        Question::BitsPerWord(Given::Probabilities, list, _) => {
            let (mut top, mut bottom) = (exactly(&one()), exactly(&one()));
            for t in list {
                let (n, d) = number(t, 0)?;
                let possible = !n.neg && cmp_limbs(&n.mag, &d.mag).is_le();
                let (n, d) = number(t, -side).filter(|p| possible && p.0.sign() > 0)?;
                if cmp_limbs(&n.mag, &d.mag).is_lt() {
                    (top, bottom) = (times(&top, &n, 0), times(&bottom, &d, 0));
                }
            }
            Some(At::Product(top, bottom))
        }
    }
}

// ------------------------------------------------------------------ claims

/// An end of an answer: m·2^e, with its sign in m.
pub(super) type Signed = (Big, i64);

pub(super) fn signed(x: &End) -> Option<Signed> {
    // a zero is written with the exponent 0
    (x.m.last() != Some(&0) && !(x.neg && x.m.is_empty()) && !(x.m.is_empty() && x.e != 0) && x.e.unsigned_abs() < 100_000).then(|| (Big { neg: x.neg, mag: x.m.clone() }, x.e as i64))
}

/// The end against the number written in `text`.
fn against((m, e): &Signed, text: &str) -> Option<Ordering> {
    let (n, d) = number(text, 0)?;
    let by_size = cmp(&size(m).mul(&d), *e, &size(&n), 0);
    Some(match (m.neg, n.neg) {
        (false, false) => by_size,
        (true, true) => by_size.reverse(),
        (below, _) => if below { Ordering::Less } else { Ordering::Greater },
    })
}

/// A claim about a value that is at least 0: an end on the other side of 0 is right below it and wrong above it.
fn positive((m, e): &Signed, upper: bool, judge: impl FnOnce(&Big, i64) -> Claim) -> Claim {
    if m.neg || m.is_zero() && !upper { Claim::from(!upper) } else { judge(m, *e) }
}

fn flip((m, e): &Signed) -> Signed {
    (m.clone().neg(), *e)
}

/// log(1 + n/d) against an end, as e^end − 1 against n/d.
fn log(end: &Signed, upper: bool, n: &Pair, d: &Pair) -> Claim {
    positive(end, upper, |m, e| {
        order(&product(&exp(false, &times(&exactly(&one()), m, e), true), d), n, !upper)
    })
}

/// Whether the value (in nats, where the answer is in bits) is at most the end, or at least.
fn claim(q: &Question, at: &At, end: &Signed, upper: bool) -> Claim {
    // a share of the total; none is above 1
    let share = |x: &Pair, total: &Pair, end: &Signed, upper| {
        positive(end, upper, |m, e| if upper && cmp(m, e, &one(), 0).is_ge() { True } else { order(x, &times(total, m, e), upper) })
    };
    match (*q, at) {
        (Question::Of(Function::Exp, _), At::Number(x)) => positive(end, upper, |m, e| order(&exp(x.0.neg, &ratio(&size(&x.0), &x.1), false), &times(&exactly(&one()), m, e), upper)),
        (Question::Of(Function::Sqrt, _), At::Number((n, d))) => positive(end, upper, |m, e| {
            let o = cmp(&m.mul(m).mul(d), 2 * e, n, 0);
            Claim::from(if upper { o.is_ge() } else { o.is_le() })
        }),
        (_, At::Number((n, d))) => {
            let rest = n.add(&d.clone().neg());
            if rest.neg {
                // below 1 the number is turned over, and the sign of its logarithm with it
                log(&flip(end), !upper, &exactly(&rest.neg()), &exactly(n))
            } else {
                log(end, upper, &exactly(&rest), &exactly(d))
            }
        }
        (Question::Class(part, _, y), At::Class { own, rest, total, below }) => {
            let loss = |end: &Signed, upper| match below {
                None => log(end, upper, rest, own),
                // e^(end − below) against the total
                Some((n, d)) => {
                    let (m, e) = end;
                    let x = shl(&m.mul(d), (*e).max(0)).add(&shl(n, (-e).max(0)).neg());
                    order(&exp(x.neg, &times(&ratio(&size(&x), d), &one(), (*e).min(0)), false), total, !upper)
                }
            };
            match part {
                Part::Gradient(t) if t == y => share(rest, total, &flip(end), !upper),
                Part::P | Part::Gradient(_) => share(own, total, end, upper),
                Part::Rest => share(rest, total, end, upper),
                Part::LogP => loss(&flip(end), !upper),
                Part::Loss | Part::LossBits => loss(end, upper),
            }
        }
        (_, At::Product(top, bottom)) => {
            // −log(top/bottom) = log(1 + (bottom − top)/top)
            let take = |x: &F, y: &F, up| {
                let k = x.e.min(y.e);
                let m = shl(&x.m, x.e - k).add(&shl(&y.m, y.e - k).neg());
                cut(&if m.neg { Big::zero() } else { m }, k, up)
            };
            log(end, upper, &[take(&bottom[0], &top[1], false), take(&bottom[1], &top[0], true)], top)
        }
        _ => False,
    }
}

/// Whether b·words·log 2 ≤ w (`at_most`) or ≥ w, for w = (n/d)·2^f: e^(w/(b·words)) against 2.
fn log2_times((b, e): &Signed, words: u64, ((n, d), f): &(Q, i64), at_most: bool) -> Claim {
    if !at_most {
        return log2_times(&(b.clone().neg(), *e), words, &((n.clone().neg(), d.clone()), *f), true);
    }
    if b.sign() <= 0 && n.sign() >= 0 {
        return True;
    }
    if b.sign() >= 0 && n.sign() <= 0 {
        return False;
    }
    let v = exp(false, &times(&ratio(&size(n), &size(b).mul(d).mul(&Big::of_u64(words))), &one(), f - e), false);
    order(&v, &exactly(&Big::of_u64(2)), b.neg)
}

/// `V_PASS` when the true answer is shown to lie between the ends, or to be the exact answer; `V_WRONG` when it is shown not to;
/// `V_ERROR_UNCHECKED` when this method cannot tell.
pub fn check_numeric(q: &Question, inputs: Inputs, answer: &Answer) -> u8 {
    bounded(|| {
        verdict(match answer {
            Answer::Exact(t) => exact(q, inputs, t).map(Claim::from),
            Answer::Infinite(i) => infinite(q, inputs, *i).map(Claim::from),
            Answer::Within(b) => within(q, inputs, b),
        })
    })
}

fn within(q: &Question, inputs: Inputs, b: &Bounds) -> Option<Claim> {
    let rounded = inputs == Inputs::Rounded;
    let low = at(q, -(rounded as i8))?;
    let other = if rounded { Some(at(q, 1)?) } else { None };
    between(q, b, &low, other.as_ref().unwrap_or(&low))
}

/// Whether the answer is at least b's lower end where it is lowest, and at most the upper where it is highest.
fn between(q: &Question, b: &Bounds, low: &At, high: &At) -> Option<Claim> {
    let (lower, upper) = (signed(&b.lower)?, signed(&b.upper)?);
    // what is printed lies on or outside the proved ends
    if against(&lower, &b.shown[0])?.is_lt() || against(&upper, &b.shown[1])?.is_gt() {
        return None;
    }
    between_core(q, &lower, &upper, b.nats.as_ref(), low, high)
}

/// `between` without the test of what is printed: the claims about the two ends alone (and, for an answer in bits, about the nats ends beside
/// them). The numeric walk calls this for every call, with the point of the argument's lower end as `low` and its upper end as `high`.
fn between_core(q: &Question, lower: &Signed, upper: &Signed, nats: Option<&(End, End)>, low: &At, high: &At) -> Option<Claim> {
    let words = match *q {
        Question::Of(Function::Log2, _) | Question::Class(Part::LossBits, ..) => 1,
        Question::BitsPerWord(_, _, words) if words > 0 => words,
        Question::BitsPerWord(..) => return None,
        _ => return Some(claim(q, low, lower, false).max(claim(q, high, upper, true))),
    };
    // an answer in bits: first bounds on the value in nats, then the answer against those
    let (w0, w1) = if let (At::Total(a), At::Total(z)) = (low, high) {
        ((a.clone(), 0), (z.clone(), 0))
    } else {
        let (a, z) = nats?;
        let (a, z) = (signed(a)?, signed(z)?);
        let known = claim(q, low, &a, false).max(claim(q, high, &z, true));
        if known != True {
            return Some(known);
        }
        (((a.0, one()), a.1), ((z.0, one()), z.1))
    };
    let end = |x: &Signed, shows, refutes, at_most| match log2_times(x, words, shows, at_most) {
        True => True,
        _ => log2_times(x, words, refutes, at_most).max(Unsure),
    };
    // an exact total also shows its own end to be wrong
    let (r0, r1) = if matches!(low, At::Total(_)) { (&w0, &w1) } else { (&w1, &w0) };
    Some(end(lower, &w0, r0, true).max(end(upper, &w1, r1, false)))
}

/// k, when x = 2^−k.
fn halvings((n, d): &Q) -> Option<i64> {
    let k = d.bits() as i64 - n.bits() as i64;
    (n.sign() > 0 && cmp(n, k, d, 0).is_eq()).then_some(k)
}

/// How many classes are not masked, and whether their logits are known to be equal.
struct Open(u64, bool);

impl Open {
    fn new(part: Part, z: &[&str], rounded: bool) -> Option<Open> {
        let open = z.iter().filter(|t| !masked(t)).map(|t| number(t, 0)).collect::<Option<Vec<Q>>>()?;
        let target = matches!(part, Part::Gradient(t) if masked(z.get(t)?));
        (!open.is_empty() && !target).then(|| Open(open.len() as u64, !rounded && open.iter().all(|x| less(x, &open[0]).0.is_zero())))
    }
    /// Whether `t` is class y's exact answer.
    fn exact(&self, part: Part, z: &[&str], y: usize, t: &str) -> Option<bool> {
        let (p, r) = number(t, 0).filter(|_| !t.contains(['.', 'e', 'E', ':']))?;
        let is = |n: i64, d: u64| p.mul(&Big::of_u64(d)) == r.mul(&Big::of_i64(n));
        let n = self.0;
        if masked(z.get(y)?) {
            return Some(match part {
                Part::P | Part::Gradient(_) => is(0, 1),
                Part::Rest => is(1, 1),
                _ => false,
            });
        }
        Some((n == 1 || self.1) && match part {
            Part::Gradient(t) if t == y => is(1 - n as i64, n),
            Part::P | Part::Gradient(_) => is(1, n),
            Part::Rest => is(n as i64 - 1, n),
            Part::LossBits => is(n.ilog2() as i64, 1) && n.is_power_of_two(),
            Part::LogP | Part::Loss => n == 1 && is(0, 1),
        })
    }
}

/// `check_numeric` for every class of a softmax: the weakest verdict.
pub fn check_all(part: Part, z: &[&str], inputs: Inputs, answers: &[Answer]) -> u8 {
    bounded(|| {
        let rounded = inputs == Inputs::Rounded;
        let all = || {
            let open = Open::new(part, z, rounded)?;
            let low = Classes::new(z, own_side(part, -(rounded as i8)))?;
            let other = if rounded { Some(Classes::new(z, own_side(part, 1))?) } else { None };
            let mut worst = Claim::from(answers.len() == z.len());
            // classes with the same logit have the same true answer, so the same answer is judged once
            let mut first: BTreeMap<&str, usize> = BTreeMap::new();
            for (i, a) in answers.iter().enumerate() {
                if part != Part::Gradient(i) {
                    let j = *first.entry(z.get(i)?).or_insert(i);
                    if j < i && answers[j] == *a && !matches!(a, Answer::Infinite(_)) {
                        continue;
                    }
                }
                let q = Question::Class(part, z, i);
                worst = worst.max(match a {
                    Answer::Exact(t) => open.exact(part, z, i, t)?.into(),
                    Answer::Infinite(j) => infinite(&q, inputs, *j)?.into(),
                    Answer::Within(b) => {
                        let low = low.at(i)?;
                        let high = other.as_ref().map(|o| o.at(i));
                        between(&q, b, &low, if let Some(h) = &high { h.as_ref()? } else { &low })?
                    }
                });
            }
            Some(worst)
        };
        verdict(all())
    })
}

fn verdict(claim: Option<Claim>) -> u8 {
    match claim.unwrap_or(False) {
        True => V_PASS,
        Unsure => V_ERROR_UNCHECKED,
        False => V_WRONG,
    }
}

fn exact(q: &Question, inputs: Inputs, t: &str) -> Option<bool> {
    let (p, r) = number(t, 0).filter(|_| !t.contains(['.', 'e', 'E']))?;
    let is = |n: i64, d: u64| p.mul(&Big::of_u64(d)) == r.mul(&Big::of_i64(n));
    let rounded = inputs == Inputs::Rounded;
    match *q {
        Question::Of(f, x) => {
            let x = number(x, 0).filter(|_| !rounded)?;
            exact_of(f, &x, &p, &r)
        }
        Question::Class(part, z, y) => Open::new(part, z, rounded)?.exact(part, z, y, t),
        Question::BitsPerWord(given, list, words) => {
            if rounded || list.is_empty() || words == 0 {
                return None;
            }
            if given == Given::Losses {
                return Some(matches!(at(q, 0)?, At::Total((n, _)) if n.is_zero()) && is(0, 1));
            }
            let mut sum = 0;
            for t in list {
                sum += halvings(&number(t, 0)?).filter(|&k| k >= 0)?;
            }
            Some(is(sum, words))
        }
    }
}

/// Whether p/r is the exact answer of `f` at the number x (n/d, which need not be in lowest terms): exp(0) = 1, log(1) = 0, log2 of a power of two,
/// sqrt of a square. `None` for a log2 of a number that is not a power of two.
fn exact_of(f: Function, x: &Q, p: &Big, r: &Big) -> Option<bool> {
    let is = |n: i64, d: u64| p.mul(&Big::of_u64(d)) == r.mul(&Big::of_i64(n));
    Some(match f {
        Function::Exp => x.0.is_zero() && is(1, 1),
        Function::Log => x.0 == x.1 && is(0, 1),
        Function::Log2 => is(-halvings(x)?, 1),
        Function::Sqrt => !p.neg && p.mul(p).mul(&x.1) == r.mul(r).mul(&x.0),
    })
}

fn endless(t: &str) -> bool {
    plain(t) == Some("inf")
}

/// Whether class or word i has probability 0, which makes the loss infinite. Every other word must be one that could be given.
fn infinite(q: &Question, inputs: Inputs, i: usize) -> Option<bool> {
    Some(match *q {
        Question::Class(Part::LogP | Part::Loss | Part::LossBits, z, y) => i == y && masked(z.get(y)?) && z.iter().any(|t| !masked(t)),
        Question::BitsPerWord(Given::Losses, list, _) => endless(list.get(i)?) && list.iter().all(|t| endless(t) || !t.contains('/') && number(t, 0).is_some()),
        Question::BitsPerWord(Given::Probabilities, list, _) => {
            let possible = |t: &&str| number(t, 0).is_some_and(|(n, d)| !n.neg && cmp_limbs(&n.mag, &d.mag).is_le());
            inputs == Inputs::Exact && number(list.get(i)?, 0)?.0.is_zero() && list.iter().all(possible)
        }
        _ => false,
    })
}
