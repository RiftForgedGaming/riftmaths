//! Guaranteed exp, log, square root and softmax numbers: two numbers with the true
//! value between them, about 28 digits alike. No floats and no step-by-step trace; `check::check_numeric` judges every answer by another method.
//!
//! A quantity is a lower and an upper number, each a whole number of 192 bits times its own power of two. Every operation rounds the lower one
//! down and the upper one up, so rounding can only widen the answer. Each series is cut off where the bounds on what is missing are stated.

mod compare;
pub use compare::{Comparison, Lines, Match};

pub mod calls;
pub mod ranges;

use std::cell::RefCell;
use std::cmp::Ordering;
use std::sync::OnceLock;

use crate::stop::go_on;
use crate::poly::{nat_add, nat_cmp, nat_divrem, nat_divrem_small, nat_mul, nat_mul_small, nat_sub, nat_trim, nat_u64, Nat};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Function {
    Exp,
    Log,
    Log2,
    Sqrt,
}

/// What is asked about one class of a softmax.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// Its probability p.
    P,
    /// 1 − p.
    Rest,
    LogP,
    /// −log p.
    Loss,
    LossBits,
    /// The gradient of the loss of class `.0`: p, or p − 1 at that class.
    Gradient(usize),
}

impl Part {
    /// Where the class's own logit is when the answer is lowest (−1) or highest (1): the loss and 1 − p fall as it grows.
    fn own(self, side: i8) -> i8 {
        if matches!(self, Part::Rest | Part::Loss | Part::LossBits) { -side } else { side }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Given {
    /// In nats.
    Losses,
    Probabilities,
}

#[derive(Clone, Copy, Debug)]
pub enum Question<'a> {
    Of(Function, &'a str),
    /// Of the class with this number, counted from 0. A logit may be `-inf`: a masked class.
    Class(Part, &'a [&'a str], usize),
    /// The mean loss in bits: the total over this many words.
    BitsPerWord(Given, &'a [&'a str], u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inputs {
    /// Exactly these numbers.
    Exact,
    /// Each number is correct to half a unit of its last digit, and the answer holds for all it could be.
    Rounded,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    F16,
    Bf16,
    F32,
    F64,
}

pub const FORMATS: [(&str, Format); 4] = [("f16", Format::F16), ("bf16", Format::Bf16), ("f32", Format::F32), ("f64", Format::F64)];

impl Format {
    /// Significant bits, the power of two of the smallest number, the largest power of two, and all bits.
    fn shape(self) -> (i64, i64, i64, u32) {
        match self {
            Format::F16 => (11, -24, 15, 16),
            Format::Bf16 => (8, -133, 127, 16),
            Format::F32 => (24, -149, 127, 32),
            Format::F64 => (53, -1074, 1023, 64),
        }
    }
}

/// ±m·2^e; m in base 2^32, least significant first, with no high zeros.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct End {
    pub neg: bool,
    pub m: Vec<u32>,
    pub e: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bounds {
    pub lower: End,
    pub upper: End,
    /// For an answer in bits found through a logarithm: bounds on the value in nats, which the checker starts from.
    pub nats: Option<(End, End)>,
    /// Both ends to 30 digits, rounded outwards.
    pub shown: [String; 2],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// The true value: a whole number, or a fraction in lowest terms.
    Exact(String),
    /// An infinite loss (or a log p of minus infinity), because this class or word, counted from 0, has probability 0.
    Infinite(usize),
    Within(Bounds),
}

pub const MAX_EXP: u32 = 10_000;
pub const MAX_CLASSES: usize = 65_536;
pub const MAX_WORDS: usize = 262_144;

// ------------------------------------------------------------------ numbers of 192 bits, rounded one way

/// m·2^e, with the top bit of m set; or 0.
#[derive(Clone, Copy, Debug)]
struct W {
    m: [u64; 3],
    e: i64,
}

const ZERO: W = W { m: [0; 3], e: 0 };

impl W {
    fn is_zero(&self) -> bool {
        self.m[2] == 0
    }
    fn of(n: u64) -> W {
        round(&[n], 0, false, false)
    }
    fn shifted(self, k: i64) -> W {
        W { e: self.e + k, ..self }
    }
}

/// (l + something below 1, if `more`)·2^e, rounded to 192 bits.
fn round(l: &[u64], e: i64, more: bool, up: bool) -> W {
    let Some(top) = l.iter().rposition(|&x| x != 0) else {
        return if more && up { round(&[1], e, false, true) } else { ZERO };
    };
    let cut = top as i64 * 64 + 64 - l[top].leading_zeros() as i64 - 192;
    // 64 bits of l from position p on
    let at = |p: i64| -> u64 {
        let (i, s) = (p.div_euclid(64), p.rem_euclid(64));
        let limb = |i: i64| if i >= 0 { l.get(i as usize).copied().unwrap_or(0) } else { 0 };
        if s == 0 { limb(i) } else { limb(i) >> s | limb(i + 1) << (64 - s) }
    };
    let mut m = [at(cut), at(cut + 64), at(cut + 128)];
    let mut e = e + cut;
    let lost = more || (0..cut).step_by(64).any(|p| at(p) << (64 - (cut - p).min(64)) != 0);
    if up && lost {
        // one unit: of l's own, when l is shorter than 192 bits
        let unit = (-cut).max(0) as usize;
        let mut carry = 1u64 << (unit % 64);
        for x in m.iter_mut().skip(unit / 64) {
            let (s, over) = x.overflowing_add(carry);
            (*x, carry) = (s, over as u64);
        }
        if carry > 0 {
            (m, e) = ([0, 0, 1 << 63], e + 1);
        }
    }
    W { m, e }
}

/// a·2^d, for d ≤ 256.
fn wide(a: &W, d: i64) -> [u64; 8] {
    let (i, s) = ((d / 64) as usize, d % 64);
    let mut out = [0u64; 8];
    for (j, &x) in a.m.iter().enumerate() {
        out[i + j] |= x << s;
        if s > 0 {
            out[i + j + 1] |= x >> (64 - s);
        }
    }
    out
}

fn add(a: W, b: W, up: bool) -> W {
    let (a, b) = if b.is_zero() || !a.is_zero() && a.e >= b.e { (a, b) } else { (b, a) };
    if b.is_zero() {
        return a;
    }
    let d = a.e - b.e;
    if d > 256 {
        return round(&a.m, a.e, true, up);
    }
    let mut sum = wide(&a, d);
    let mut carry = 0u128;
    for (i, x) in sum.iter_mut().enumerate() {
        let t = *x as u128 + *b.m.get(i).unwrap_or(&0) as u128 + carry;
        (*x, carry) = (t as u64, t >> 64);
    }
    round(&sum, b.e, false, up)
}

/// a − b, or `None` if that is below 0.
fn sub(a: W, b: W, up: bool) -> Option<W> {
    if b.is_zero() {
        return Some(a);
    }
    if a.is_zero() || a.e < b.e {
        return None;
    }
    // with d > 256, b is below one unit of a·2^64: a − b is a whole number one lower, and something more
    let d = a.e - b.e;
    let (far, shift) = if d > 256 { (true, 64) } else { (false, d) };
    let mut left = wide(&a, shift);
    let b = if far { [1, 0, 0] } else { b.m };
    let mut borrow = 0i128;
    for (i, x) in left.iter_mut().enumerate() {
        let t = *x as i128 - *b.get(i).unwrap_or(&0) as i128 - borrow;
        (*x, borrow) = (t as u64, (t < 0) as i128);
    }
    (borrow == 0).then(|| round(&left, a.e - shift, far, up))
}

fn mul(a: W, b: W, up: bool) -> W {
    let mut p = [0u64; 6];
    for i in 0..3 {
        let mut carry = 0u128;
        for j in 0..3 {
            let t = a.m[i] as u128 * b.m[j] as u128 + p[i + j] as u128 + carry;
            (p[i + j], carry) = (t as u64, t >> 64);
        }
        p[i + 3] = carry as u64;
    }
    round(&p, a.e + b.e, false, up)
}

fn over(a: W, n: u64, up: bool) -> W {
    let mut l = [0, a.m[0], a.m[1], a.m[2]];
    let mut r = 0u128;
    for x in l.iter_mut().rev() {
        let t = r << 64 | *x as u128;
        (*x, r) = ((t / n as u128) as u64, t % n as u128);
    }
    round(&l, a.e - 64, r > 0, up)
}

fn div(a: W, b: W, up: bool) -> W {
    if a.is_zero() {
        return ZERO;
    }
    let mut r = [a.m[0], a.m[1], a.m[2], 0];
    let b4 = [b.m[0], b.m[1], b.m[2], 0];
    let double = |x: &mut [u64; 4]| {
        for i in (0..4).rev() {
            x[i] = x[i] << 1 | if i > 0 { x[i - 1] >> 63 } else { 0 };
        }
    };
    let mut q = [0u64; 4];
    for _ in 0..194 {
        double(&mut q);
        if r.iter().rev().cmp(b4.iter().rev()).is_ge() {
            let mut borrow = 0i128;
            for i in 0..4 {
                let t = r[i] as i128 - b4[i] as i128 - borrow;
                (r[i], borrow) = (t as u64, (t < 0) as i128);
            }
            q[0] |= 1;
        }
        double(&mut r);
    }
    round(&q, a.e - b.e - 193, r != [0; 4], up)
}

// ------------------------------------------------------------------ exact fractions

/// ±n/d.
#[derive(Clone)]
struct Exact {
    neg: bool,
    n: Nat,
    d: Nat,
}

impl Exact {
    /// −x + y when `minus`, or x + y.
    fn plus(&self, y: &Exact, minus: bool) -> Exact {
        let neg = self.neg != minus;
        // decimals: one bottom usually divides the other
        let (a, b, d) = if self.d == y.d {
            (self.n.clone(), y.n.clone(), y.d.clone())
        } else if let (Some(i), Some(j)) = (power_of_two(&self.d), power_of_two(&y.d)) {
            // floats, and a hopeless class's 2^-14400
            let k = i.max(j);
            (shl(&self.n, k - i), shl(&y.n, k - j), shl(&[1], k))
        } else {
            (nat_mul(&self.n, &y.d), nat_mul(&y.n, &self.d), nat_mul(&self.d, &y.d))
        };
        if neg == y.neg {
            return Exact { neg, n: nat_add(&a, &b), d };
        }
        match nat_cmp(&a, &b) {
            Ordering::Less => Exact { neg: y.neg, n: nat_sub(&b, &a), d },
            Ordering::Equal => Exact { neg: false, n: Vec::new(), d },
            Ordering::Greater => Exact { neg, n: nat_sub(&a, &b), d },
        }
    }
    fn reduced(self) -> Exact {
        let (mut g, mut y) = (self.n.clone(), self.d.clone());
        while !y.is_empty() {
            let r = nat_divrem(&g, &y).1;
            (g, y) = (y, r);
        }
        Exact { neg: self.neg, n: nat_divrem(&self.n, &g).0, d: nat_divrem(&self.d, &g).0 }
    }
    fn size(&self) -> I {
        I { lo: ratio(&self.n, &self.d, false), hi: ratio(&self.n, &self.d, true) }
    }
    /// Whether it is further from 0 than m.
    fn beyond(&self, m: u32) -> bool {
        nat_cmp(&self.n, &nat_mul_small(&self.d, m)) == Ordering::Greater
    }
    fn text(self) -> String {
        let x = self.reduced();
        let (sign, n) = (if x.neg { "-" } else { "" }, decimal(x.n));
        if x.d == [1] { format!("{sign}{n}") } else { format!("{sign}{n}/{}", decimal(x.d)) }
    }
}

fn bits(x: &[u32]) -> i64 {
    x.last().map_or(0, |t| x.len() as i64 * 32 - t.leading_zeros() as i64)
}

fn shl(x: &[u32], k: i64) -> Nat {
    let mut out = vec![0; (k / 32) as usize];
    out.extend(nat_mul_small(x, 1 << (k % 32)));
    nat_trim(out)
}

fn ten_to(k: u64) -> Nat {
    if k < 10 {
        return nat_u64(10u64.pow(k as u32));
    }
    let double = || {
        let h = ten_to(k / 2);
        let s = nat_mul(&h, &h);
        if k % 2 == 1 { nat_mul_small(&s, 10) } else { s }
    };
    if k < 300 { double() } else { remembered(k as i64, double) }
}

thread_local! {
    static POWERS: RefCell<Vec<(i64, Nat)>> = const { RefCell::new(Vec::new()) };
}

/// The last few large powers of ten: hopeless classes need the same ones over and over.
fn remembered(k: i64, work: impl Fn() -> Nat) -> Nat {
    if let Some(x) = POWERS.with_borrow(|p| p.iter().find(|p| p.0 == k).map(|p| p.1.clone())) {
        return x;
    }
    let x = work();
    POWERS.with_borrow_mut(|p| {
        p.truncate(15);
        p.insert(0, (k, x.clone()));
    });
    x
}

/// A number that is not one, or is infinite.
enum Special {
    Nan,
    /// With its sign.
    Infinite(bool),
}

/// The bits after `f32:` and the like.
fn raw(text: &str) -> Option<(Format, u64)> {
    let (name, hex) = text.split_once(':')?;
    let f = FORMATS.iter().find(|f| f.0 == name)?.1;
    let ok = hex.len() as u32 * 4 == f.shape().3 && hex.bytes().all(|c| c.is_ascii_hexdigit());
    u64::from_str_radix(hex, 16).ok().filter(|_| ok).map(|b| (f, b))
}

fn special(text: &str) -> Option<Special> {
    if let Some((f, b)) = raw(text) {
        let (p, _, _, all) = f.shape();
        let (size, infinity) = (b & (u64::MAX >> (65 - all)), ((1u64 << (all as i64 - p)) - 1) << (p - 1));
        return match size.cmp(&infinity) {
            Ordering::Less => None,
            Ordering::Equal => Some(Special::Infinite(size != b)),
            Ordering::Greater => Some(Special::Nan),
        };
    }
    match text.to_ascii_lowercase().as_str() {
        "nan" => Some(Special::Nan),
        "inf" | "infinity" => Some(Special::Infinite(false)),
        "-inf" | "-infinity" => Some(Special::Infinite(true)),
        _ => None,
    }
}

/// The exact value of a finite float.
fn float(f: Format, b: u64) -> Exact {
    let (p, least, _, all) = f.shape();
    let size = b & (u64::MAX >> (65 - all));
    let (power, part) = ((size >> (p - 1)) as i64, size & ((1 << (p - 1)) - 1));
    let m = if power > 0 { part | 1 << (p - 1) } else { part };
    let e = least + (power - 1).max(0);
    Exact { neg: size != b && m > 0, n: shl(&nat_u64(m), e.max(0)), d: shl(&[1], (-e).max(0)) }
}

/// The whole part of log2 |x|.
fn floor_log2(x: &Exact) -> i64 {
    let k = bits(&x.n) - bits(&x.d);
    k - (nat_cmp(&shl(&x.n, (-k).max(0)), &shl(&x.d, k.max(0))) == Ordering::Less) as i64
}

/// The nearest float to a decimal, as `f32:3f800000`.
pub fn nearest(f: Format, text: &str) -> Result<String, String> {
    let (p, least, most, all) = f.shape();
    let name = FORMATS.iter().find(|x| x.1 == f).unwrap().0;
    let sign = 1u64 << (all - 1);
    let hex = |neg: bool, b: u64| format!("{name}:{:0w$x}", if neg { b | sign } else { b }, w = all as usize / 4);
    if raw(text).is_some() {
        return Err(String::from("raw bits are already a float"));
    }
    match special(text) {
        Some(Special::Infinite(neg)) => return Ok(hex(neg, ((1u64 << (all as i64 - p)) - 1) << (p - 1))),
        Some(Special::Nan) => return Err(String::from("not a number")),
        None => {}
    }
    let x = read(text, 0, ALONE)?;
    let neg = text.starts_with('-');
    if x.n.is_empty() {
        return Ok(hex(neg, 0));
    }
    // x = q·2^unit, with q of p bits or the smallest unit
    let unit = (floor_log2(&x) - p + 1).max(least);
    let (n, d) = (shl(&x.n, (-unit).max(0)), shl(&x.d, unit.max(0)));
    let (q, r) = nat_divrem(&n, &d);
    let odd = q.first().is_some_and(|l| l & 1 == 1);
    let q = match nat_cmp(&shl(&r, 1), &d) {
        Ordering::Greater => nat_add(&q, &[1]),
        Ordering::Equal if odd => nat_add(&q, &[1]),
        _ => q,
    };
    let q = q.iter().rev().fold(0u64, |t, &l| t << 32 | l as u64);
    // a carry runs into the power of two, as it should
    let b = (((unit - least) as u64) << (p - 1)) + q;
    if b >> (p - 1) > (most - least - p + 2) as u64 {
        return Err(format!("{text} is too large for {name}"));
    }
    Ok(hex(neg, b))
}

/// The most digits, and the largest power of ten, of a number on its own and of one in a list.
const ALONE: (usize, i64) = (200, 5_000);
const LISTED: (usize, i64) = (30, 400);

/// `-12.5e-3` or `7/4`. `side` −1 or 1 moves it half a unit of its last digit down or up.
fn read(text: &str, side: i8, (digits, power): (usize, i64)) -> Result<Exact, String> {
    go_on();
    if let Some((f, b)) = raw(text) {
        return match special(text) {
            Some(_) => Err(String::from("not a finite number")),
            None if side != 0 => Err(String::from("raw bits are exact, not rounded")),
            None => Ok(float(f, b)),
        };
    }
    let (neg, t) = text.strip_prefix('-').map_or((false, text), |t| (true, t));
    let number = |parts: &[&str]| -> Result<Nat, String> {
        let all = parts.concat();
        if all.is_empty() || !all.bytes().all(|c| c.is_ascii_digit()) {
            return Err(String::from("not a number: write digits, such as 12, -0.5, 7/4 or 6.02e23"));
        }
        if all.len() > digits {
            return Err(format!("a number has at most {digits} digits here"));
        }
        let groups = all.as_bytes().chunks(9);
        Ok(groups.fold(Vec::new(), |n, g| {
            let v = g.iter().fold(0, |v, c| v * 10 + (c - b'0') as u64);
            nat_add(&nat_mul_small(&n, 10u32.pow(g.len() as u32)), &nat_u64(v))
        }))
    };
    if let Some((n, d)) = t.split_once('/') {
        let (n, d) = (number(&[n])?, number(&[d])?);
        if d.is_empty() {
            return Err(String::from("the bottom of a fraction cannot be 0"));
        }
        if side != 0 {
            return Err(String::from("a fraction has no last digit: a rounded number is written as a decimal"));
        }
        return Ok(Exact { neg: neg && !n.is_empty(), n, d });
    }
    let (m, e) = t.split_once(['e', 'E']).unwrap_or((t, "0"));
    let (i, f) = m.split_once('.').unwrap_or((m, ""));
    let n = number(&[i, f])?;
    number(&[e.strip_prefix(['-', '+']).unwrap_or(e)])?;
    let e = e.parse().ok().filter(|e: &i64| e.unsigned_abs() <= power as u64).ok_or_else(|| format!("a power of ten is at most {power} here"))?;
    let k = e - f.len() as i64;
    let unit = |n: Nat| if k >= 0 { (nat_mul(&n, &ten_to(k as u64)), nat_u64(1)) } else { (n, ten_to(-k as u64)) };
    let (n, d) = unit(n);
    let neg = neg && !n.is_empty();
    if side == 0 {
        return Ok(Exact { neg, n, d });
    }
    let d = nat_mul_small(&d, 2);
    Ok(Exact { neg, n: nat_mul_small(&n, 2), d: d.clone() }.plus(&Exact { neg: side < 0, n: unit(nat_u64(1)).0, d }, false))
}

/// n/d to 192 bits.
fn ratio(n: &[u32], d: &[u32], up: bool) -> W {
    let k = 200 + bits(d) - bits(n);
    let (q, r) = if k >= 0 { nat_divrem(&shl(n, k), d) } else { nat_divrem(n, &shl(d, -k)) };
    let l: Vec<u64> = q.chunks(2).map(|c| c[0] as u64 | (*c.get(1).unwrap_or(&0) as u64) << 32).collect();
    round(&l, -k, !r.is_empty(), up)
}

/// The largest s with s² ≤ x (Newton's method, from above).
fn isqrt(x: &[u32]) -> Nat {
    if x.is_empty() {
        return Vec::new();
    }
    let mut s = shl(&[1], (bits(x) + 1) / 2);
    loop {
        let t = nat_divrem_small(&nat_add(&s, &nat_divrem(x, &s).0), 2).0;
        if nat_cmp(&t, &s) != Ordering::Less {
            return s;
        }
        s = t;
    }
}

// ------------------------------------------------------------------ the functions

/// A value at least 0, between its two ends.
#[derive(Clone, Copy, Debug)]
struct I {
    lo: W,
    hi: W,
}

impl I {
    fn of(n: u64) -> I {
        I { lo: W::of(n), hi: W::of(n) }
    }
    fn shifted(self, k: i64) -> I {
        I { lo: self.lo.shifted(k), hi: self.hi.shifted(k) }
    }
    fn plus(self, b: I) -> I {
        I { lo: add(self.lo, b.lo, false), hi: add(self.hi, b.hi, true) }
    }
    /// `None` if any of the difference could be below 0.
    fn minus(self, b: I) -> Option<I> {
        Some(I { lo: sub(self.lo, b.hi, false)?, hi: sub(self.hi, b.lo, true)? })
    }
    fn times(self, b: I) -> I {
        I { lo: mul(self.lo, b.lo, false), hi: mul(self.hi, b.hi, true) }
    }
    fn over(self, b: I) -> I {
        I { lo: div(self.lo, b.hi, false), hi: div(self.hi, b.lo, true) }
    }
    fn over_small(self, n: u64) -> I {
        I { lo: over(self.lo, n, false), hi: over(self.hi, n, true) }
    }
}

/// log((1 + y)/(1 − y)) = 2·(y + y³/3 + …), for 0 ≤ y ≤ 1/3. The upper end adds twice the first missing term, which is more than all of them.
fn log_series(y: I, terms: u64) -> I {
    let z = y.times(y);
    let mut s = I { lo: ZERO, hi: over(W::of(2), 2 * terms + 1, true) };
    for j in (0..terms).rev() {
        s = I::of(1).over_small(2 * j + 1).plus(z.times(s));
    }
    y.times(s).shifted(1)
}

fn log_2() -> I {
    static LOG2: OnceLock<I> = OnceLock::new();
    *LOG2.get_or_init(|| log_series(I::of(1).over_small(3), 65))
}

/// e^size, or e^−size.
fn exp(neg: bool, size: I) -> I {
    go_on();
    let l = log_2();
    // ±size = ±k·log 2 + r with 0 ≤ r. The first k is a guess; the bounds hold for any.
    let q = div(size.lo, l.hi, false);
    let mut k = if q.is_zero() || q.e < -191 { 0 } else { q.m[2] >> (-q.e - 128) };
    let r = loop {
        let t = I::of(k).times(l);
        match if neg { t.minus(size) } else { size.minus(t) } {
            Some(r) => break r,
            None if neg => k += 1,
            None => k -= 1,
        }
    };
    assert!(sub(W::of(1), r.hi, false).is_some(), "exp: the remainder is above 1");
    // 1 + r/1·(1 + r/2·(… 1 + r/40)), and the upper end goes on with 2·r/41, which is more than all the missing terms
    let mut s = I { lo: W::of(1), hi: add(W::of(1), over(r.hi.shifted(1), 41, true), true) };
    for n in (1..=40).rev() {
        s = I::of(1).plus(r.times(s).over_small(n));
    }
    s.shifted(if neg { -(k as i64) } else { k as i64 })
}

/// Whether log(2^k·m) is negative, and its size, for 3/4 ≤ m ≤ 3/2. `y` is |m − 1|/(m + 1), and `below` is m < 1.
fn log_parts(k: i64, below: bool, y: I) -> (bool, I) {
    let part = log_series(y, 41);
    let twos = I::of(k.unsigned_abs()).times(log_2());
    if k == 0 {
        (below, part)
    } else if below == (k < 0) {
        (k < 0, twos.plus(part))
    } else {
        // |k|·log 2 is at least 0.69, and the part at most 0.41
        (k < 0, twos.minus(part).unwrap())
    }
}

/// Whether log(n/d) is negative, and its size.
fn log(n: &Nat, d: &Nat) -> (bool, I) {
    // n/d = 2^k·p/q with 3/4 < p/q ≤ 3/2
    let scaled = |k: i64| if k >= 0 { (n.clone(), shl(d, k)) } else { (shl(n, -k), d.clone()) };
    let more = |(p, q): &(Nat, Nat), a: u32, b: u32| nat_cmp(&nat_mul_small(p, a), &nat_mul_small(q, b)) == Ordering::Greater;
    let mut k = bits(n) - bits(d);
    let first = scaled(k);
    if more(&first, 2, 3) {
        k += 1;
    } else if !more(&first, 4, 3) {
        k -= 1;
    }
    let (p, q) = scaled(k);
    let below = nat_cmp(&p, &q) == Ordering::Less;
    let gap = if below { nat_sub(&q, &p) } else { nat_sub(&p, &q) };
    log_parts(k, below, Exact { neg: false, n: gap, d: nat_add(&p, &q) }.size())
}

/// Whether log(t) is negative, and its size, for a t known almost exactly.
fn log_of(t: I) -> (bool, I) {
    // t = 2^k·m with 1 ≤ m < 3/2, or 3/4 ≤ m ≤ 1
    let one = I::of(1);
    let k = t.lo.e + 191;
    let m = t.shifted(-k);
    if sub(m.lo.shifted(1), W::of(3), false).is_none() {
        log_parts(k, false, m.minus(one).unwrap().over(m.plus(one)))
    } else {
        let m = m.shifted(-1);
        log_parts(k + 1, true, one.minus(m).unwrap().over(m.plus(one)))
    }
}

/// log(1 + r). For a small r, 1 + r is never formed.
fn log_1p(r: I) -> I {
    let at = |r: W| {
        let (r, one) = (I { lo: r, hi: r }, I::of(1));
        if sub(one.lo, r.lo.shifted(1), false).is_some() {
            return log_parts(0, false, r.over(I::of(2).plus(r))).1;
        }
        log_of(one.plus(r)).1
    };
    I { lo: at(r.lo).lo, hi: at(r.hi).hi }
}

fn sqrt(x: &Exact) -> I {
    // s = floor(√(n·4^f/d)), of about 200 bits
    let f = (400 + bits(&x.d) - bits(&x.n)).div_euclid(2);
    let s = isqrt(&if f >= 0 { nat_divrem(&shl(&x.n, 2 * f), &x.d).0 } else { nat_divrem(&x.n, &shl(&x.d, -2 * f)).0 });
    I { lo: ratio(&s, &[1], false), hi: ratio(&nat_add(&s, &[1]), &[1], true) }.shifted(-f)
}

// ------------------------------------------------------------------ softmax

/// A logit, or `None` for a masked class.
fn logit(text: &str, side: i8) -> Result<Option<Exact>, String> {
    match special(text) {
        Some(Special::Infinite(true)) => Ok(None),
        _ => read(text, side, LISTED).map(Some),
    }
}

/// One class against the others.
struct Class {
    /// e^(own − largest), and log p's part outside the sum: largest − own.
    own: I,
    below: Option<Exact>,
    /// The sum of e^(other − largest), without the class itself, and without the largest logit's own 1 if that is another class.
    others: I,
}

/// The largest logit; `first` if it is one of several.
fn largest(z: &[Option<Exact>], first: usize) -> usize {
    let above = |x: &Exact, y: &Option<Exact>| y.as_ref().is_none_or(|y| { let d = y.plus(x, true); !d.neg && !d.n.is_empty() });
    (0..z.len()).fold(first, |top, i| if z[i].as_ref().is_some_and(|x| above(x, &z[top])) { i } else { top })
}

/// e^−gap.
fn decay(gap: &Exact) -> I {
    if gap.n.is_empty() {
        I::of(1)
    } else if gap.beyond(MAX_EXP) {
        // 10,000/log 2 > 14,426
        I { lo: ZERO, hi: W::of(1).shifted(-14_400) }
    } else {
        exp(true, gap.size())
    }
}

/// Class y with its own logit moved to one side of its rounding, and the others' to the other.
fn class(logits: &[&str], y: usize, own: i8) -> Result<Class, String> {
    let z = logits.iter().enumerate().map(|(i, t)| logit(t, if i == y { own } else { -own })).collect::<Result<Vec<_>, _>>()?;
    let top = largest(&z, y);
    let mut c = Class { own: I::of(1), below: None, others: I::of(0) };
    for (i, x) in z.iter().enumerate().filter(|(i, _)| *i != top) {
        let Some(x) = x else { continue };
        let gap = x.plus(z[top].as_ref().unwrap(), true);
        if i == y {
            (c.own, c.below) = (decay(&gap), Some(gap));
        } else {
            c.others = c.others.plus(decay(&gap));
        }
    }
    Ok(c)
}

/// The same for every class, with each e^x worked out once. The others' sums come from running totals from both ends, so nothing is subtracted.
struct Classes<'a> {
    logits: &'a [&'a str],
    own: i8,
    z: Vec<Option<Exact>>,
    top: usize,
    /// Totals of the classes before i, and from i on, without the largest.
    before: Vec<I>,
    from: Vec<I>,
}

impl<'a> Classes<'a> {
    fn new(logits: &'a [&'a str], own: i8) -> Result<Classes<'a>, String> {
        let z = logits.iter().map(|t| logit(t, -own)).collect::<Result<Vec<_>, _>>()?;
        let top = largest(&z, 0);
        let m = z[top].as_ref().unwrap();
        let e: Vec<I> = z.iter().enumerate().map(|(i, x)| x.as_ref().filter(|_| i != top).map_or(I::of(0), |x| decay(&x.plus(m, true)))).collect();
        let running = |e: &mut dyn Iterator<Item = &I>| {
            let mut sums = vec![I::of(0)];
            e.for_each(|&x| sums.push(sums[sums.len() - 1].plus(x)));
            sums
        };
        let (before, mut from) = (running(&mut e.iter()), running(&mut e.iter().rev()));
        from.reverse();
        Ok(Classes { logits, own, z, top, before, from })
    }
    fn class(&self, y: usize) -> Result<Class, String> {
        let others = self.before[y].plus(self.from[y + 1]);
        if y == self.top {
            return if self.own == 0 { Ok(Class { own: I::of(1), below: None, others }) } else { class(self.logits, y, self.own) };
        }
        // largest − own: below 0 when rounding lifts this class over it
        let gap = logit(self.logits[y], self.own)?.unwrap().plus(self.z[self.top].as_ref().unwrap(), true);
        if !gap.neg {
            return Ok(Class { own: decay(&gap), below: Some(gap), others });
        }
        Ok(Class { own: I::of(1), below: None, others: others.plus(I::of(1)).times(decay(&gap)) })
    }
}

impl Class {
    fn value(&self, part: Part, y: usize) -> Value {
        // the total is 1 + more: the 1 is the largest logit's
        let (more, rest) = if self.below.is_some() { (self.others.plus(self.own), self.others.plus(I::of(1))) } else { (self.others, self.others) };
        let total = more.plus(I::of(1));
        let loss = || {
            let l = log_1p(more);
            self.below.as_ref().map_or(l, |b| b.size().plus(l))
        };
        let plain = |neg, size| Value { neg, size, nats: None };
        match part {
            Part::Gradient(t) if t == y => plain(true, rest.over(total)),
            Part::P | Part::Gradient(_) => plain(false, self.own.over(total)),
            Part::Rest => plain(false, rest.over(total)),
            Part::LogP => plain(true, loss()),
            Part::Loss => plain(false, loss()),
            Part::LossBits => Value::bits(false, loss()),
        }
    }
}

// ------------------------------------------------------------------ bits per word

/// Word i's probability moved by `side`, at most 1.
fn probability(text: &str, i: usize, side: i8) -> Result<Exact, String> {
    let word = i + 1;
    let one = Exact { neg: false, n: nat_u64(1), d: nat_u64(1) };
    let above = |p: &Exact| !p.neg && nat_cmp(&p.n, &p.d) == Ordering::Greater;
    let name = |e| format!("word {word}: {e}");
    let p = read(text, 0, LISTED).map_err(name)?;
    if p.neg {
        return Err(format!("word {word} has a probability below 0"));
    }
    if above(&p) {
        return Err(format!("word {word} has a probability above 1: give the losses instead"));
    }
    let p = if side == 0 { p } else { read(text, side, LISTED).map_err(name)? };
    if side != 0 && (p.neg || p.n.is_empty()) {
        return Err(format!("word {word} may have probability 0: give more digits, or the losses"));
    }
    Ok(if above(&p) { one } else { p })
}

/// The exact total of the losses, or of their sizes, or the first infinite one.
fn total(losses: &[&str], side: i8, sizes: bool) -> Result<Result<Exact, usize>, String> {
    let mut sum = Exact { neg: false, n: Vec::new(), d: nat_u64(1) };
    let mut infinite = None;
    for (i, t) in losses.iter().enumerate() {
        if matches!(special(t), Some(Special::Infinite(false))) {
            infinite.get_or_insert(i);
            continue;
        }
        let x = read(t, side, LISTED).map_err(|e| format!("word {}: {e}", i + 1))?;
        if t.contains('/') {
            return Err(format!("word {}: write a loss as a decimal", i + 1));
        }
        let x = Exact { neg: x.neg && !sizes, ..x };
        // the bottoms are all powers of ten, twice that (rounded), or powers of two (floats): keep the larger
        let (big, small) = if nat_cmp(&sum.d, &x.d) == Ordering::Less { (&x, &sum) } else { (&sum, &x) };
        let up = nat_divrem(&big.d, &small.d).0;
        sum = big.plus(&Exact { neg: small.neg, n: nat_mul(&small.n, &up), d: big.d.clone() }, false);
    }
    Ok(infinite.map_or(Ok(sum), Err))
}

// ------------------------------------------------------------------ answers

struct Value {
    neg: bool,
    size: I,
    nats: Option<I>,
}

impl Value {
    fn bits(neg: bool, nats: I) -> Value {
        Value { neg, size: nats.over(log_2()), nats: Some(nats) }
    }
}

/// The value; with `side` −1 the lowest the rounded numbers allow, and with 1 the highest.
fn value(q: &Question, side: i8) -> Result<Value, String> {
    match *q {
        Question::Of(f, text) => {
            let x = read(text, side, ALONE)?;
            let plain = |(neg, size)| Value { neg, size, nats: None };
            let zero = x.n.is_empty();
            match f {
                Function::Exp if x.beyond(MAX_EXP) => Err(format!("exp takes numbers from -{MAX_EXP} to {MAX_EXP}")),
                Function::Exp => Ok(plain((false, exp(x.neg, x.size())))),
                Function::Log | Function::Log2 if (x.neg || zero) && side != 0 => Err(String::from("the number may be 0 or less, and a logarithm needs one above 0")),
                Function::Log | Function::Log2 if x.neg || zero => Err(String::from("a logarithm needs a number above 0")),
                Function::Log => Ok(plain(log(&x.n, &x.d))),
                Function::Log2 => {
                    let (neg, nats) = log(&x.n, &x.d);
                    Ok(Value::bits(neg, nats))
                }
                // the lowest a rounded number can be
                Function::Sqrt if zero || x.neg && side < 0 => Ok(plain((false, I::of(0)))),
                Function::Sqrt if x.neg => Err(String::from("a square root needs a number that is not negative")),
                Function::Sqrt => Ok(plain((false, sqrt(&x)))),
            }
        }
        Question::Class(part, z, y) => Ok(class(z, y, part.own(side))?.value(part, y)),
        Question::BitsPerWord(given, list, words) => {
            let mut v = match given {
                Given::Losses => {
                    let sum = total(list, side, false)?.unwrap();
                    Value { neg: sum.neg, size: sum.size().over(log_2()), nats: None }
                }
                Given::Probabilities => {
                    let mut sum = I::of(0);
                    for (i, t) in list.iter().enumerate() {
                        let p = probability(t, i, -side)?;
                        sum = sum.plus(log(&p.n, &p.d).1);
                    }
                    Value::bits(false, sum)
                }
            };
            v.size = v.size.over_small(words);
            Ok(v)
        }
    }
}

/// k, when n = 2^k.
fn power_of_two(n: &Nat) -> Option<i64> {
    let (top, rest) = n.split_last()?;
    (top.is_power_of_two() && rest.iter().all(|&l| l == 0)).then(|| bits(n) - 1)
}

/// k, when x = 2^k.
fn log2_exactly(x: &Exact) -> Option<i64> {
    match (power_of_two(&x.n)?, power_of_two(&x.d)?) {
        (k, 0) => Some(k),
        (0, k) => Some(-k),
        _ => None,
    }
}

fn fraction(neg: bool, n: u64, d: u64) -> String {
    Exact { neg: neg && n > 0, n: nat_u64(n), d: nat_u64(d) }.text()
}

/// The classes that are not masked.
struct Open {
    open: Vec<bool>,
    count: u64,
    /// Whether their logits are known to be equal.
    equal: bool,
}

impl Open {
    fn new(part: Part, z: &[&str], rounded: bool) -> Result<Open, String> {
        if z.len() > MAX_CLASSES {
            return Err(format!("at most {MAX_CLASSES} classes"));
        }
        let x = z.iter().enumerate().map(|(i, t)| logit(t, 0).map_err(|e| format!("class {i}: {e}"))).collect::<Result<Vec<_>, _>>()?;
        let mut open = x.iter().flatten();
        let Some(first) = open.next() else {
            return Err(String::from(if z.is_empty() { "there are 0 classes" } else { "every class is masked" }));
        };
        let equal = !rounded && open.all(|x| x.plus(first, true).n.is_empty());
        if let Part::Gradient(t) = part {
            if x.get(t).is_some_and(|x| x.is_none()) {
                return Err(String::from("the loss of a masked class is infinite, and has no gradient (PyTorch prints -1 at that class)"));
            }
        }
        let open: Vec<bool> = x.iter().map(|x| x.is_some()).collect();
        Ok(Open { count: open.iter().filter(|o| **o).count() as u64, open, equal })
    }
    fn exact(&self, part: Part, y: usize) -> Result<Option<Answer>, String> {
        let (all, n) = (self.open.len(), self.count);
        if y >= all || matches!(part, Part::Gradient(t) if t >= all) {
            return Err(format!("there are {all} classes, counted from 0"));
        }
        let t = match part {
            Part::P | Part::Gradient(_) if !self.open[y] => fraction(false, 0, 1),
            Part::Rest if !self.open[y] => fraction(false, 1, 1),
            _ if !self.open[y] => return Ok(Some(Answer::Infinite(y))),
            _ if n > 1 && !self.equal => return Ok(None),
            Part::Gradient(t) if t == y => fraction(true, n - 1, n),
            Part::P | Part::Gradient(_) => fraction(false, 1, n),
            Part::Rest => fraction(false, n - 1, n),
            Part::LossBits if n.is_power_of_two() => n.trailing_zeros().to_string(),
            _ if n == 1 => fraction(false, 0, 1),
            _ => return Ok(None),
        };
        Ok(Some(Answer::Exact(t)))
    }
}

/// The answers that are not an interval. Refuses a question that has none at all.
fn exact(q: &Question, rounded: bool) -> Result<Option<Answer>, String> {
    match *q {
        Question::Of(..) if rounded => Ok(None),
        Question::Of(f, text) => {
            let x = read(text, 0, ALONE)?;
            if f == Function::Exp {
                return Ok(x.n.is_empty().then(|| Answer::Exact(String::from("1"))));
            }
            if x.neg || x.n.is_empty() && f != Function::Sqrt {
                return Ok(None);
            }
            let x = x.reduced();
            let t = match f {
                Function::Log => (x.n == x.d).then(|| String::from("0")),
                Function::Log2 => log2_exactly(&x).map(|k| k.to_string()),
                _ => {
                    let (n, d) = (isqrt(&x.n), isqrt(&x.d));
                    (nat_mul(&n, &n) == x.n && nat_mul(&d, &d) == x.d).then(|| Exact { neg: false, n, d }.text())
                }
            };
            Ok(t.map(Answer::Exact))
        }
        Question::Class(part, z, y) => Open::new(part, z, rounded)?.exact(part, y),
        Question::BitsPerWord(given, list, words) => {
            if list.is_empty() || words == 0 {
                return Err(String::from("give at least one word"));
            }
            if list.len() > MAX_WORDS {
                return Err(format!("at most {MAX_WORDS} numbers"));
            }
            if given == Given::Losses {
                return Ok(match total(list, 0, false)? {
                    Err(i) => Some(Answer::Infinite(i)),
                    Ok(x) if !rounded && x.n.is_empty() => Some(Answer::Exact(String::from("0"))),
                    Ok(_) => None,
                });
            }
            let (mut sum, mut infinite) = (Some(0), None);
            for (i, t) in list.iter().enumerate() {
                let p = probability(t, i, 0)?;
                if p.n.is_empty() && !rounded {
                    infinite.get_or_insert(i);
                }
                sum = sum.filter(|_| !rounded).and_then(|s: i64| Some(s - log2_exactly(&p.reduced())?));
            }
            if let Some(i) = infinite {
                return Ok(Some(Answer::Infinite(i)));
            }
            Ok(sum.map(|s| Answer::Exact(fraction(false, s as u64, words))))
        }
    }
}

/// An end of `keep` bits, rounded outwards and moved one unit further; all 192 bits are kept as they are.
fn publish(w: W, keep: i64, up: bool, neg: bool) -> End {
    if w.is_zero() {
        return End { neg: false, m: Vec::new(), e: 0 };
    }
    let m = nat_trim(w.m.iter().flat_map(|&x| [x as u32, (x >> 32) as u32]).collect());
    let cut = 192 - keep;
    let (q, r) = nat_divrem(&m, &shl(&[1], cut));
    let m = match up {
        _ if cut == 0 => m,
        true => nat_add(&q, &nat_u64(1 + !r.is_empty() as u64)),
        false => nat_sub(&q, &[1]),
    };
    End { neg, m, e: (w.e + cut) as i32 }
}

/// The lower end of `low` and the upper end of `high`.
fn ends(low: (bool, I), high: (bool, I), keep: i64) -> (End, End) {
    let end = |(neg, i): (bool, I), up: bool| publish(if up == neg { i.lo } else { i.hi }, keep, up != neg, neg);
    (end(low, false), end(high, true))
}

fn publish_value(low: &Value, high: &Value, keep: i64, share: bool) -> Answer {
    let (mut lower, mut upper) = ends((low.neg, low.size), (high.neg, high.size), keep);
    if share {
        for end in [&mut lower, &mut upper] {
            if !end.m.is_empty() && bits(&end.m) + end.e as i64 > 0 {
                *end = End { neg: end.neg, m: vec![1], e: 0 };
            }
        }
    }
    let nats = low.nats.zip(high.nats).map(|(l, h)| ends((low.neg, l), (high.neg, h), 128));
    let shown = [printed(&lower, false), printed(&upper, true)];
    Answer::Within(Bounds { lower, upper, nats, shown })
}

fn is_share(part: Part) -> bool {
    matches!(part, Part::P | Part::Rest | Part::Gradient(_))
}

/// The answer, to `keep` bits.
fn answer_to(q: &Question, inputs: Inputs, keep: i64) -> Result<Answer, String> {
    let rounded = inputs == Inputs::Rounded;
    if let Some(a) = exact(q, rounded)? {
        return Ok(a);
    }
    let low = value(q, -(rounded as i8))?;
    let other = if rounded { Some(value(q, 1)?) } else { None };
    Ok(publish_value(&low, other.as_ref().unwrap_or(&low), keep, matches!(q, Question::Class(part, ..) if is_share(*part))))
}

/// The answer for every class of a softmax.
pub fn answer_all(part: Part, logits: &[&str], inputs: Inputs) -> Result<Vec<Answer>, String> {
    let rounded = inputs == Inputs::Rounded;
    let open = Open::new(part, logits, rounded)?;
    let low = Classes::new(logits, part.own(-(rounded as i8)))?;
    let other = if rounded { Some(Classes::new(logits, part.own(1))?) } else { None };
    (0..logits.len())
        .map(|y| {
            if let Some(a) = open.exact(part, y)? {
                return Ok(a);
            }
            let a = low.class(y)?.value(part, y);
            let b = other.as_ref().map(|o| Ok::<_, String>(o.class(y)?.value(part, y))).transpose()?;
            Ok(publish_value(&a, b.as_ref().unwrap_or(&a), 96, is_share(part)))
        })
        .collect()
}

/// The answer: exactly where the rule allows it, and otherwise between two ends.
pub fn answer(q: &Question, inputs: Inputs) -> Result<Answer, String> {
    answer_to(q, inputs, 96)
}

/// The answer with the engine's own ends, for tests: usually narrower than the checker can confirm.
#[doc(hidden)]
pub fn unpublished(q: &Question) -> Result<Answer, String> {
    answer_to(q, Inputs::Exact, 192)
}

/// An end to 30 digits, rounded down or up.
pub fn printed(end: &End, up: bool) -> String {
    if end.m.is_empty() {
        return String::from("0");
    }
    let away = up != end.neg;
    let e = end.e as i64;
    let (top, bottom) = if e >= 0 { (shl(&end.m, e), nat_u64(1)) } else { (end.m.clone(), shl(&[1], -e)) };
    // the end is digits·10^k; the first k can be one out
    let mut k = ((bits(&end.m) + e - 1) * 30_103).div_euclid(100_000) - 29;
    let digits = loop {
        let (q, r) = if k >= 0 { nat_divrem(&top, &nat_mul(&bottom, &ten_to(k as u64))) } else { nat_divrem(&nat_mul(&top, &ten_to(-k as u64)), &bottom) };
        let t = decimal(if away && !r.is_empty() { nat_add(&q, &[1]) } else { q });
        if t.len() == 30 {
            break t;
        }
        k += t.len() as i64 - 30;
    };
    let first = k + 29;
    let t = digits.trim_end_matches('0');
    let body = if (0..30).contains(&first) {
        let i = first as usize + 1;
        if t.len() <= i { digits[..i].to_string() } else { format!("{}.{}", &t[..i], &t[i..]) }
    } else if (-6..0).contains(&first) {
        format!("0.{}{t}", "0".repeat((-first - 1) as usize))
    } else if t.len() == 1 {
        format!("{t}e{first}")
    } else {
        format!("{}.{}e{first}", &t[..1], &t[1..])
    };
    if end.neg { format!("-{body}") } else { body }
}

/// A printed number with its first few digits; the rest is left off.
fn shortened(text: &str, digits: usize) -> String {
    let (m, e) = text.split_once('e').map_or((text, String::new()), |(m, e)| (m, format!("e{e}")));
    let Some(point) = m.find('.') else { return text.to_string() };
    let mut seen = 0;
    let end = m.find(|c: char| {
        seen += (c.is_ascii_digit() && (seen > 0 || c != '0')) as usize;
        seen > digits
    });
    let m = m[..end.unwrap_or(m.len()).max(point)].trim_end_matches('.');
    format!("{m}{e}")
}

/// The digits two ends share, at most 20, or none.
pub fn shared([x, y]: &[String; 2]) -> Option<String> {
    let parts = |t: &'_ str| { let (m, e) = t.split_once('e').unwrap_or((t, "")); (m.to_string(), e.to_string()) };
    let ((a, e), (b, f)) = (parts(x), parts(y));
    let same = a.bytes().zip(b.bytes()).take_while(|(p, q)| p == q).count();
    let whole = |t: &str| t.find('.').unwrap_or(t.len());
    if e != f || whole(&a) != whole(&b) || same < whole(&a) || !a[..same].bytes().any(|c| (b'1'..=b'9').contains(&c)) {
        return None;
    }
    let m = shortened(&a[..same], 20);
    let m = m.trim_end_matches('.');
    Some(if e.is_empty() { m.to_string() } else { format!("{m}e{e}") })
}

fn decimal(mut n: Nat) -> String {
    let mut groups = Vec::new();
    while !n.is_empty() {
        let (q, r) = nat_divrem_small(&n, 1_000_000_000);
        groups.push(r);
        n = q;
    }
    let first = groups.pop().unwrap_or(0).to_string();
    groups.iter().rev().fold(first, |s, g| format!("{s}{g:09}"))
}
