//! The checker's walk over an expression with function calls. It shares nothing with `numeric/calls.rs` but the certificate's type.
//!
//! The text is read by this checker's own parser (`parse_calls`), and so is the `read` the engine printed; the two trees must be the same. The
//! tree is then walked in post-order with a cursor over the certificate. A part with no call is an exact fraction. At every call the next entry
//! is claimed (`between_core`, the same claims as for a single function) and, if it holds, its ends are what goes upward. Everything between calls
//! is interval arithmetic on this module's own end type, rounded outwards at 256 bits. Nothing here takes the engine's word for a number: an
//! entry that is wrong, missing, extra or out of order is a disagreement, never a proof.

use super::*;
use crate::numeric::calls::{Diff, Entry};

/// Why the walk stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Halt {
    /// An exact bad argument or a zero divisor, with the engine's status for it.
    Error(u8),
    /// A claim that is shown to be false, a missing or extra entry, trees that differ.
    Wrong,
    /// This method cannot tell.
    Unsure,
}

type Ck<T> = Result<T, Halt>;

/// The most bits an end of the certificate may have.
const WIDE: u64 = 4 * KEEP;
/// Exponents, and sizes in bits, past 2^20 are not worked with.
const BOUND: i64 = 1 << 20;
/// exp takes arguments to this size.
const LIMIT: u64 = 10_000;
/// Function calls in one expression.
const CALLS: usize = 64;
/// The whole powers that are read.
const POWERS: u32 = 64;

// ------------------------------------------------------------------ signed ends

/// A signed end: ±m·2^e. Zero is written with the exponent 0.
#[derive(Clone)]
struct S {
    neg: bool,
    f: F,
}

fn zero_s() -> S {
    S { neg: false, f: F { m: Big::zero(), e: 0 } }
}

fn is_zero(x: &S) -> bool {
    x.f.m.is_zero()
}

fn norm(neg: bool, f: F) -> S {
    if f.m.is_zero() { zero_s() } else { S { neg, f } }
}

fn sign_of(x: &S) -> i8 {
    if is_zero(x) {
        0
    } else if x.neg {
        -1
    } else {
        1
    }
}

/// The place of the top bit.
fn top(x: &S) -> i64 {
    x.f.m.bits() as i64 + x.f.e
}

/// An end that has no more than 2^20 bits before or after its point.
fn sized(x: &S) -> Ck<()> {
    if is_zero(x) || (x.f.e >= -BOUND && top(x) <= BOUND) { Ok(()) } else { Err(Halt::Unsure) }
}

fn s_cmp(a: &S, b: &S) -> Ordering {
    let (p, q) = (sign_of(a), sign_of(b));
    if p != q {
        return p.cmp(&q);
    }
    match p {
        0 => Ordering::Equal,
        1 => cmp(&a.f.m, a.f.e, &b.f.m, b.f.e),
        _ => cmp(&b.f.m, b.f.e, &a.f.m, a.f.e),
    }
}

fn s_neg(x: &S) -> S {
    if is_zero(x) { zero_s() } else { S { neg: !x.neg, f: x.f.clone() } }
}

/// An end of the certificate. A zero written with an exponent that is not 0 is a disagreement; anything else `signed` refuses is not read.
fn s_of(x: &End) -> Ck<S> {
    if x.m.is_empty() && x.e != 0 {
        return Err(Halt::Wrong);
    }
    let (m, e) = signed(x).ok_or(Halt::Unsure)?;
    if m.bits() > WIDE {
        return Err(Halt::Unsure);
    }
    Ok(norm(m.neg, F { m: size(&m), e }))
}

/// The end as the fraction it is, if that is not past the checker's own size.
fn q_of(x: &S) -> Option<Q> {
    if is_zero(x) {
        return Some((Big::zero(), one()));
    }
    let (bits, e) = (x.f.m.bits() as i64, x.f.e);
    if bits + e.abs() > CHECK_MAX_BITS as i64 {
        return None;
    }
    let m = if x.neg { x.f.m.clone().neg() } else { x.f.m.clone() };
    Some(if e >= 0 { (shl(&m, e), one()) } else { (m, shl(&one(), -e)) })
}

/// Two ends around n/d, the lower one rounded down and the upper one up.
fn rat_ends((n, d): &Q) -> (S, S) {
    if n.is_zero() {
        return (zero_s(), zero_s());
    }
    let [down, up] = ratio(&size(n), d);
    if n.neg { (norm(true, up), norm(true, down)) } else { (norm(false, down), norm(false, up)) }
}

/// v·2^e cut to 256 bits: rounded up for an upper end, down for a lower one. A negative v rounds its size the other way.
fn rnd(v: &Big, e: i64, up: bool) -> S {
    norm(v.neg, cut(&size(v), e, up != v.neg))
}

fn s_add(a: &S, b: &S, up: bool) -> S {
    if is_zero(a) {
        return b.clone();
    }
    if is_zero(b) {
        return a.clone();
    }
    let (x, y) = if top(a) >= top(b) { (a, b) } else { (b, a) };
    let with_sign = |s: &S, m: Big| if s.neg { m.neg() } else { m };
    let room = 2 * KEEP as i64;
    let unit = x.f.e - room;
    if top(y) <= unit {
        // y is smaller than one unit of x's last bit, so one unit (or none) stands for it
        let extra: i64 = if up && !y.neg {
            1
        } else if !up && y.neg {
            -1
        } else {
            0
        };
        let v = with_sign(x, shl(&x.f.m, room)).add(&Big::of_i64(extra));
        return rnd(&v, unit, up);
    }
    let k = x.f.e.min(y.f.e);
    let v = with_sign(x, shl(&x.f.m, x.f.e - k)).add(&with_sign(y, shl(&y.f.m, y.f.e - k)));
    rnd(&v, k, up)
}

/// An exponent sum or product that cannot wrap: saturating, then held to ±2^40, which `sized` refuses (as it does anything past 2^20), so an out-of-range
/// result is `Unsure` and not a wrapped number (the bound argument still holds; this is the belt to its braces).
fn held(e: i64) -> i64 {
    e.clamp(-(1 << 40), 1 << 40)
}

fn s_mul(a: &S, b: &S, up: bool) -> S {
    if is_zero(a) || is_zero(b) {
        return zero_s();
    }
    let neg = a.neg != b.neg;
    norm(neg, cut(&a.f.m.mul(&b.f.m), held(a.f.e.saturating_add(b.f.e)), up != neg))
}

/// a over b, for a b that is not 0.
fn s_div(a: &S, b: &S, up: bool) -> S {
    if is_zero(a) {
        return zero_s();
    }
    let neg = a.neg != b.neg;
    let [down, above] = ratio(&a.f.m, &b.f.m);
    let f = if up != neg { above } else { down };
    norm(neg, F { m: f.m, e: held(f.e.saturating_add(a.f.e).saturating_sub(b.f.e)) })
}

fn smallest(v: Vec<S>) -> S {
    v.into_iter().reduce(|a, b| if s_cmp(&a, &b).is_le() { a } else { b }).unwrap_or_else(zero_s)
}

fn largest(v: Vec<S>) -> S {
    v.into_iter().reduce(|a, b| if s_cmp(&a, &b).is_ge() { a } else { b }).unwrap_or_else(zero_s)
}

// ------------------------------------------------------------------ intervals

type Iv = (S, S);

fn iv_add(a: &Iv, b: &Iv) -> Iv {
    (s_add(&a.0, &b.0, false), s_add(&a.1, &b.1, true))
}

fn iv_neg(a: &Iv) -> Iv {
    (s_neg(&a.1), s_neg(&a.0))
}

fn corners<'a>(a: &'a Iv, b: &'a Iv) -> [(&'a S, &'a S); 4] {
    [(&a.0, &b.0), (&a.0, &b.1), (&a.1, &b.0), (&a.1, &b.1)]
}

fn iv_mul(a: &Iv, b: &Iv) -> Iv {
    let low = corners(a, b).iter().map(|(x, y)| s_mul(x, y, false)).collect();
    let high = corners(a, b).iter().map(|(x, y)| s_mul(x, y, true)).collect();
    (smallest(low), largest(high))
}

/// a over b, for a b that is above 0 or below 0 at both ends.
fn iv_div(a: &Iv, b: &Iv) -> Ck<Iv> {
    if !(sign_of(&b.0) > 0 || sign_of(&b.1) < 0) {
        return Err(Halt::Unsure);
    }
    let low = corners(a, b).iter().map(|(x, y)| s_div(x, y, false)).collect();
    let high = corners(a, b).iter().map(|(x, y)| s_div(x, y, true)).collect();
    Ok((smallest(low), largest(high)))
}

/// f^k for f at least 0, rounded one way at every step (so it is a bound on the true power).
fn f_pow(f: &F, mut k: u32, up: bool) -> F {
    let mut r = F { m: one(), e: 0 };
    let mut b = f.clone();
    while k > 0 {
        if k & 1 == 1 {
            r = cut(&r.m.mul(&b.m), held(r.e.saturating_add(b.e)), up);
        }
        k >>= 1;
        if k > 0 {
            b = cut(&b.m.mul(&b.m), held(b.e.saturating_mul(2)), up);
        }
    }
    r
}

fn iv_pow(a: &Iv, k: u32) -> Iv {
    let unit = S { neg: false, f: F { m: one(), e: 0 } };
    if k == 0 {
        return (unit.clone(), unit);
    }
    // the size of x^k, bounded from below (`up` false) or above
    let mag = |x: &S, up: bool| norm(false, f_pow(&x.f, k, up));
    let (lo, hi) = (&a.0, &a.1);
    if k % 2 == 1 {
        let l = if sign_of(lo) >= 0 { mag(lo, false) } else { s_neg(&mag(&s_neg(lo), true)) };
        let h = if sign_of(hi) >= 0 { mag(hi, true) } else { s_neg(&mag(&s_neg(hi), false)) };
        (l, h)
    } else if sign_of(lo) >= 0 {
        (mag(lo, false), mag(hi, true))
    } else if sign_of(hi) <= 0 {
        (mag(&s_neg(hi), false), mag(&s_neg(lo), true))
    } else {
        let (x, y) = (mag(&s_neg(lo), true), mag(hi, true));
        (zero_s(), if s_cmp(&x, &y).is_ge() { x } else { y })
    }
}

// ------------------------------------------------------------------ values

#[derive(Clone)]
enum Val {
    /// A part with no call, or an exact call: n/d in lowest terms.
    Exact(Q),
    /// Between two ends.
    Within(S, S),
}

fn iv_of(v: &Val) -> Iv {
    match v {
        Val::Exact(q) => rat_ends(q),
        Val::Within(l, u) => (l.clone(), u.clone()),
    }
}

fn norm_q(v: Q) -> Q {
    if v.0.is_zero() { (Big::zero(), one()) } else { reduce(v) }
}

fn wrapped(out: Iv) -> Ck<Val> {
    sized(&out.0)?;
    sized(&out.1)?;
    Ok(Val::Within(out.0, out.1))
}

/// `+ - * /` on two values. Two exact values stay exact; otherwise an exact one is first a point between two ends.
fn arith(op: u8, l: &Val, r: &Val) -> Ck<Val> {
    if let (Val::Exact(a), Val::Exact(b)) = (l, r) {
        let v = combine(op, a, b).map_err(|s| match s {
            Stop::Error(c) => Halt::Error(c),
            Stop::Unknown => Halt::Unsure,
        })?;
        return Ok(Val::Exact(norm_q(v)));
    }
    if let (b'/', Val::Exact(b)) = (op, r) {
        if b.0.is_zero() {
            return Err(Halt::Error(ERR_DIV_BY_ZERO));
        }
    }
    let (a, b) = (iv_of(l), iv_of(r));
    wrapped(match op {
        b'+' => iv_add(&a, &b),
        b'-' => iv_add(&a, &iv_neg(&b)),
        b'*' => iv_mul(&a, &b),
        _ => iv_div(&a, &b)?,
    })
}

/// The whole power a node's exponent says, 0 to 64.
fn exponent(n: &CNode) -> Option<u32> {
    match n {
        CNode::Lit { neg: false, digits } => {
            let t = digits.trim_start_matches('0');
            if t.len() > 2 {
                return None;
            }
            let k = if t.is_empty() { 0 } else { t.parse::<u32>().ok()? };
            (k <= POWERS).then_some(k)
        }
        _ => None,
    }
}

fn power(base: &Val, k: u32) -> Ck<Val> {
    match base {
        Val::Exact((n, d)) => {
            if k == 0 {
                return Ok(Val::Exact((one(), one())));
            }
            if n.bits().max(d.bits()).saturating_mul(k as u64) > CHECK_MAX_BITS {
                return Err(Halt::Unsure);
            }
            Ok(Val::Exact((big_pow(n, k as u64), big_pow(d, k as u64))))
        }
        Val::Within(l, u) => wrapped(iv_pow(&(l.clone(), u.clone()), k)),
    }
}

/// Whether |n/d| is above `limit`.
fn beyond_q((n, d): &Q, limit: u64) -> bool {
    cmp(&size(n), 0, &d.mul(&Big::of_u64(limit)), 0).is_gt()
}

fn beyond_s(x: &S, limit: u64) -> bool {
    cmp(&x.f.m, x.f.e, &Big::of_u64(limit), 0).is_gt()
}

// ------------------------------------------------------------------ the walk

struct Walk<'a> {
    cert: &'a [Entry],
    /// How many entries have been used.
    at: usize,
}

impl Walk<'_> {
    /// The value of the expression, with every call claimed from the certificate.
    fn run(&mut self, nodes: &[CNode], root: usize) -> Ck<Val> {
        if nodes.iter().filter(|n| matches!(n, CNode::Call(..))).count() > CALLS {
            return Err(Halt::Unsure);
        }
        let mut vals: Vec<Val> = Vec::with_capacity(nodes.len());
        for n in nodes {
            spend(64);
            let v = match n {
                CNode::Lit { neg, digits } => {
                    spend(digits.len() / 8 + 1);
                    let mag = limbs_of(&digits.bytes().rev().map(|c| c - b'0').collect::<Vec<u8>>());
                    Val::Exact((Big { neg: *neg && !mag.is_empty(), mag }, one()))
                }
                CNode::Bin(b'^', l, r) => {
                    let k = nodes.get(*r).and_then(exponent).ok_or(Halt::Unsure)?;
                    power(&vals[*l], k)?
                }
                CNode::Bin(op, l, r) => arith(*op, &vals[*l], &vals[*r])?,
                CNode::Call(f, c) => {
                    let arg = vals[*c].clone();
                    self.call(*f, &arg)?
                }
            };
            vals.push(v);
        }
        vals.get(root).cloned().ok_or(Halt::Unsure)
    }

    /// One call: the argument's domain, then the next entry of the certificate.
    fn call(&mut self, f: u8, arg: &Val) -> Ck<Val> {
        spend(100_000);
        let func = *[Function::Exp, Function::Log, Function::Log2, Function::Sqrt].get(f as usize).ok_or(Halt::Unsure)?;
        match (arg, func) {
            (Val::Exact(q), Function::Exp) if beyond_q(q, LIMIT) => return Err(Halt::Unsure),
            (Val::Exact((n, _)), Function::Log | Function::Log2) if n.sign() <= 0 => return Err(Halt::Error(ERR_BAD_ARG)),
            (Val::Exact((n, _)), Function::Sqrt) if n.neg => return Err(Halt::Error(ERR_BAD_ARG)),
            (Val::Within(l, u), Function::Exp) if beyond_s(l, LIMIT) || beyond_s(u, LIMIT) => return Err(Halt::Unsure),
            // the range of the argument must show it is good
            (Val::Within(l, _), Function::Log | Function::Log2) if sign_of(l) <= 0 => return Err(Halt::Unsure),
            (Val::Within(l, _), Function::Sqrt) if sign_of(l) < 0 => return Err(Halt::Unsure),
            _ => {}
        }
        let entry = self.cert.get(self.at).ok_or(Halt::Wrong)?;
        self.at += 1;
        match (entry, arg) {
            (Entry::Value(t), Val::Exact(x)) => {
                let (p, r) = number(t, 0).filter(|_| !t.contains(['.', 'e', 'E', ':'])).ok_or(Halt::Wrong)?;
                if exact_of(func, x, &p, &r) == Some(true) { Ok(Val::Exact(norm_q((p, r)))) } else { Err(Halt::Wrong) }
            }
            (Entry::Value(_), Val::Within(..)) => Err(Halt::Unsure),
            (Entry::Ends { lower, upper, nats }, _) => ends_claim(func, arg, lower, upper, nats.as_ref()),
        }
    }
}

/// The entry's two ends as the call's value: shown by `between_core` from the argument's two ends, or not.
fn ends_claim(func: Function, arg: &Val, lower: &End, upper: &End, nats: Option<&(End, End)>) -> Ck<Val> {
    // every end is looked at first, so that a zero written with an exponent is a disagreement wherever it stands
    let (l, u) = (s_of(lower)?, s_of(upper)?);
    if let Some((a, z)) = nats {
        s_of(a)?;
        s_of(z)?;
    }
    if s_cmp(&l, &u).is_gt() || (func == Function::Sqrt && sign_of(&u) < 0) {
        return Err(Halt::Wrong);
    }
    let (low, high) = match arg {
        Val::Exact(q) => (q.clone(), q.clone()),
        Val::Within(a, z) => (q_of(a).ok_or(Halt::Unsure)?, q_of(z).ok_or(Halt::Unsure)?),
    };
    let (sl, su) = (signed(lower).ok_or(Halt::Unsure)?, signed(upper).ok_or(Halt::Unsure)?);
    let question = Question::Of(func, "");
    match between_core(&question, &sl, &su, nats, &At::Number(low), &At::Number(high)) {
        Some(Claim::True) => Ok(Val::Within(l, u)),
        Some(Claim::False) => Err(Halt::Wrong),
        _ => Err(Halt::Unsure),
    }
}

// ------------------------------------------------------------------ the text and the root

fn lit_value(neg: bool, digits: &str) -> (bool, &str) {
    let t = digits.trim_start_matches('0');
    (neg && !t.is_empty(), t)
}

/// Whether two node tables are one tree (numbers by value).
fn same_tree(a: &[CNode], b: &[CNode]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|(x, y)| match (x, y) {
            (CNode::Lit { neg: n1, digits: d1 }, CNode::Lit { neg: n2, digits: d2 }) => lit_value(*n1, d1) == lit_value(*n2, d2),
            (CNode::Bin(o1, l1, r1), CNode::Bin(o2, l2, r2)) => o1 == o2 && l1 == l2 && r1 == r2,
            (CNode::Call(f1, c1), CNode::Call(f2, c2)) => f1 == f2 && c1 == c2,
            _ => false,
        })
}

/// The tree of `text`, which the tree of `shown` (the engine's own reading, fully bracketed) must also be.
fn parsed(text: &str, shown: &str) -> Ck<(Vec<CNode>, usize)> {
    let (nodes, root) = parse_calls(text).ok_or(Halt::Unsure)?;
    let (other, root2) = parse_calls(shown).ok_or(Halt::Unsure)?;
    if root != root2 || !same_tree(&nodes, &other) {
        return Err(Halt::Wrong);
    }
    Ok((nodes, root))
}

/// The question as the reply printed it: `read` is `expr: …`, and with a `got` it goes on with `; got: …`.
fn shown_of(read: &str) -> Ck<&str> {
    let t = read.strip_prefix("expr: ").ok_or(Halt::Unsure)?;
    Ok(t.split("; got:").next().unwrap_or(t).trim())
}

/// A reply's two ends, if what is printed lies on or outside them (a printed number that is not read is not checked).
fn reply_ends(b: &Bounds) -> Ck<Iv> {
    let (l, u) = (s_of(&b.lower)?, s_of(&b.upper)?);
    let (lo, hi) = (signed(&b.lower).ok_or(Halt::Unsure)?, signed(&b.upper).ok_or(Halt::Unsure)?);
    let first = against(&lo, &b.shown[0]).ok_or(Halt::Unsure)?;
    let second = against(&hi, &b.shown[1]).ok_or(Halt::Unsure)?;
    if first.is_lt() || second.is_gt() {
        return Err(Halt::Wrong);
    }
    Ok((l, u))
}

/// The reply's answer against the value the walk found: the same exact number, or ends that hold the walk's.
fn root_claim(v: &Val, claimed: &Answer) -> Ck<()> {
    match (claimed, v) {
        (Answer::Exact(t), Val::Exact((n, d))) => {
            let (p, r) = number(t, 0).filter(|_| !t.contains(['.', 'e', 'E', ':'])).ok_or(Halt::Wrong)?;
            if p.mul(d) == r.mul(n) { Ok(()) } else { Err(Halt::Wrong) }
        }
        (Answer::Exact(_), Val::Within(..)) => Err(Halt::Wrong),
        (Answer::Within(b), Val::Within(cl, cu)) => {
            let (rl, ru) = reply_ends(b)?;
            if s_cmp(&rl, cl).is_le() && s_cmp(cu, &ru).is_le() {
                Ok(())
            } else if s_cmp(cu, &rl).is_lt() || s_cmp(cl, &ru).is_gt() {
                // the true value is in the walk's ends, which are out of the reply's
                Err(Halt::Wrong)
            } else {
                Err(Halt::Unsure)
            }
        }
        (Answer::Within(_), Val::Exact(_)) => Err(Halt::Unsure),
        (Answer::Infinite(_), _) => Err(Halt::Wrong),
    }
}

fn verdict_of(r: Ck<()>) -> u8 {
    match r {
        Ok(()) => V_PASS,
        Err(Halt::Unsure) => V_ERROR_UNCHECKED,
        // an error where the engine found a value is a disagreement too
        Err(Halt::Wrong | Halt::Error(_)) => V_WRONG,
    }
}

fn expr_run(text: &str, read: &str, claimed: &Answer, cert: &[Entry]) -> Ck<()> {
    let (nodes, root) = parsed(text, shown_of(read)?)?;
    let mut w = Walk { cert, at: 0 };
    let v = w.run(&nodes, root)?;
    if w.at != cert.len() {
        return Err(Halt::Wrong);
    }
    root_claim(&v, claimed)
}

/// `V_PASS` when the expression's value (from the text and from `read`, with the certificate's calls shown) lies where `claimed` says;
/// `V_WRONG` when it is shown not to, or the certificate has a wrong, missing or extra entry; `V_ERROR_UNCHECKED` when this method cannot tell.
pub fn check_expr_calls(text: &str, read: &str, claimed: &Answer, cert: &[Entry]) -> u8 {
    bounded(|| verdict_of(expr_run(text, read, claimed, cert)))
}

/// `V_ERROR_CONFIRMED` when the walk meets the same error (`status`) as the engine, with every entry before it as the certificate has it.
pub fn check_expr_calls_error(text: &str, read: &str, status: u8, cert: &[Entry]) -> u8 {
    bounded(|| {
        let run = || -> Ck<bool> {
            let (nodes, root) = parsed(text, shown_of(read)?)?;
            let mut w = Walk { cert, at: 0 };
            match w.run(&nodes, root) {
                Err(Halt::Error(c)) if w.at == cert.len() => Ok(c == status),
                // the walk stopped on another entry than the engine's last
                Err(Halt::Error(_)) => Ok(false),
                Err(h) => Err(h),
                Ok(_) => Ok(false),
            }
        };
        match run() {
            Ok(true) => V_ERROR_CONFIRMED,
            Ok(false) => V_WRONG,
            Err(Halt::Unsure) => V_ERROR_UNCHECKED,
            Err(_) => V_WRONG,
        }
    })
}

// ------------------------------------------------------------------ comparing two values

/// One side of a comparison, as the engine worked it out.
pub struct CmpSide<'a> {
    /// The side's text as the engine read it (decimals already fractions).
    pub text: &'a str,
    pub answer: &'a Answer,
    pub certificate: &'a [Entry],
    /// Whether the side has a function call. A side with none is exact and follows `math_eval`'s rules.
    pub calls: bool,
}

fn exact_text(t: &str) -> Ck<Q> {
    let (nodes, root) = parse_text(t).ok_or(Halt::Unsure)?;
    match eval(&nodes, root) {
        Ok(q) => Ok(norm_q(q)),
        Err(Stop::Unknown) => Err(Halt::Unsure),
        Err(Stop::Error(_)) => Err(Halt::Wrong),
    }
}

/// The value of a side from its text and from the reading printed in `read`, and the side's answer checked against it.
fn side_value(side: &CmpSide, shown: &str) -> Ck<Val> {
    let v = if side.calls {
        let (nodes, root) = parsed(side.text, shown)?;
        let mut w = Walk { cert: side.certificate, at: 0 };
        let v = w.run(&nodes, root)?;
        if w.at != side.certificate.len() {
            return Err(Halt::Wrong);
        }
        v
    } else {
        let (a, b) = (exact_text(side.text)?, exact_text(shown)?);
        if a.0 != b.0 || a.1 != b.1 {
            return Err(Halt::Wrong);
        }
        Val::Exact(a)
    };
    root_claim(&v, side.answer)?;
    Ok(v)
}

fn q_cmp(x: &Q, y: &Q) -> Ordering {
    less(x, y).0.sign().cmp(&0)
}

fn q_ends(v: &Val) -> Ck<(Q, Q)> {
    match v {
        Val::Exact(q) => Ok((q.clone(), q.clone())),
        Val::Within(l, u) => Ok((q_of(l).ok_or(Halt::Unsure)?, q_of(u).ok_or(Halt::Unsure)?)),
    }
}

/// `left op right` from the two ends of each side (by the table); a side is exact when its two ends are equal.
fn table(op: &str, (l1, u1): &(Q, Q), (l2, u2): &(Q, Q)) -> Ck<Option<bool>> {
    use Ordering::{Equal, Greater, Less};
    let (ul, lu) = (q_cmp(u1, l2), q_cmp(l1, u2));
    let same = q_cmp(l1, u1) == Equal && q_cmp(l2, u2) == Equal && q_cmp(l1, l2) == Equal;
    Ok(match op {
        "lt" => if ul == Less { Some(true) } else if lu != Less { Some(false) } else { None },
        "le" => if ul != Greater { Some(true) } else if lu == Greater { Some(false) } else { None },
        "gt" => if lu == Greater { Some(true) } else if ul != Greater { Some(false) } else { None },
        "ge" => if lu != Less { Some(true) } else if ul == Less { Some(false) } else { None },
        "ne" => if ul == Less || lu == Greater { Some(true) } else if same { Some(false) } else { None },
        "eq" => if same { Some(true) } else if ul == Less || lu == Greater { Some(false) } else { None },
        _ => return Err(Halt::Wrong),
    })
}

fn compare_run(read: &str, op: &str, left: &CmpSide, right: &CmpSide, holds: Option<bool>, diff: &Diff) -> Ck<()> {
    let inner = read.strip_prefix('(').and_then(|r| r.strip_suffix(')')).ok_or(Halt::Wrong)?;
    let mark = format!(" {op} ");
    let at = inner.find(&mark).ok_or(Halt::Wrong)?;
    let (a, b) = (side_value(left, &inner[..at])?, side_value(right, &inner[at + mark.len()..])?);
    let (first, second) = (q_ends(&a)?, q_ends(&b)?);
    // this checker's own table must reach the engine's decision; where the engine could not decide, it need not
    match (holds, table(op, &first, &second)?) {
        (None, _) => {}
        (Some(h), Some(m)) if h == m => {}
        (Some(_), Some(_)) => return Err(Halt::Wrong),
        (Some(_), None) => return Err(Halt::Unsure),
    }
    match diff {
        Diff::Exact(t) => {
            let (Val::Exact(x), Val::Exact(y)) = (&a, &b) else { return Err(Halt::Unsure) };
            let want = less(x, y);
            let (p, r) = number(t, 0).filter(|_| !t.contains(['.', 'e', 'E', ':'])).ok_or(Halt::Wrong)?;
            if p.mul(&want.1) == want.0.mul(&r) { Ok(()) } else { Err(Halt::Wrong) }
        }
        Diff::Within(bd) => {
            let (rl, ru) = reply_ends(bd)?;
            let (ql, qu) = (q_of(&rl).ok_or(Halt::Unsure)?, q_of(&ru).ok_or(Halt::Unsure)?);
            // left − right lies between l1 − u2 and u1 − l2, both worked out exactly
            let (lo, hi) = (less(&first.0, &second.1), less(&first.1, &second.0));
            if q_cmp(&ql, &lo).is_le() && q_cmp(&hi, &qu).is_le() {
                Ok(())
            } else if q_cmp(&hi, &ql).is_lt() || q_cmp(&lo, &qu).is_gt() {
                Err(Halt::Wrong)
            } else {
                Err(Halt::Unsure)
            }
        }
    }
}

/// `V_PASS` when both sides are what the engine says (each from its own text and from `read`, with the certificate for a side with calls), this
/// checker's own table gives the engine's `holds` (or the engine could not decide), and the difference holds the true one.
pub fn check_compare_calls(read: &str, op: &str, left: &CmpSide, right: &CmpSide, holds: Option<bool>, diff: &Diff) -> u8 {
    bounded(|| verdict_of(compare_run(read, op, left, right, holds, diff)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::numeric::calls::{decide, difference, parse, solve, Judged};

    fn end(neg: bool, m: u32, e: i32) -> End {
        End { neg, m: if m == 0 { Vec::new() } else { vec![m] }, e }
    }

    fn bounds(lower: End, upper: End, shown: [&str; 2]) -> Bounds {
        Bounds { lower, upper, nats: None, shown: [shown[0].to_string(), shown[1].to_string()] }
    }

    /// What the checker says to the engine's own answer.
    fn honest(text: &str) -> u8 {
        let tree = parse(text).unwrap();
        let s = solve(&tree).unwrap();
        check_expr_calls(text, &format!("expr: {}", tree.show()), &s.answer, &s.certificate)
    }

    #[test]
    fn honest_answers_pass() {
        for text in [
            "2/(exp(1)*log(2))",
            "log2(2/(exp(1)*log(2)))",
            "log(448)",
            "exp(1*1/8)",
            "log(2)*2",
            "(exp(1)-3)^2",
            "(log(2)-1)^3",
            "(exp(1)-exp(1))^2",
            "(1/2)^2+exp(0)",
            "exp(0)+(1/2)^64",
            "exp(1)^0",
            "exp(0)^0",
            "0-exp(1)",
            "(-2)*exp(1)",
            "exp(1)*(1/3)",
            "log(2)*(2/3)",
            "sqrt(2)",
            "sqrt(4)+1",
            "log(exp(2)+exp(1)+exp(0))",
        ] {
            assert_eq!(honest(text), V_PASS, "{text}");
        }
    }

    /// log2(3) with the ends (1, 77/64) and honest nats is never proved.
    #[test]
    fn h1_log2_with_a_wrong_upper_end_is_not_proved() {
        let s = solve(&parse("log2(3)").unwrap()).unwrap();
        let Entry::Ends { nats, .. } = &s.certificate[0] else { panic!("an exact log2(3)") };
        let forged = [Entry::Ends { lower: end(false, 1, 0), upper: end(false, 77, -6), nats: nats.clone() }];
        let claimed = Answer::Within(bounds(end(false, 1, 0), end(false, 77, -6), ["1", "1.203125"]));
        assert_ne!(check_expr_calls("log2(3)", "expr: log2(3)", &claimed, &forged), V_PASS);
    }

    /// A zero with an exponent is a disagreement, and an upper end of 0 is never the vast branch of exp.
    #[test]
    fn h2_zero_mantissa_with_an_exponent() {
        let s = solve(&parse("log(2)").unwrap()).unwrap();
        let Entry::Ends { upper, nats, .. } = &s.certificate[0] else { panic!("an inexact log(2)") };
        let forged = [Entry::Ends { lower: end(false, 0, 41), upper: upper.clone(), nats: nats.clone() }];
        let claimed = Answer::Within(bounds(end(false, 0, 41), upper.clone(), ["0", "1"]));
        assert_eq!(check_expr_calls("log(2)", "expr: log(2)", &claimed, &forged), V_WRONG);
        let zero = || F { m: Big::zero(), e: 41 };
        let v = exp(false, &[zero(), zero()], false);
        assert!(v[1].e != NO_END, "an upper end of 0 is not above 2^39");
    }

    /// 0 − exp(1) has its signs right, and a reply of [−2, 3] is not proved.
    #[test]
    fn h3_zero_minus_exp_one() {
        let s = solve(&parse("exp(1)").unwrap()).unwrap();
        let claimed = Answer::Within(bounds(end(true, 2, 0), end(false, 3, 0), ["-2", "3"]));
        assert_eq!(check_expr_calls("0-exp(1)", "expr: (0 - exp(1))", &claimed, &s.certificate), V_WRONG);
    }

    /// The four roundings of an end: a lower end below the number and an upper end above it, for both signs.
    #[test]
    fn rounding_goes_outwards_for_both_signs() {
        for n in [1i64, -1] {
            let q: Q = (Big::of_i64(n), Big::of_u64(3));
            let (lo, hi) = rat_ends(&q);
            let (a, b) = (q_of(&lo).unwrap(), q_of(&hi).unwrap());
            assert_eq!(q_cmp(&a, &q), Ordering::Less, "lower end of {n}/3");
            assert_eq!(q_cmp(&b, &q), Ordering::Greater, "upper end of {n}/3");
        }
        let (third, minus) = (rat_ends(&(Big::of_u64(1), Big::of_u64(3))), rat_ends(&(Big::of_i64(-1), Big::of_u64(3))));
        for up in [false, true] {
            let sum = s_add(&third.0, &minus.1, up);
            let x = q_of(&sum).unwrap();
            let zero: Q = (Big::zero(), one());
            // 1/3 − 1/3 lies between the rounded ends
            assert!(if up { q_cmp(&x, &zero).is_ge() } else { q_cmp(&x, &zero).is_le() }, "sum rounded {}", if up { "up" } else { "down" });
        }
    }

    /// Nested powers of 64 on exp(10000) do not run away.
    #[test]
    fn m1_nested_powers_are_not_checked() {
        let s = solve(&parse("exp(10000)").unwrap()).unwrap();
        let mut text = String::from("exp(10000)");
        for _ in 0..9 {
            text = format!("({text})^64");
        }
        let claimed = Answer::Exact(String::from("1"));
        assert_eq!(check_expr_calls(&text, &format!("expr: {text}"), &claimed, &s.certificate), V_ERROR_UNCHECKED);
    }

    #[test]
    fn a_wrong_missing_extra_or_reordered_entry_is_never_proved() {
        let text = "exp(1)+exp(3)";
        let tree = parse(text).unwrap();
        let s = solve(&tree).unwrap();
        let read = format!("expr: {}", tree.show());
        let check = |cert: &[Entry]| check_expr_calls(text, &read, &s.answer, cert);
        assert_eq!(check(&s.certificate), V_PASS);
        let mut swapped = s.certificate.clone();
        swapped.swap(0, 1);
        let v = check(&swapped);
        assert!(v == V_WRONG || v == V_ERROR_UNCHECKED, "swapped: {v}");
        let v = check(&s.certificate[..1]);
        assert!(v == V_WRONG || v == V_ERROR_UNCHECKED, "missing: {v}");
        let mut extra = s.certificate.clone();
        extra.push(s.certificate[1].clone());
        let v = check(&extra);
        assert!(v == V_WRONG || v == V_ERROR_UNCHECKED, "extra: {v}");
        let mut one_wrong = s.certificate.clone();
        one_wrong[1] = s.certificate[0].clone();
        let v = check(&one_wrong);
        assert!(v == V_WRONG || v == V_ERROR_UNCHECKED, "one wrong entry: {v}");
    }

    /// A forged exact `Value` entry is a disagreement; so is one in the wrong form, or for an argument that is a range.
    #[test]
    fn a_forged_value_entry_is_never_proved() {
        // exp(0) is exactly 1: 2 is wrong, and `1.0` or `1e0` are not exact fractions
        let tree = parse("exp(0)").unwrap();
        let s = solve(&tree).unwrap();
        let read = format!("expr: {}", tree.show());
        assert_eq!(check_expr_calls("exp(0)", &read, &s.answer, &s.certificate), V_PASS);
        for (value, claimed) in [("2", "2"), ("1.0", "1"), ("1e0", "1")] {
            let v = check_expr_calls("exp(0)", &read, &Answer::Exact(claimed.to_string()), &[Entry::Value(value.to_string())]);
            assert_ne!(v, V_PASS, "Value {value:?}");
        }
        // exp(1) is not exact: a `Value` for it is wrong
        let tree = parse("exp(1)").unwrap();
        let v = check_expr_calls("exp(1)", &format!("expr: {}", tree.show()), &Answer::Exact(String::from("3")), &[Entry::Value(String::from("3"))]);
        assert_eq!(v, V_WRONG);
        // the argument of the outer exp is a range, so a `Value` for it cannot be confirmed
        let text = "exp(log(2))";
        let tree = parse(text).unwrap();
        let s = solve(&tree).unwrap();
        let mut forged = s.certificate.clone();
        forged[1] = Entry::Value(String::from("2"));
        let v = check_expr_calls(text, &format!("expr: {}", tree.show()), &Answer::Exact(String::from("2")), &forged);
        assert_ne!(v, V_PASS);
    }

    /// The nats ends of a log2 are proved like every other end; wrong or missing ones are never a proof.
    #[test]
    fn forged_or_missing_nats_are_never_proved() {
        let tree = parse("log2(3)").unwrap();
        let s = solve(&tree).unwrap();
        let read = format!("expr: {}", tree.show());
        assert_eq!(check_expr_calls("log2(3)", &read, &s.answer, &s.certificate), V_PASS);
        let Entry::Ends { lower, upper, .. } = s.certificate[0].clone() else { panic!("an inexact log2(3)") };
        for nats in [None, Some((end(false, 1, 0), end(false, 1, 0))), Some((end(false, 1, 1), end(false, 3, 0)))] {
            let forged = [Entry::Ends { lower: lower.clone(), upper: upper.clone(), nats }];
            assert_ne!(check_expr_calls("log2(3)", &read, &s.answer, &forged), V_PASS);
        }
    }

    #[test]
    fn a_reply_that_reads_another_expression_is_wrong() {
        let tree = parse("exp(1)+1").unwrap();
        let s = solve(&tree).unwrap();
        assert_eq!(check_expr_calls("exp(1)+1", "expr: (exp(1) + 2)", &s.answer, &s.certificate), V_WRONG);
    }

    #[test]
    fn errors_are_confirmed_only_for_their_own_status() {
        for (text, status) in [("1/(exp(0)-1)", ERR_DIV_BY_ZERO), ("log(1-1)", ERR_BAD_ARG), ("sqrt(0-1)", ERR_BAD_ARG)] {
            let tree = parse(text).unwrap();
            let failed = solve(&tree).unwrap_err();
            let read = format!("expr: {}", tree.show());
            assert_eq!(check_expr_calls_error(text, &read, status, &failed.certificate), V_ERROR_CONFIRMED, "{text}");
            let other = if status == ERR_BAD_ARG { ERR_DIV_BY_ZERO } else { ERR_BAD_ARG };
            assert_eq!(check_expr_calls_error(text, &read, other, &failed.certificate), V_WRONG, "{text}");
        }
    }

    #[test]
    fn a_comparison_is_checked_from_the_sides() {
        let ls = solve(&parse("exp(1)").unwrap()).unwrap();
        // a side with no call is an exact number
        let right = Answer::Exact(String::from("3"));
        let holds = match decide(&ls.answer, "lt", &right) {
            Some(Judged::True) => Some(true),
            Some(Judged::False) => Some(false),
            _ => None,
        };
        assert_eq!(holds, Some(true));
        let diff = difference(&ls.answer, &right).unwrap();
        let left_side = CmpSide { text: "exp(1)", answer: &ls.answer, certificate: &ls.certificate, calls: true };
        let right_side = CmpSide { text: "3", answer: &right, certificate: &[], calls: false };
        assert_eq!(check_compare_calls("(exp(1) lt 3)", "lt", &left_side, &right_side, Some(true), &diff), V_PASS);
        assert_eq!(check_compare_calls("(exp(1) lt 3)", "lt", &left_side, &right_side, Some(false), &diff), V_WRONG);
        assert_eq!(check_compare_calls("(exp(1) lt 3)", "lt", &left_side, &right_side, None, &diff), V_PASS);
    }
}
