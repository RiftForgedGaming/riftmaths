//! Polynomial problems with known answers. The answer comes first: factors are chosen
//! and multiplied out with the checker's whole numbers (`Big`), never with the engine.
//!
//! Problems are made in groups: one opcode (or expansion, `OP_NONE`) and one digit tier, each with a random stream of its own. A tier is the
//! digits of the largest coefficient part in the polynomials the opcode receives: 1 to 5, 6 to 10 or 11 to 20.

use super::splitmix64;
use crate::check::{gcd_degree_mod, mul_big_poly, Big, PRIMES};
use crate::poly::*;
use crate::tools::*;

pub const TIERS: [u32; 3] = [5, 10, 20];

/// Expansion and the 13 opcodes.
pub const POLY_GROUPS: [u16; 14] = [
    OP_NONE, OP_POLY_ADD, OP_POLY_SUB, OP_POLY_MUL, OP_POLY_DIVMOD, OP_POLY_PREM, OP_POLY_CONTENT, OP_POLY_EXQUO, OP_POLY_DERIV, OP_POLY_GCD, OP_POLY_SQFREE,
    OP_POLY_RATROOTS, OP_POLY_FACTOR, OP_POLY_REALROOTS,
];

/// Products of factors that take the engine down paths random ones almost never do: a factor search whose candidate does not divide, and
/// split points that turn out to be roots.
const RARE: &[(u16, &[&[i64]])] = &[
    (OP_POLY_FACTOR, &[&[16, 0, -4, 0, 1]]),
    (OP_POLY_FACTOR, &[&[9, 0, -2, 0, 1]]),
    (OP_POLY_REALROOTS, &[&[7, 6], &[9, 7]]),
    (OP_POLY_REALROOTS, &[&[-1, 1], &[-5, 6]]),
    (OP_POLY_REALROOTS, &[&[-8, 5], &[-51, 28]]),
    (OP_POLY_REALROOTS, &[&[-1, 1], &[6, 1], &[-1, 7]]),
];

/// Whole-number coefficients, lowest power first; no high zeros, and the zero polynomial is empty.
pub type Poly = Vec<Big>;

#[derive(Clone, Debug)]
pub enum Expected {
    /// The text of the result, then of each side result.
    Values(Vec<String>),
    /// The distinct linear and quadratic factors: one interval for each of their real roots. Then the text of their product.
    Roots(Vec<Poly>, String),
    Error(u8),
}

#[derive(Clone, Debug)]
pub struct PolyProblem {
    pub text: String,
    pub expected: Expected,
    /// Whether an argument has a fraction.
    pub fraction: bool,
    /// The kind (each has a cap of its own), and whether the problem is at the highest degree it allows.
    pub kind: usize,
    pub top: bool,
}

// ------------------------------------------------------------------ whole-number polynomials

fn int(x: i64) -> Big {
    Big::of_i64(x)
}

fn trimmed(mut p: Poly) -> Poly {
    while p.last().is_some_and(Big::is_zero) {
        p.pop();
    }
    p
}

fn deg(p: &Poly) -> u32 {
    p.len().saturating_sub(1) as u32
}

fn lead(p: &Poly) -> &Big {
    p.last().unwrap()
}

fn mul(x: &Poly, y: &Poly) -> Poly {
    if x.is_empty() || y.is_empty() {
        return Vec::new();
    }
    trimmed(mul_big_poly(x, y))
}

fn scaled(x: &Poly, k: &Big) -> Poly {
    trimmed(x.iter().map(|c| c.mul(k)).collect())
}

fn add(x: &Poly, y: &Poly) -> Poly {
    let at = |p: &Poly, i: usize| p.get(i).cloned().unwrap_or(Big::zero());
    trimmed((0..x.len().max(y.len())).map(|i| at(x, i).add(&at(y, i))).collect())
}

fn power(x: &Poly, k: u32) -> Poly {
    (0..k).fold(vec![int(1)], |p, _| mul(&p, x))
}

fn big_power(x: &Big, k: u32) -> Big {
    (0..k).fold(int(1), |p, _| p.mul(x))
}

fn derivative(x: &Poly) -> Poly {
    trimmed(x.iter().enumerate().skip(1).map(|(i, c)| c.mul(&int(i as i64))).collect())
}

/// Content taken out, leading coefficient positive.
fn primitive(x: &Poly) -> Poly {
    let mut g = x.iter().fold(Big::zero(), |g, c| g.gcd(c));
    if lead(x).sign() < 0 {
        g = g.neg();
    }
    x.iter().map(|c| c.over(&g)).collect()
}

/// n/d in lowest terms, with d > 0.
fn reduced(n: &Big, d: &Big) -> (Big, Big) {
    let g = n.gcd(d);
    let g = if d.sign() < 0 { g.neg() } else { g };
    (n.over(&g), d.over(&g))
}

fn number(n: &Big, d: &Big) -> String {
    let (n, d) = reduced(n, d);
    if d == int(1) {
        n.decimal()
    } else {
        format!("{}/{}", n.decimal(), d.decimal())
    }
}

/// p/d as the engine writes a polynomial.
pub fn poly_text(p: &Poly, d: &Big) -> String {
    let mut s = String::new();
    for (e, c) in p.iter().enumerate().rev().filter(|(_, c)| !c.is_zero()) {
        let c = number(c, d);
        let (minus, c) = c.strip_prefix('-').map_or((false, c.as_str()), |m| (true, m));
        s.push_str(match (s.is_empty(), minus) {
            (true, false) => "",
            (true, true) => "-",
            (false, false) => " + ",
            (false, true) => " - ",
        });
        match (e, c) {
            (0, _) => s.push_str(c),
            (_, "1") => {}
            _ if c.contains('/') => s.push_str(&format!("({c})")),
            _ => s.push_str(c),
        }
        match e {
            0 => {}
            1 => s.push('x'),
            _ => s.push_str(&format!("x^{e}")),
        }
    }
    if s.is_empty() {
        s.push('0');
    }
    s
}

fn whole_text(p: &Poly) -> String {
    poly_text(p, &int(1))
}

/// Digits of the largest coefficient part of p/d.
fn digits(p: &Poly, d: &Big) -> u32 {
    let len = |x: &Big| x.decimal().trim_start_matches('-').len() as u32;
    p.iter().filter(|c| !c.is_zero()).map(|c| reduced(c, d)).map(|(n, d)| len(&n).max(len(&d))).max().unwrap_or(1)
}

fn in_tier(d: u32, tier: u32) -> bool {
    d <= tier && d > [0, 5, 10][TIERS.iter().position(|&t| t == tier).unwrap()]
}

/// No common factor, proved modulo a prime that divides neither leading coefficient.
fn coprime(x: &Poly, y: &Poly) -> bool {
    let p = PRIMES[0];
    let m = |q: &Poly| -> Vec<u64> { q.iter().map(|c| c.modulo(p)).collect() };
    let (x, y) = (m(x), m(y));
    x.last() != Some(&0) && y.last() != Some(&0) && gcd_degree_mod(x, y, p) == 0
}

/// -1, 0 or 1: the sign of p at n/d, for d > 0.
pub fn sign_at(p: &Poly, n: &Big, d: &Big) -> i8 {
    let top = p.len() as u32 - 1;
    let terms = p.iter().enumerate().map(|(i, c)| c.mul(&big_power(n, i as u32)).mul(&big_power(d, top - i as u32)));
    terms.fold(Big::zero(), |s, t| s.add(&t)).sign()
}

/// b² − 4ac of a quadratic.
fn discriminant(p: &Poly) -> Big {
    p[1].mul(&p[1]).add(&p[0].mul(&p[2]).mul(&int(-4)))
}

/// The distinct real roots of a linear or quadratic factor.
pub fn real_roots(p: &Poly) -> usize {
    if deg(p) == 1 || discriminant(p).sign() < 0 {
        (deg(p) == 1) as usize
    } else {
        2
    }
}

/// The real roots of a linear or quadratic factor between a and b (neither a root): by its signs there and at its turning point.
pub fn roots_between(p: &Poly, a: &(Big, Big), b: &(Big, Big)) -> usize {
    let (sa, sb) = (sign_at(p, &a.0, &a.1), sign_at(p, &b.0, &b.1));
    if sa != sb {
        return 1;
    }
    if deg(p) == 1 {
        return 0;
    }
    let (n, d) = reduced(&p[1].clone().neg(), &p[2].mul(&int(2)));
    let less = |x: &(Big, Big), y: &(Big, Big)| x.0.mul(&y.1).add(&y.0.mul(&x.1).neg()).sign() < 0;
    let turn = (n, d);
    if less(a, &turn) && less(&turn, b) && sign_at(p, &turn.0, &turn.1) == -sa {
        2
    } else {
        0
    }
}

// ------------------------------------------------------------------ arguments

/// An argument: its value num/den, and how to write it as a product where it can be.
struct Arg {
    num: Poly,
    den: Big,
    product: Option<String>,
}

/// k·∏ fᵢ^mᵢ (+ rest) as text, if the calls it asks for are within `POLY_MUL`'s caps, worked out in the parser's order.
fn product_text(k: &Big, factors: &[(Poly, u32)], rest: &Poly) -> Option<String> {
    let allowed = |x: &Poly, y: &Poly| {
        let d = digits(x, &int(1)).max(digits(y, &int(1)));
        x.is_empty() || y.is_empty() || deg(x) + deg(y) <= mul_cap(d, false)
    };
    let mut text = match k.decimal().as_str() {
        "1" => String::new(),
        "-1" => String::from("-"),
        k => String::from(k),
    };
    let mut so_far: Poly = vec![if k.sign() < 0 { k.clone().neg() } else { k.clone() }];
    for (f, m) in factors {
        // the power's own squarings have smaller operands than the last step, whose operands are f^⌊m/2⌋ or f^(m − 1)
        let mut p = f.clone();
        for bit in (0..m.ilog2()).rev() {
            if !allowed(&p, &p) {
                return None;
            }
            p = mul(&p, &p);
            if m >> bit & 1 == 1 {
                if !allowed(&p, f) {
                    return None;
                }
                p = mul(&p, f);
            }
        }
        if !allowed(&so_far, &p) {
            return None;
        }
        so_far = mul(&so_far, &p);
        text.push_str(&format!("({})", whole_text(f)));
        if *m > 1 {
            text.push_str(&format!("^{m}"));
        }
    }
    if !rest.is_empty() {
        let r = whole_text(rest);
        text.push_str(&r.strip_prefix('-').map_or(format!(" + ({r})"), |_| format!(" - ({})", whole_text(&scaled(rest, &int(-1))))));
    }
    (!factors.is_empty()).then_some(text)
}

/// The random stream of one group, and how many draws each kind has had.
pub struct Stream {
    s: u64,
    op: u16,
    tier: u32,
    drawn: [u32; 4],
    /// Whether this problem's arguments are written as products.
    products: bool,
    rare: bool,
}

fn first(x: u64) -> u64 {
    splitmix64(&mut { x })
}

/// One kind of problem: its highest degree, whether it has fractions, and which of two recipes it follows.
struct Kind {
    cap: u32,
    fraction: bool,
    second: bool,
}

fn kinds(op: u16, tier: u32) -> Vec<Kind> {
    let k = |cap, fraction, second| Kind { cap, fraction, second };
    let both = |cap: &dyn Fn(u32, bool) -> u32| vec![k(cap(tier, false), false, false), k(cap(tier, true), true, false)];
    match op {
        OP_NONE | OP_POLY_MUL => both(&mul_cap),
        OP_POLY_DIVMOD => vec![k(div_cap(tier, false, true), false, false), k(div_cap(tier, false, false), false, true), k(div_cap(tier, true, false), true, true)],
        OP_POLY_PREM => vec![k(prem_cap(tier), false, true)],
        OP_POLY_EXQUO => vec![k(exquo_cap(tier), false, true)],
        OP_POLY_CONTENT => both(&content_cap),
        OP_POLY_GCD => both(&gcd_cap),
        OP_POLY_SQFREE => both(&sqfree_cap),
        OP_POLY_RATROOTS => both(&ratroots_cap),
        OP_POLY_REALROOTS => both(&realroots_cap),
        // distinct factors, then a repeated one
        OP_POLY_FACTOR => vec![
            k(factor_cap(tier, false), false, false),
            k(factor_cap(tier, true), true, false),
            k(factor_yun_cap(tier, false), false, true),
            k(factor_yun_cap(tier, true), true, true),
        ],
        _ => both(&|_, _| POLY_MAX_DEGREE),
    }
}

impl Stream {
    /// `m(m(m(seed) ^ opcode) ^ tier)`, with m(x) the first output of `splitmix64` started at x.
    pub fn new(seed: u64, op: u16, tier: u32) -> Stream {
        Stream { s: first(first(first(seed) ^ op as u64) ^ tier as u64), op, tier, drawn: [0; 4], products: false, rare: false }
    }

    fn below(&mut self, n: u32) -> u32 {
        (splitmix64(&mut self.s) % n as u64) as u32
    }

    fn one_in(&mut self, n: u32) -> bool {
        self.below(n) == 0
    }

    /// A whole number of 1 to `d` digits that is not 0.
    fn coefficient(&mut self, d: u32) -> Big {
        let len = 1 + self.below(d);
        let mut ds: Vec<u8> = (0..len).map(|_| self.below(10) as u8).collect();
        ds[len as usize - 1] = 1 + self.below(9) as u8;
        let b = Big::of_digits(&ds);
        if self.one_in(2) {
            b.neg()
        } else {
            b
        }
    }

    fn positive(&mut self, d: u32) -> Big {
        let c = self.coefficient(d);
        if c.sign() < 0 {
            c.neg()
        } else {
            c
        }
    }

    fn poly(&mut self, degree: u32, d: u32) -> Poly {
        (0..=degree).map(|i| if i < degree && self.one_in(8) { Big::zero() } else { self.coefficient(d) }).collect()
    }

    /// An irreducible factor, primitive with a positive leading coefficient.
    fn irreducible(&mut self, degree: u32, d: u32) -> Poly {
        let p = match degree {
            1 => vec![if self.one_in(8) { Big::zero() } else { self.coefficient(d) }, self.positive(d)],
            2 => loop {
                let p = self.poly(2, d);
                if !discriminant(&p).is_square() {
                    break p;
                }
            },
            // irreducible, but harder to prove so
            4 | 6 if self.one_in(8) => {
                let hard: &[&[i64]] = if degree == 4 { &[&[1, 0, 0, 0, 1], &[1, 0, -10, 0, 1], &[1, 1, 1, 1, 1]] } else { &[&[1, 0, 0, 1, 0, 0, 1], &[1, 1, 1, 1, 1, 1, 1]] };
                let i = self.below(hard.len() as u32) as usize;
                hard[i].iter().map(|&c| int(c)).collect()
            }
            _ => {
                let top = self.positive(d);
                let p = self.eisenstein(degree, d, top);
                // a quarter are moved, f(x + a): still irreducible, but the rule no longer shows it
                if degree <= 6 && self.one_in(4) {
                    let a = vec![int([-2, -1, 1, 2][self.below(4) as usize]), int(1)];
                    p.iter().rev().fold(Vec::new(), |r, c| add(&mul(&r, &a), &vec![c.clone()]))
                } else {
                    p
                }
            }
        };
        primitive(&p)
    }

    /// Every coefficient but the leading one is a multiple of a prime, and the last is not a multiple of its square.
    fn eisenstein(&mut self, degree: u32, d: u32, top: Big) -> Poly {
        let q = [2, 3, 5, 7][self.below(4) as usize];
        let mut p: Poly = self.poly(degree, d).iter().map(|c| c.mul(&int(q))).collect();
        p[0] = int(q * [1, -1][self.below(2) as usize]);
        p[degree as usize] = if top.modulo(q as u64) == 0 { top.add(&int(1)) } else { top };
        p
    }

    /// Distinct irreducible factors of degree at most `largest` with their powers (at most `most`): Σ degree·power = `degree`.
    fn factors(&mut self, degree: u32, largest: u32, most: u32, d: u32) -> Vec<(Poly, u32)> {
        let mut out: Vec<(Poly, u32)> = Vec::new();
        let mut left = degree;
        while left > 0 {
            let m = 1 + self.below(most.min(left));
            let k = 1 + self.below((left / m).min(largest));
            // the few large factors of a high degree keep its coefficients in the tier
            let k = if left > 12 { k.max((left / 3).min(largest)) } else { k };
            let f = self.irreducible(k, d);
            if out.iter().all(|(g, _)| *g != f) {
                out.push((f, m));
                left -= k * m;
            }
        }
        out
    }

    /// The next problem. `error` asks for one whose right answer is an error, where this opcode has any.
    pub fn next(&mut self, error: Option<u32>) -> PolyProblem {
        if let Some(p) = error.and_then(|k| self.error(k)) {
            return p;
        }
        let kinds = kinds(self.op, self.tier);
        let fraction = kinds.iter().any(|k| k.fraction) && self.one_in(8);
        let fit: Vec<usize> = (0..kinds.len()).filter(|&i| kinds[i].fraction == fraction).collect();
        let kind = fit[self.below(fit.len() as u32) as usize];
        let k = &kinds[kind];
        let top = self.drawn[kind] % 4 == 0;
        self.drawn[kind] += 1;
        let degree = if top { k.cap } else { self.below(k.cap + 1) };
        self.products = self.one_in(2);
        self.rare = !top && self.one_in(8);
        // parts of other sizes are tried until the arguments are in the tier; a lower degree that cannot be gives way to another
        for attempt in 0.. {
            assert!(attempt < 1_000_000, "no {} problem of kind {kind} and degree {degree} in the {}-digit tier", tool_name(self.op), self.tier);
            let degree = if top || attempt < 1_000 { degree } else { self.below(k.cap + 1) };
            let d = 1 + self.below(self.tier);
            if let Some((args, expected)) = self.build(degree, d, k) {
                if !in_tier(args.iter().map(|a| digits(&a.num, &a.den)).max().unwrap(), self.tier) {
                    continue;
                }
                if fraction && args.iter().all(|a| a.num.iter().all(|c| reduced(c, &a.den).1 == int(1))) {
                    continue;
                }
                let products = self.products || self.op == OP_NONE;
                let texts: Vec<String> =
                    args.into_iter().map(|a| a.product.filter(|_| products).unwrap_or_else(|| poly_text(&a.num, &a.den))).collect();
                let text = if self.op == OP_NONE { texts[0].clone() } else { format!("{}({})", tool_name(self.op), texts.join("; ")) };
                return PolyProblem { text, expected, fraction, kind, top };
            }
        }
        unreachable!()
    }

    fn error(&mut self, k: u32) -> Option<PolyProblem> {
        let d = self.tier;
        let f = whole_text(&self.poly(1 + k % 4, d));
        let (text, status) = match self.op {
            OP_POLY_EXQUO if k % 2 == 1 => {
                // (x·q + 1) / x
                let mut f = self.poly(2, d);
                f[0] = int(1);
                (format!("{}; x", whole_text(&f)), ERR_BAD_ARG)
            }
            OP_POLY_DIVMOD | OP_POLY_PREM | OP_POLY_EXQUO => (format!("{f}; 0"), ERR_DIV_BY_ZERO),
            OP_POLY_SQFREE | OP_POLY_RATROOTS | OP_POLY_FACTOR | OP_POLY_REALROOTS => (String::from("0"), ERR_BAD_ARG),
            _ => return None,
        };
        Some(PolyProblem { text: format!("{}({text})", tool_name(self.op)), expected: Expected::Error(status), fraction: false, kind: 0, top: false })
    }

    /// A polynomial over a small denominator when the kind has fractions (the fraction must not cancel).
    fn denominator(&mut self, fraction: bool) -> Big {
        if fraction {
            int(2 + self.below(8) as i64)
        } else {
            int(1)
        }
    }

    /// A free choice: random, or a product of two random parts.
    fn free(&mut self, degree: u32, d: u32, fraction: bool) -> Arg {
        let den = self.denominator(fraction);
        if fraction || !self.products {
            return Arg { num: self.poly(degree, d), den, product: None };
        }
        let k = self.below(degree + 1);
        let fs = [(self.poly(k, d.div_ceil(2)), 1), (self.poly(degree - k, d.div_ceil(2)), 1)];
        Arg { num: mul(&fs[0].0, &fs[1].0), den, product: product_text(&int(1), &fs, &Vec::new()) }
    }

    /// The arguments and the answer for one try; `None` when this choice does not do.
    fn build(&mut self, degree: u32, d: u32, k: &Kind) -> Option<(Vec<Arg>, Expected)> {
        let one = int(1);
        let zero: Poly = Vec::new();
        let values = |v: Vec<String>| Expected::Values(v);
        match self.op {
            OP_NONE => self.expansion(degree, d, k),
            OP_POLY_ADD | OP_POLY_SUB => {
                let mut f = self.free(degree, d, k.fraction);
                let other = if self.one_in(4) { degree } else { self.below(degree + 1) };
                let mut g = self.free(other, d, k.fraction);
                // in 1 of 4 the leading terms cancel
                if other == degree && self.one_in(2) {
                    (g.den, g.product) = (f.den.clone(), None);
                    g.num[degree as usize] = lead(&f.num).mul(&int(if self.op == OP_POLY_ADD { -1 } else { 1 }));
                }
                if self.one_in(2) {
                    std::mem::swap(&mut f, &mut g);
                }
                let sign = int(if self.op == OP_POLY_ADD { 1 } else { -1 });
                let sum = add(&scaled(&f.num, &g.den), &scaled(&g.num, &f.den.mul(&sign)));
                let t = poly_text(&sum, &f.den.mul(&g.den));
                Some((vec![f, g], values(vec![t])))
            }
            OP_POLY_MUL => {
                let a = self.below(degree + 1);
                let (f, g) = (self.free(a, d, k.fraction), self.free(degree - a, d, k.fraction));
                let t = poly_text(&mul(&f.num, &g.num), &f.den.mul(&g.den));
                Some((vec![f, g], values(vec![t])))
            }
            OP_POLY_DERIV => {
                let f = self.free(degree, d, k.fraction);
                let t = poly_text(&derivative(&f.num), &f.den);
                Some((vec![f], values(vec![t])))
            }
            OP_POLY_CONTENT => {
                let p = primitive(&self.poly(degree, d));
                let (c, den) = (self.coefficient(d), self.denominator(k.fraction));
                let f = Arg { num: scaled(&p, &c), product: product_text(&c, &[(p.clone(), 1)], &zero).filter(|_| !k.fraction), den };
                let c = number(&c, &f.den);
                Some((vec![f], values(vec![whole_text(&p), c])))
            }
            OP_POLY_EXQUO | OP_POLY_PREM | OP_POLY_DIVMOD => {
                let below = self.below(degree + 1);
                let exact = self.op == OP_POLY_EXQUO;
                let mut g = self.poly(below, d);
                if !k.second {
                    g[below as usize] = int([1, -1][self.below(2) as usize]);
                }
                let mut q = self.poly(degree - below, d);
                let r = if exact || below == 0 { zero.clone() } else { trimmed(self.poly(below - 1, d)) };
                let f = add(&mul(&q, &g), &r);
                let product = product_text(&one, &[(q.clone(), 1), (g.clone(), 1)], &r);
                // in 1 of 4 the divisor is a multiple, so that the quotient has fractions
                let mut c = one.clone();
                if k.second && !exact && self.one_in(4) {
                    c = int(2 + self.below(8) as i64);
                    g = scaled(&g, &c);
                }
                let (mut f, mut r) = (Arg { num: f, den: one.clone(), product }, r);
                // and in 1 of 8 the smaller degree is on top
                if !exact && below > 0 && !r.is_empty() && self.one_in(8) {
                    (q, f) = (zero.clone(), Arg { num: r.clone(), den: one.clone(), product: None });
                }
                let (df, dg) = (self.denominator(k.fraction), self.denominator(k.fraction));
                let mut out = vec![];
                if self.op == OP_POLY_PREM {
                    let s = if f.num.len() >= g.len() { big_power(lead(&g), (f.num.len() - g.len()) as u32 + 1) } else { one.clone() };
                    r = scaled(&r, &s);
                    out.push(whole_text(&r));
                    out.push(poly_text(&scaled(&q, &s), &c));
                } else {
                    // f/df = (q·dg / (c·df))·(g/dg) + r/df
                    out.push(poly_text(&scaled(&q, &dg), &c.mul(&df)));
                    if !exact {
                        out.push(poly_text(&r, &df));
                    }
                }
                if k.fraction {
                    f.product = None;
                }
                f.den = df;
                Some((vec![f, Arg { num: g, den: dg, product: None }], values(out)))
            }
            OP_POLY_GCD => {
                let common = if self.one_in(4) { 0 } else { self.below(degree + 1) };
                let other = self.below(degree - common + 1);
                let h = if common == 0 { vec![one.clone()] } else { self.poly(common, d) };
                let (u, v) = (self.poly(degree - common, d), self.poly(other, d));
                if !coprime(&u, &v) {
                    return None;
                }
                let mut sides = vec![u, v];
                if self.one_in(2) {
                    sides.reverse();
                }
                let mut out = vec![poly_text(&h, lead(&h))];
                let args = sides
                    .iter()
                    .map(|u| {
                        let den = self.denominator(k.fraction);
                        out.push(poly_text(&scaled(u, lead(&h)), &den));
                        let product = if common == 0 || k.fraction { None } else { product_text(&one, &[(h.clone(), 1), (u.clone(), 1)], &zero) };
                        Arg { num: mul(&h, u), den, product }
                    })
                    .collect();
                Some((args, values(out)))
            }
            _ => self.factored(degree, d, k),
        }
    }

    /// `SQFREE`, `FACTOR`, `RATROOTS` and `REALROOTS`: c·∏ fᵢ^mᵢ from distinct irreducible factors.
    fn factored(&mut self, degree: u32, d: u32, k: &Kind) -> Option<(Vec<Arg>, Expected)> {
        let rare: Vec<_> = RARE.iter().filter(|r| r.0 == self.op).collect();
        let use_rare = !rare.is_empty() && self.rare && !k.fraction && !k.second;
        let mut fs = match self.op {
            _ if use_rare => {
                let r = rare[self.below(rare.len() as u32) as usize].1;
                r.iter().map(|f| (f.iter().map(|&c| int(c)).collect(), 1)).collect()
            }
            OP_POLY_SQFREE => self.factors(degree, 4, 3, d),
            OP_POLY_REALROOTS => self.factors(degree, 2, 3, d),
            OP_POLY_FACTOR if !k.second => self.factors(degree, 64, 1, d),
            OP_POLY_FACTOR => {
                let fs = self.factors(degree, 4, 4, d);
                // a repeated factor x alone is not the hard kind
                if !fs.iter().any(|(f, m)| *m > 1 && !f[0].is_zero()) {
                    return None;
                }
                fs
            }
            _ => self.with_rational_roots(degree, d)?,
        };
        // the order the engine answers in: by degree, then by the coefficients from the leading one down
        let less = |x: &Big, y: &Big| x.add(&y.clone().neg()).sign();
        fs.sort_by(|(f, _), (g, _)| {
            f.len().cmp(&g.len()).then_with(|| f.iter().rev().zip(g.iter().rev()).map(|(x, y)| less(x, y).cmp(&0)).find(|o| o.is_ne()).unwrap_or(std::cmp::Ordering::Equal))
        });
        let (c, den) = (if use_rare { self.coefficient(d) } else if self.one_in(2) { int(1) } else { self.coefficient(d.div_ceil(3)) }, self.denominator(k.fraction));
        let product = |fs: &mut dyn Iterator<Item = (Poly, u32)>| fs.fold(vec![int(1)], |p, (f, m)| mul(&p, &power(&f, m)));
        let num = scaled(&product(&mut fs.iter().cloned()), &c);
        let text = product_text(&c, &fs, &Vec::new()).filter(|_| !k.fraction);
        let content = number(&c, &den);
        let list = |v: Vec<String>| format!("[{}]", v.join(", "));
        let expected = match self.op {
            OP_POLY_SQFREE => {
                let most = fs.iter().map(|f| f.1).max().unwrap_or(0);
                let parts = (1..=most).map(|m| whole_text(&product(&mut fs.iter().filter(|f| f.1 == m).map(|f| (f.0.clone(), 1))))).collect();
                Expected::Values(vec![list(parts), content])
            }
            OP_POLY_FACTOR => {
                let (f, m) = fs.iter().map(|(f, m)| (whole_text(f), m.to_string())).unzip();
                Expected::Values(vec![list(f), list(m), content])
            }
            OP_POLY_REALROOTS => {
                let p = whole_text(&product(&mut fs.iter().map(|f| (f.0.clone(), 1))));
                Expected::Roots(fs.into_iter().map(|f| f.0).collect(), p)
            }
            _ => {
                let (mut roots, others): (Vec<_>, Vec<_>) = fs.into_iter().partition(|(f, _)| deg(f) == 1);
                // −b/a in increasing order
                roots.sort_by(|(f, _), (g, _)| less(&g[0].mul(&f[1]), &f[0].mul(&g[1])).cmp(&0));
                let (r, m) = roots.iter().map(|(f, m)| (number(&f[0].clone().neg(), &f[1]), m.to_string())).unzip();
                Expected::Values(vec![list(r), list(m), whole_text(&product(&mut others.into_iter())), content])
            }
        };
        Some((vec![Arg { num, den, product: text }], expected))
    }

    /// Up to three small linear factors and one with no rational root, whose first and last coefficients stay small: the engine refuses
    /// ends of more than 6 digits and more than 256 candidates.
    fn with_rational_roots(&mut self, degree: u32, d: u32) -> Option<Vec<(Poly, u32)>> {
        let mut left = degree;
        let mut fs: Vec<(Poly, u32)> = Vec::new();
        for _ in 0..self.below(4).min(degree) {
            let m = if left > 1 && self.one_in(4) { 2 } else { 1 };
            let f = primitive(&vec![int(self.below(13) as i64 - 6), int(1 + self.below(3) as i64)]);
            if left >= m && fs.iter().all(|(g, _)| *g != f) {
                fs.push((f, m));
                left -= m;
            }
        }
        match left {
            0 => {}
            1 => return None,
            _ => fs.push((self.eisenstein(left, d, int(1)), 1)),
        }
        Some(fs)
    }

    /// A bare expression, with the tier measured on its result: (a)^m(b), then often another such term.
    fn expansion(&mut self, degree: u32, d: u32, k: &Kind) -> Option<(Vec<Arg>, Expected)> {
        if degree < 2 {
            return None;
        }
        let term = |s: &mut Stream| {
            let a = 1 + s.below((degree / 2).min(8));
            let m = 1 + s.below((degree / a).min(4));
            let fs = [(s.poly(a, d), m), (s.poly(degree - a * m, d), 1)];
            let k = if s.one_in(8) { int(-1) } else { int(1) };
            let value = scaled(&mul(&power(&fs[0].0, m), &fs[1].0), &k);
            product_text(&k, &fs, &Vec::new()).map(|t| (value, t))
        };
        let (mut num, mut text) = term(self)?;
        let den = self.denominator(k.fraction);
        if k.fraction {
            if degree > mul_cap(digits(&num, &int(1)), true) {
                return None;
            }
            text.push_str(&format!("/{}", den.decimal()));
        } else if self.one_in(2) {
            let (v, t) = term(self)?;
            if t.starts_with('-') {
                return None;
            }
            num = add(&num, &scaled(&v, &int(-1)));
            text.push_str(&format!(" - {t}"));
        }
        let t = poly_text(&num, &den);
        Some((vec![Arg { num, den, product: Some(text) }], Expected::Values(vec![t])))
    }
}
