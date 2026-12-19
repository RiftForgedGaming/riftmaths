//! Fractions of polynomials in the letters and the functions. Each function is an unknown of its own, and sin and
//! cos of the same thing are two. With s² + c² = 1 and r² = u, two things that come out alike are equal.

use std::collections::btree_map::Entry;
use std::collections::BTreeMap;

use super::super::{spend, Big};
use super::{SIN, SQRT};

/// For 16 letters, and 16 arguments with sin and cos.
const UNKNOWNS: usize = 48;
const MAX_PRODUCTS: usize = 4_000_000;
const MAX_TERMS: usize = 100_000;
/// 2,000 digits
const MAX_BITS: u64 = 6_644;

type Powers = [u16; UNKNOWNS];
type Poly = BTreeMap<Powers, Big>;

pub enum Stop {
    TooLarge,
    /// A division by something that is 0.
    Zero,
}
pub type Got<T> = Result<T, Stop>;

/// top / (whole·∏ factor^power), with whole a number above 0 and the factors in `Ring::factors`.
#[derive(Clone)]
pub struct Fraction {
    top: Poly,
    whole: Big,
    under: BTreeMap<usize, u16>,
}

impl Fraction {
    fn of(top: Poly) -> Fraction {
        Fraction { top, whole: Big::of_u64(1), under: BTreeMap::new() }
    }
    pub fn number(n: &Big, d: &Big) -> Fraction {
        let g = n.gcd(d);
        Fraction { whole: d.over(&g), ..Fraction::of(number(n.over(&g))) }
    }
    pub fn is_zero(&self) -> bool {
        self.top.is_empty()
    }
}

pub fn int(n: i64) -> Fraction {
    Fraction::of(number(Big::of_i64(n)))
}

fn number(n: Big) -> Poly {
    if n.is_zero() { Poly::new() } else { Poly::from([([0; UNKNOWNS], n)]) }
}

fn unknown(i: usize, n: u16) -> Powers {
    let mut p = [0; UNKNOWNS];
    p[i] = n;
    p
}

fn the(i: usize) -> Fraction {
    Fraction::of(Poly::from([(unknown(i, 1), Big::of_u64(1))]))
}

fn is_one(x: &Big) -> bool {
    *x == Big::of_u64(1)
}

fn add_term(p: &mut Poly, at: Powers, c: Big) {
    match p.entry(at) {
        Entry::Vacant(e) => {
            e.insert(c);
        }
        Entry::Occupied(mut e) => {
            let sum = e.get().add(&c);
            if sum.is_zero() {
                e.remove();
            } else {
                e.insert(sum);
            }
        }
    }
}

fn fits(n: Big) -> Got<Big> {
    if n.bits() > MAX_BITS { Err(Stop::TooLarge) } else { Ok(n) }
}

/// The factors of both. A power that doesn't fit must never come out smaller: a false formula would be proved.
fn raise(under: &mut BTreeMap<usize, u16>, more: &BTreeMap<usize, u16>) -> Got<()> {
    for (&f, &n) in more {
        let m = under.entry(f).or_insert(0);
        *m = m.checked_add(n).ok_or(Stop::TooLarge)?;
    }
    Ok(())
}

#[derive(Default)]
pub struct Ring {
    letters: BTreeMap<u32, usize>,
    /// Each function (sin stands for sin and cos), its argument, and its first unknown.
    functions: Vec<(usize, Fraction, usize)>,
    /// What has been divided by: single unknowns, and polynomials with no common factor in their coefficients.
    factors: Vec<Poly>,
    used: usize,
    products: usize,
}

impl Ring {
    fn new_unknowns(&mut self, n: usize) -> Got<usize> {
        self.used += n;
        if self.used > UNKNOWNS { Err(Stop::TooLarge) } else { Ok(self.used - n) }
    }

    pub fn letter(&mut self, l: u32) -> Got<Fraction> {
        if !self.letters.contains_key(&l) {
            let i = self.new_unknowns(1)?;
            self.letters.insert(l, i);
        }
        Ok(the(self.letters[&l]))
    }

    /// The function of u, and for sin also cos.
    pub fn function(&mut self, f: usize, u: &Fraction) -> Got<(Fraction, Fraction)> {
        let minus = self.times(u, &int(-1))?;
        let mut found = None;
        for k in 0..self.functions.len() {
            let (g, v, i) = self.functions[k].clone();
            // the same function of something equal
            if g == f && self.plus(&v, &minus)?.is_zero() {
                found = Some(i);
                break;
            }
        }
        let i = match found {
            Some(i) => i,
            None => {
                let i = self.new_unknowns(if f == SIN { 2 } else { 1 })?;
                self.functions.push((f, u.clone(), i));
                i
            }
        };
        Ok((the(i), if f == SIN { the(i + 1) } else { int(0) }))
    }

    fn mul(&mut self, x: &Poly, y: &Poly) -> Got<Poly> {
        for (one, other) in [(x, y), (y, x)] {
            if one.len() == 1 && one.get(&[0; UNKNOWNS]).is_some_and(is_one) {
                return Ok(other.clone());
            }
        }
        self.products += x.len() * y.len();
        if self.products > MAX_PRODUCTS {
            return Err(Stop::TooLarge);
        }
        spend(x.len() * y.len());
        let mut out = Poly::new();
        for (p, c) in x {
            for (q, d) in y {
                let mut r = *p;
                for (r, q) in r.iter_mut().zip(q) {
                    *r = r.checked_add(*q).ok_or(Stop::TooLarge)?;
                }
                add_term(&mut out, r, c.mul(d));
            }
            if out.len() > MAX_TERMS {
                return Err(Stop::TooLarge);
            }
        }
        if out.values().any(|c| c.bits() > MAX_BITS) { Err(Stop::TooLarge) } else { Ok(out) }
    }

    fn times_factors(&mut self, mut top: Poly, factors: impl Iterator<Item = (usize, u16)>) -> Got<Poly> {
        for (f, n) in factors {
            for _ in 0..n {
                let factor = self.factors[f].clone();
                top = self.mul(&top, &factor)?;
            }
        }
        Ok(top)
    }

    fn times_as_is(&mut self, x: &Fraction, y: &Fraction) -> Got<Fraction> {
        let mut under = x.under.clone();
        raise(&mut under, &y.under)?;
        Ok(Fraction { top: self.mul(&x.top, &y.top)?, whole: fits(x.whole.mul(&y.whole))?, under })
    }

    fn plus_as_is(&mut self, x: &Fraction, y: &Fraction) -> Got<Fraction> {
        if x.is_zero() || y.is_zero() {
            return Ok(if x.is_zero() { y.clone() } else { x.clone() });
        }
        let mut under = x.under.clone();
        for (&f, &n) in &y.under {
            let m = under.entry(f).or_insert(0);
            *m = n.max(*m);
        }
        let g = x.whole.gcd(&y.whole);
        let mut up = |x: &Fraction, y: &Fraction| {
            let top = self.mul(&x.top, &number(y.whole.over(&g)))?;
            self.times_factors(top, under.iter().map(|(f, n)| (*f, n - x.under.get(f).unwrap_or(&0))))
        };
        let (mut top, more) = (up(x, y)?, up(y, x)?);
        for (p, c) in more {
            add_term(&mut top, p, c);
        }
        Ok(Fraction { top, whole: fits(x.whole.over(&g).mul(&y.whole))?, under })
    }

    pub fn times(&mut self, x: &Fraction, y: &Fraction) -> Got<Fraction> {
        let r = self.times_as_is(x, y)?;
        self.tidy(r)
    }

    pub fn plus(&mut self, x: &Fraction, y: &Fraction) -> Got<Fraction> {
        let r = self.plus_as_is(x, y)?;
        self.tidy(r)
    }

    /// c² becomes 1 − s², and r² becomes u: the last function first, as its argument may hold those before it. After that, a fraction is 0
    /// only if its top has no terms.
    fn tidy(&mut self, mut x: Fraction) -> Got<Fraction> {
        for k in (0..self.functions.len()).rev() {
            let (f, _, first) = self.functions[k];
            let at = match f {
                SIN => first + 1,
                SQRT => first,
                _ => continue,
            };
            while x.top.keys().any(|p| p[at] > 1) {
                let (mut high, mut rest) = (Poly::new(), Poly::new());
                for (mut p, c) in std::mem::take(&mut x.top) {
                    if p[at] > 1 {
                        p[at] -= 2;
                        high.insert(p, c);
                    } else {
                        rest.insert(p, c);
                    }
                }
                let square = if f == SQRT {
                    self.functions[k].1.clone()
                } else {
                    Fraction::of(Poly::from([(unknown(first, 2), Big::of_i64(-1)), ([0; UNKNOWNS], Big::of_u64(1))]))
                };
                let high = self.times_as_is(&Fraction::of(high), &square)?;
                let sum = self.plus_as_is(&Fraction::of(rest), &high)?;
                x.top = sum.top;
                x.whole = fits(x.whole.mul(&sum.whole))?;
                raise(&mut x.under, &sum.under)?;
            }
        }
        if x.is_zero() {
            return Ok(int(0));
        }
        let mut g = x.whole.clone();
        for c in x.top.values() {
            if is_one(&g) {
                return Ok(x);
            }
            g = g.gcd(c);
        }
        x.whole = x.whole.over(&g);
        x.top.values_mut().for_each(|c| *c = c.over(&g));
        Ok(x)
    }

    fn factor(&mut self, p: Poly) -> usize {
        self.factors.iter().position(|f| *f == p).unwrap_or_else(|| {
            self.factors.push(p);
            self.factors.len() - 1
        })
    }

    pub fn under_one(&mut self, x: &Fraction) -> Got<Fraction> {
        let Some((_, last)) = x.top.last_key_value() else { return Err(Stop::Zero) };
        let sign = Big::of_i64(last.sign() as i64);
        let whole = x.top.values().fold(Big::zero(), |g, c| g.gcd(c));
        let mut common = [u16::MAX; UNKNOWNS];
        x.top.keys().for_each(|p| common.iter_mut().zip(p).for_each(|(l, p)| *l = (*l).min(*p)));
        let over = whole.mul(&sign);
        let rest: Poly = x.top.iter().map(|(p, c)| (std::array::from_fn(|i| p[i] - common[i]), c.over(&over))).collect();
        let mut under: BTreeMap<usize, u16> = BTreeMap::new();
        for i in (0..UNKNOWNS).filter(|&i| common[i] > 0) {
            under.insert(self.factor(the(i).top), common[i]);
        }
        if rest != number(Big::of_u64(1)) {
            under.insert(self.factor(rest), 1);
        }
        let top = self.times_factors(number(x.whole.mul(&sign)), x.under.clone().into_iter())?;
        self.tidy(Fraction { top, whole, under })
    }

    /// With roots, two things that are not 0 can multiply to 0. This is whether no denominator is such a thing: each is multiplied by
    /// itself with a root's sign changed, for each root in turn, and that must not give 0.
    pub fn denominators_hold(&mut self) -> Got<bool> {
        for f in 0..self.factors.len() {
            let mut p = self.factors[f].clone();
            for k in (0..self.functions.len()).rev() {
                let (f, _, r) = self.functions[k];
                if f != SQRT || p.keys().all(|p| p[r] == 0) {
                    continue;
                }
                let other: Poly = p.iter().map(|(p, c)| (*p, if p[r] % 2 == 1 { c.clone().neg() } else { c.clone() })).collect();
                let both = self.mul(&p, &other)?;
                p = self.tidy(Fraction::of(both))?.top;
            }
            if p.is_empty() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
