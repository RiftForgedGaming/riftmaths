//! Ranges of real numbers, rounded outwards. A range is sure to hold the number it stands for; `None` means that there
//! may be no such number, or that it can't be worked out.

use super::{add as add_sizes, div as div_sizes, exp as exp_size, log_2, log_of, mul as mul_sizes, nat_trim, publish, round, sqrt as sqrt_size, sub as sub_sizes, End as Published, Exact, I, W, ZERO};
use std::cmp::Ordering;

/// ±size
#[derive(Clone, Copy, Debug)]
struct End {
    neg: bool,
    size: W,
}

fn order(a: W, b: W) -> Ordering {
    let key = |x: W| (!x.is_zero(), if x.is_zero() { 0 } else { x.e }, x.m[2], x.m[1], x.m[0]);
    key(a).cmp(&key(b))
}

impl End {
    fn flip(self) -> End {
        End { neg: !self.neg, ..self }
    }
    fn below(self, b: End) -> bool {
        match (self.neg && !self.size.is_zero(), b.neg && !b.size.is_zero()) {
            (true, true) => order(self.size, b.size).is_gt(),
            (false, false) => order(self.size, b.size).is_lt(),
            (neg, _) => neg,
        }
    }
    fn positive(self) -> bool {
        !self.neg && !self.size.is_zero()
    }
    fn plus(self, b: End, up: bool) -> End {
        if self.neg == b.neg {
            return End { neg: self.neg, size: add_sizes(self.size, b.size, up != self.neg) };
        }
        let (x, y) = if order(self.size, b.size).is_lt() { (b, self) } else { (self, b) };
        End { neg: x.neg, size: sub_sizes(x.size, y.size, up != x.neg).unwrap() }
    }
    fn times(self, b: End, up: bool) -> End {
        let neg = self.neg != b.neg;
        End { neg, size: mul_sizes(self.size, b.size, up != neg) }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Range {
    lo: End,
    hi: End,
}

/// exp of more than this is not worked out; nor are sin and cos of more than 64.
const MAX_EXP: u64 = 1 << 20;
const MAX_ANGLE: u64 = 64;
/// A number above 2^MAX_POWER or below 2^-MAX_POWER is not worked with: the power of two would overflow in the end.
const MAX_POWER: u64 = 1 << 40;

impl Range {
    /// n/2^k
    pub fn of(n: i64, k: i64) -> Range {
        let end = End { neg: n < 0, size: W::of(n.unsigned_abs()).shifted(-k) };
        Range { lo: end, hi: end }
    }
    /// ±n/d, with base 2^32 digits.
    pub fn ratio(neg: bool, n: &[u32], d: &[u32]) -> Range {
        let size = Exact { neg: false, n: n.to_vec(), d: d.to_vec() }.size();
        Range::signed(neg, size)
    }
    fn signed(neg: bool, size: I) -> Range {
        let (a, b) = (End { neg, size: size.lo }, End { neg, size: size.hi });
        if neg { Range { lo: b, hi: a } } else { Range { lo: a, hi: b } }
    }
    pub fn neg(self) -> Range {
        Range { lo: self.hi.flip(), hi: self.lo.flip() }
    }
    pub fn plus(self, b: Range) -> Range {
        Range { lo: self.lo.plus(b.lo, false), hi: self.hi.plus(b.hi, true) }
    }
    pub fn times(self, b: Range) -> Range {
        let pairs = [(self.lo, b.lo), (self.lo, b.hi), (self.hi, b.lo), (self.hi, b.hi)];
        let least = pairs.map(|(x, y)| x.times(y, false)).into_iter().reduce(|x, y| if y.below(x) { y } else { x });
        let most = pairs.map(|(x, y)| x.times(y, true)).into_iter().reduce(|x, y| if x.below(y) { y } else { x });
        Range { lo: least.unwrap(), hi: most.unwrap() }
    }
    /// 1 over it.
    pub fn under_one(self) -> Option<Range> {
        let one = W::of(1);
        let at = |x: End, up: bool| End { neg: x.neg, size: div_sizes(one, x.size, up != x.neg) };
        (self.lo.positive() || self.hi.flip().positive()).then(|| Range { lo: at(self.hi, false), hi: at(self.lo, true) })
    }
    pub fn fits(self) -> bool {
        [self.lo, self.hi].iter().all(|x| x.size.is_zero() || x.size.e.unsigned_abs() <= MAX_POWER)
    }
    /// Whether the two have a number in common.
    pub fn meets(self, b: Range) -> bool {
        !self.hi.below(b.lo) && !b.hi.below(self.lo)
    }
    pub fn exp(self) -> Option<Range> {
        let at = |x: End| {
            let fits = order(x.size, W::of(MAX_EXP)).is_le();
            fits.then(|| Range::signed(false, exp_size(x.neg, I { lo: x.size, hi: x.size })))
        };
        Some(Range { lo: at(self.lo)?.lo, hi: at(self.hi)?.hi })
    }
    pub fn log(self) -> Option<Range> {
        let at = |x: End| {
            let (neg, size) = log_of(I { lo: x.size, hi: x.size });
            Range::signed(neg, size)
        };
        self.lo.positive().then(|| Range { lo: at(self.lo).lo, hi: at(self.hi).hi })
    }
    pub fn sqrt(self) -> Option<Range> {
        let at = |x: End| {
            // m·2^e, with e made even
            let W { m, e } = x.size;
            let odd = e & 1;
            let digits = m.iter().flat_map(|&x| [x as u32, (x >> 32) as u32]).collect();
            let root = sqrt_size(&Exact { neg: false, n: super::shl(&nat_trim(digits), odd), d: vec![1] });
            Range::signed(false, root.shifted((e - odd) / 2))
        };
        self.lo.positive().then(|| Range { lo: at(self.lo).lo, hi: at(self.hi).hi })
    }
    /// sin and cos.
    pub fn sin_cos(self) -> Option<[Range; 2]> {
        let limit = W::of(MAX_ANGLE);
        if order(self.lo.size, limit).is_gt() || order(self.hi.size, limit).is_gt() {
            return None;
        }
        // x = about the middle, as an exact number. Neither function changes by more than its argument does.
        let mut x = self.lo.plus(self.hi, true);
        x.size = x.size.shifted(-1);
        let at = Range { lo: x, hi: x };
        let off = [self.hi.plus(x.flip(), true), x.plus(self.lo.flip(), true)].into_iter().reduce(|a, b| if a.below(b) { b } else { a }).unwrap();
        let off = Range { lo: off.flip(), hi: off };

        let square = at.times(at).neg();
        Some([(at, 1), (Range::of(1, 0), 0)].map(|(first, power)| {
            let (mut term, mut sum, mut n) = (first, first, power);
            loop {
                let parts = (n + 1) * (n + 2);
                term = term.times(square).times(Range::signed(false, I::of(1).over_small(parts)));
                n += 2;
                let size = if term.lo.size.is_zero() || order(term.lo.size, term.hi.size).is_lt() { term.hi.size } else { term.lo.size };
                // what is missing is never more than the next term
                if size.is_zero() || size.e < -420 {
                    let missing = Range { lo: End { neg: true, size }, hi: End { neg: false, size } };
                    return sum.plus(missing).plus(off);
                }
                sum = sum.plus(term);
            }
        }))
    }
    /// From its lower end to b's upper end.
    pub fn up_to(self, b: Range) -> Range {
        Range { hi: b.hi, ..self }
    }

    // ------------------------------------------------------------------ functions inside an expression

    /// Both ends as published numbers of `keep` bits, each rounded outwards and moved one unit further; with `keep` 192 they are the ends as they are.
    pub fn published(self, keep: i64) -> (Published, Published) {
        let end = |x: End, up: bool| publish(x.size, keep, up != x.neg, x.neg);
        (end(self.lo, false), end(self.hi, true))
    }

    /// The range between two published ends (96 or 128 bits, so every one is held as it is).
    pub fn of_published(lo: &Published, hi: &Published) -> Range {
        let end = |x: &Published| {
            let limbs: Vec<u64> = x.m.chunks(2).map(|c| c[0] as u64 | (*c.get(1).unwrap_or(&0) as u64) << 32).collect();
            End { neg: x.neg && !x.m.is_empty(), size: round(&limbs, x.e as i64, false, false) }
        };
        Range { lo: end(lo), hi: end(hi) }
    }

    /// Whether both ends are at most `limit` in size.
    pub fn within(self, limit: u64) -> bool {
        [self.lo, self.hi].iter().all(|x| order(x.size, W::of(limit)).is_le())
    }

    /// Whether every end is small enough, and large enough, for the checker to read it back (its ends are held to |exponent| below 100,000).
    pub fn fits_checker(self) -> bool {
        [self.lo, self.hi].iter().all(|x| x.size.is_zero() || x.size.e.unsigned_abs() <= 99_000)
    }

    /// This divided by b; `None` if b may be 0.
    pub fn over(self, b: Range) -> Option<Range> {
        b.under_one().map(|i| self.times(i))
    }

    /// The whole power k. 0 gives [1, 1]. An odd power is [a^k, b^k]. An even one is [a^k, b^k] for a at least 0, [b^k, a^k] for b at most 0, and
    /// otherwise [0, the larger of the two]. Every end is worked out on its own and rounded outwards.
    pub fn pow(self, k: u32) -> Range {
        if k == 0 {
            return Range::of(1, 0);
        }
        // |x|^k, rounded up or down; all the factors are at least 0, so one direction all the way is outwards
        let size = |x: End, up: bool| {
            let (mut r, mut base, mut n) = (W::of(1), x.size, k);
            while n > 0 {
                if n & 1 == 1 {
                    r = mul_sizes(r, base, up);
                }
                n >>= 1;
                if n > 0 {
                    base = mul_sizes(base, base, up);
                }
            }
            r
        };
        let negative = |x: End| x.neg && !x.size.is_zero();
        if k % 2 == 1 {
            let at = |x: End, up: bool| End { neg: negative(x), size: size(x, up != negative(x)) };
            return Range { lo: at(self.lo, false), hi: at(self.hi, true) };
        }
        let end = |x: End, up: bool| End { neg: false, size: size(x, up) };
        if !negative(self.lo) {
            Range { lo: end(self.lo, false), hi: end(self.hi, true) }
        } else if !self.hi.positive() {
            Range { lo: end(self.hi, false), hi: end(self.lo, true) }
        } else {
            let (a, b) = (size(self.lo, true), size(self.hi, true));
            Range { lo: End { neg: false, size: ZERO }, hi: End { neg: false, size: if order(a, b).is_lt() { b } else { a } } }
        }
    }

    /// log2, and beside it the natural logarithm it comes from. `None` if the range may touch 0 or go below it.
    pub fn log2(self) -> Option<(Range, Range)> {
        let nats = self.log()?;
        let two = log_2();
        // a number of nats over log 2: its size is rounded up where the end moves away from 0, and the divisor is the one that suits
        let over = |x: End, up: bool| {
            let away = up != x.neg;
            End { neg: x.neg, size: div_sizes(x.size, if away { two.lo } else { two.hi }, away) }
        };
        Some((Range { lo: over(nats.lo, false), hi: over(nats.hi, true) }, nats))
    }
}
