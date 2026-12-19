//! The check of a comparison, worked out again with the checker's own arithmetic, float reader and exp.

use super::numeric::*;
use super::*;
use crate::numeric::{Answer, End, Format, Function, Given, Inputs, Match, Part, Question};

/// Significant bits, and the powers of two of the smallest float, the smallest normal one and the first that is too large.
fn shape(f: Format) -> [i64; 4] {
    match f {
        Format::F16 => [11, -24, -14, 16],
        Format::Bf16 => [8, -133, -126, 128],
        Format::F32 => [24, -149, -126, 128],
        Format::F64 => [53, -1074, -1022, 1024],
    }
}

fn int(n: u64) -> Q {
    (Big::of_u64(n), one())
}

fn power(k: i64) -> Q {
    (shl(&one(), k.max(0)), shl(&one(), (-k).max(0)))
}

fn by(x: &Q, y: &Q) -> Q {
    (x.0.mul(&y.0), x.1.mul(&y.1))
}

fn and(x: &Q, y: &Q) -> Q {
    less(x, &(y.0.clone().neg(), y.1.clone()))
}

fn abs(x: &Q) -> Q {
    (size(&x.0), x.1.clone())
}

fn fits(x: &Q, y: &Q) -> bool {
    less(x, y).0.sign() <= 0
}

fn max(x: Q, y: Q) -> Q {
    if fits(&x, &y) { y } else { x }
}

fn whole_up(x: &Q) -> Big {
    let q = if x.1 == one() { x.0.clone() } else { Big { neg: false, mag: div_exact_limbs(&x.0.mag, &x.1.mag) } };
    if q.mul(&x.1) == x.0 { q } else { q.add(&one()) }
}

/// The gap between floats at x.
fn spacing(x: &Q, f: Format) -> Q {
    let [p, least, ..] = shape(f);
    if x.0.is_zero() {
        return power(least);
    }
    // 2^k ≤ |x| < 2^(k+1)
    let k = x.0.bits() as i64 - x.1.bits() as i64;
    let k = if cmp(&size(&x.0), 0, &x.1, k).is_lt() { k - 1 } else { k };
    power((k + 1 - p).max(least))
}

/// [a, b, c]: a distance of a·|v| + b + c·(the gap between floats) is allowed.
type Allowed = Option<[Q; 3]>;

/// A question, with what its lines depend on.
pub struct Judge<'a> {
    q: Question<'a>,
    rounded: bool,
    format: Format,
    ulps: Option<Q>,
    /// The largest logit at its highest, and its largest size; or the losses' total size in bits per word.
    top: Q,
    size: Q,
    /// A printed number is the whole interval it stands for: `Agrees` only if every value in it is within the line.
    every: bool,
}

impl<'a> Judge<'a> {
    pub fn new(q: Question<'a>, inputs: Inputs, format: Format, ulps: Option<&str>) -> Option<Judge<'a>> {
        let rounded = inputs == Inputs::Rounded;
        let sides = if rounded { vec![-1, 1] } else { vec![0] };
        let (mut top, mut size) = (int(0), int(0));
        match q {
            Question::Class(_, z, _) => {
                for &s in &sides {
                    let x = z.iter().filter(|t| !masked(t)).map(|t| number(t, s)).collect::<Option<Vec<Q>>>()?;
                    top = x.into_iter().reduce(max)?;
                    size = max(size, abs(&top));
                }
            }
            // an infinite total has no lines
            Question::BitsPerWord(Given::Losses, list, _) if list.iter().any(|t| plain(t) == Some("inf")) => {}
            Question::BitsPerWord(Given::Losses, list, words) => {
                for &s in &sides {
                    size = max(size, total(list, s, true)?);
                }
                size = (size.0.mul(&Big::of_u64(14_427)), size.1.mul(&Big::of_u64(10_000)).mul(&Big::of_u64(words)));
            }
            _ => {}
        }
        let ulps = match ulps {
            None => None,
            Some(t) => Some(number(t, 0).filter(|x| !x.0.neg)?),
        };
        Some(Judge { q, rounded, format, ulps, top, size, every: false })
    }

    /// Judge a printed `got` as every value it could stand for. The checker's own route to the engine's `Lines::all_of_it`: its own reader, spacing and
    /// sums; a print's half-width is added to the distance to the proved ends, not to the line.
    pub fn all_of_it(mut self) -> Judge<'a> {
        self.every = true;
        self
    }

    /// How far below the largest logit this class can be.
    fn depth(&self, z: &[&str], i: usize) -> Option<Q> {
        if masked(z[i]) { Some(int(0)) } else { Some(less(&self.top, &number(z[i], -(self.rounded as i8))?)) }
    }

    /// The first line, for careful code, or the second, for any usual code; with f's rounding. The inner `None` is no limit.
    fn line(&self, part: Option<Part>, i: usize, f: Format, first: bool) -> Option<Allowed> {
        let u = power(-shape(f)[0]);
        let none = || int(0);
        let n_of = |n: usize| {
            let n = n as u64;
            let (mut log, mut root) = (0, 0);
            while 1 << log < n { log += 1 }
            while root * root < n { root += 1 }
            (n, log, log + root)
        };
        Some(match self.q {
            Question::Of(g, _) => {
                let c = match (g, first) {
                    (Function::Sqrt, _) => int(1),
                    (Function::Exp, true) => int(3),
                    (Function::Exp, false) => int(20),
                    (_, true) => int(4),
                    (_, false) => int(8),
                };
                Some([none(), none(), c])
            }
            Question::BitsPerWord(given, list, _) => {
                let (n, _, few) = n_of(list.len());
                let k = int(8 + if first { few } else { n });
                Some(match given {
                    Given::Losses => [none(), by(&by(&k, &u), &self.size), none()],
                    Given::Probabilities => [by(&and(&k, &int(12)), &u), by(&int(if first { 600 } else { 66_000 }), &u), none()],
                })
            }
            Question::Class(asked, z, _) => {
                let (n, log, few) = n_of(z.len());
                let s = if first { int(few) } else { (Big::of_u64(n - 1).add(&whole_up(&self.size)), one()) };
                let depth = self.depth(z, i)?;
                let d = (whole_up(&depth), one());
                let grown = |k: &Q| {
                    let x = by(&and(k, &s), &u);
                    let left = less(&int(1), &x);
                    (!fits(&(one(), Big::of_u64(2)), &x)).then(|| (x.0.mul(&left.1), x.1.mul(&left.0)))
                };
                let share = || if fits(&depth, &int(1_000)) { grown(&and(&by(&int(2), &d), &int(10 * log + 82))) } else { Some(none()) };
                let part = match part.unwrap_or(asked) {
                    Part::Gradient(t) if t == i => Part::Rest,
                    Part::Gradient(_) => Part::P,
                    p => p,
                };
                match (part, first) {
                    (Part::P, true) => share().map(|a| [a, power(shape(self.format)[1] + (f == self.format) as i64), none()]),
                    (Part::P, false) => share().map(|a| [a, power(shape(f)[2]), none()]),
                    (Part::Rest, true) => share().map(|a| [(a.0.clone().neg(), a.1.clone()), and(&a, &u), none()]),
                    (Part::Rest, false) => grown(&int(10 * log + 82)).map(|a| [none(), and(&a, &u), none()]),
                    (loss, _) => grown(&int(14 * log + 82)).map(|a| {
                        let b = and(&a, &by(&by(&int(12), &d), &u));
                        [none(), if loss == Part::LossBits { by(&b, &(Big::of_u64(3), Big::of_u64(2))) } else { b }, none()]
                    }),
                }
            }
        })
    }

    /// What the comparison must say. `None` if the question, the answer or the number cannot be read.
    pub fn says(&self, i: usize, answer: &Answer, got: &str, got_rounded: bool) -> Option<Match> {
        let part = if let Question::Class(part, ..) = self.q { Some(part) } else { None };
        let text = plain(got)?;
        if text == "nan" {
            return Some(Match::Disagrees);
        }
        let infinite = text.ends_with("inf");
        let ends = match answer {
            Answer::Infinite(_) => return Some(if text == if part == Some(Part::LogP) { "-inf" } else { "inf" } { Match::Agrees } else { Match::Disagrees }),
            Answer::Exact(t) => [number(t, 0)?, number(t, 0)?],
            Answer::Within(b) => [of(&b.lower)?, of(&b.upper)?],
        };
        let mut g = if infinite { power(shape(self.format)[3]) } else { number(got, 0)? };
        if text == "-inf" {
            g.0 = g.0.neg();
        }
        let half = if got_rounded && !infinite { less(&number(got, 1)?, &g) } else { int(0) };
        let sides = [&ends[0], &ends[1]].map(|v| less(v, &g));
        // past infinity is no distance
        let distance = [0, 1].map(|k| if infinite && sides[k].0.neg == g.0.neg && ends[k].0.neg == g.0.neg { int(0) } else { abs(&sides[k]) });
        let crosses = ends[0].0.sign() * ends[1].0.sign() <= 0;
        let sizes = [abs(&ends[0]), abs(&ends[1])];
        let (least, most) = if fits(&sizes[0], &sizes[1]) { (&sizes[0], &sizes[1]) } else { (&sizes[1], &sizes[0]) };
        let least = if crosses { int(0) } else { least.clone() };
        let short = self.format == Format::F16 || self.format == Format::Bf16;
        let line = |first: bool| -> Option<Allowed> {
            if let Some(k) = &self.ulps {
                return Some(Some([int(0), int(0), k.clone()]));
            }
            let l = self.line(None, i, if first && short { Format::F32 } else { self.format }, first)?;
            Some(if first && short { l.map(|[a, b, c]| [and(&a, &power(-shape(self.format)[0])), b, c]) } else { l })
        };
        let (one_line, two) = (line(true)?, line(false)?);
        let base = |l: &[Q; 3], k: usize, f, at: &Q| and(&and(&by(&l[0], &sizes[k]), &l[1]), &by(&l[2], &spacing(at, f)));
        let allowed = |l: &[Q; 3], k: usize, f, at: &Q| and(&base(l, k, f, at), &half);
        let gaps = if short && self.ulps.is_none() { Format::F32 } else { self.format };
        // some value of the print is within the line, or (`every`) all of them are: the distance and the half-width must fit the line
        let near = one_line.is_some_and(|l| {
            (0..2).all(|k| if self.every { fits(&and(&distance[k], &half), &base(&l, k, gaps, &least)) } else { fits(&distance[k], &allowed(&l, k, gaps, &least)) })
        });
        if near && (self.every || fits(&by(&half, &int(10)), &least)) {
            return Some(Match::Agrees);
        }
        if !near && self.ulps.is_none() && self.may_be_lost(part, i, &ends, &g, &half, infinite)? {
            return Some(Match::CannotTell);
        }
        let outside = sides[0].0.sign() * sides[1].0.sign() > 0;
        let far = two.is_some_and(|l| (0..2).all(|k| !fits(&distance[k], &allowed(&l, k, self.format, most))));
        Some(if far && outside { Match::Disagrees } else { Match::CannotTell })
    }

        /// The rule for a loss whose probability is below twice the smallest normal float.
    fn may_be_lost(&self, part: Option<Part>, i: usize, ends: &[Q; 2], g: &Q, half: &Q, infinite: bool) -> Option<bool> {
        let turn = |x: &Q| (x.0.clone().neg(), x.1.clone());
        let (low, high, g) = match part {
            Some(Part::LogP) => (turn(&ends[1]), turn(&ends[0]), turn(g)),
            Some(Part::Loss | Part::LossBits) => (ends[0].clone(), ends[1].clone(), g.clone()),
            _ => return Some(false),
        };
        // the probability of a loss is e^−x, or 2^−x
        let p = |x: &Q| {
            if x.0.sign() <= 0 {
                return exactly(&one());
            }
            let x = ratio(&x.0, &x.1);
            exp(true, &if part == Some(Part::LossBits) { product(&x, &log_two()) } else { x }, false)
        };
        let [_, least, normal, _] = shape(self.format);
        let power = |k: i64| times(&exactly(&one()), &one(), k);
        if order(&p(&high), &power(normal + 1), false) == Claim::True || g.0.neg {
            return Some(false);
        }
        if infinite {
            return Some(true);
        }
        let give = and(&by(&int(4), &spacing(&g, self.format)), half);
        let most = match self.line(Some(Part::P), i, self.format, false)? {
            None => exactly(&one()),
            Some([a, b, _]) => {
                let p = p(&low);
                plus(&plus(&p, &product(&p, &ratio(&a.0, &a.1))), &ratio(&b.0, &b.1))
            }
        };
        Some(order(&p(&and(&g, &give)), &most, true) != Claim::False && order(&p(&less(&g, &give)), &power(least), false) != Claim::False)
    }
}

fn of(e: &End) -> Option<Q> {
    let (m, e) = signed(e)?;
    Some(by(&(m, one()), &power(e)))
}

/// Log 2 to 30 digits, shown to be right by e^x.
fn log_two() -> Pair {
    let d = big_pow(&Big::of_u64(10), 30);
    let digits = |last: u8| number(&format!("69314718055994530941723212145{last}"), 0).unwrap().0;
    let (low, high) = (ratio(&digits(8), &d), ratio(&digits(9), &d));
    let two = exactly(&Big::of_u64(2));
    assert!(order(&exp(false, &low, false), &two, true) == Claim::True && order(&exp(false, &high, false), &two, false) == Claim::True);
    [low[0].clone(), high[1].clone()]
}

/// Whether `float` (as `f32:3f800000`) is the nearest to the decimal: at least as close as both its neighbours, and even if one is as close.
pub fn check_nearest(decimal: &str, f: Format, float: &str) -> bool {
    let Some((g, bits)) = raw(float) else { return false };
    let same_sign = decimal.starts_with('-') == (bits >> (shape_bits(f) - 1) == 1);
    if g != f || !same_sign {
        return false;
    }
    if let (Some(a), Some(b)) = (plain(decimal), plain(float)) {
        if a != "number" || b != "number" {
            return a == b && a != "nan";
        }
    }
    let size = bits & !(1 << (shape_bits(f) - 1));
    let Some(x) = number(decimal, 0).map(|x| abs(&x)) else { return false };
    let far = |b: u64| abs(&less(&value(f, b), &x));
    let here = far(size);
    // the number after the largest float stands for infinity
    let others = [size.checked_sub(1), Some(size + 1)];
    others.into_iter().flatten().all(|b| {
        let d = less(&here, &far(b)).0.sign();
        d < 0 || d == 0 && size % 2 == 0
    })
}
