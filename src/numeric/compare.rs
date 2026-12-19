//! Comparing a program's number with the true one: within line 1 it agrees, beyond line 2 it
//! disagrees, and each must hold wherever the true value lies between its bounds. All exact; the checker works it out again.

use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Match {
    Agrees,
    Disagrees,
    CannotTell,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comparison {
    pub says: Match,
    /// The least and greatest distance from the true value, in ulps. None when a number is infinite.
    pub ulps: Option<[String; 2]>,
    /// Why it cannot tell; otherwise empty.
    pub why: &'static str,
}

impl Comparison {
    /// The one that disagrees, then the one that cannot be told, then the one that is further off.
    pub fn worse_than(&self, other: &Comparison) -> bool {
        let rank = |c: &Comparison| match c.says {
            Match::Agrees => 0,
            Match::CannotTell => 1,
            Match::Disagrees => 2,
        };
        // without a distance, an infinite one
        let off = |c: &Comparison| c.ulps.as_ref().and_then(|u| read(&u[0], 0, ALONE).ok());
        rank(self).cmp(&rank(other)).then_with(|| match (off(self), off(other)) {
            (Some(a), Some(b)) => if at_most(&a, &b) { Ordering::Less } else { Ordering::Greater },
            (a, b) => b.is_some().cmp(&a.is_some()),
        }) == Ordering::Greater
    }
}

const LOST: &str = "the probability is nearly too small for this format, and some correct programs lose it";
const FEW_DIGITS: &str = "the number compared has too few digits";
const ROUNDED: &str = "the question's numbers were rounded, so the true value is not known closely enough";
const EVERY: &str = "some of the values the number stands for are within the ulps allowed and some are not";
const BETWEEN: &str = "it is further off than careful code, but some correct programs are";

// ------------------------------------------------------------------ exact fractions

fn over(n: u64, d: u64) -> Exact {
    Exact { neg: false, n: nat_u64(n), d: nat_u64(d) }
}

fn two_to(k: i64) -> Exact {
    Exact { neg: false, n: shl(&[1], k.max(0)), d: shl(&[1], (-k).max(0)) }
}

fn times(x: &Exact, y: &Exact) -> Exact {
    Exact { neg: x.neg != y.neg, n: nat_mul(&x.n, &y.n), d: nat_mul(&x.d, &y.d) }
}

fn sum(xs: &[&Exact]) -> Exact {
    xs.iter().fold(over(0, 1), |s, x| s.plus(x, false))
}

fn size(x: &Exact) -> Exact {
    Exact { neg: false, ..x.clone() }
}

fn at_most(x: &Exact, y: &Exact) -> bool {
    !x.plus(y, true).neg
}

fn larger(x: Exact, y: Exact) -> Exact {
    if at_most(&x, &y) { y } else { x }
}

fn round_up(x: &Exact) -> Exact {
    let (q, r) = nat_divrem(&x.n, &x.d);
    Exact { neg: false, n: if r.is_empty() { q } else { nat_add(&q, &[1]) }, d: nat_u64(1) }
}

fn of_end(e: &End) -> Exact {
    times(&Exact { neg: e.neg, n: e.m.clone(), d: nat_u64(1) }, &two_to(e.e as i64))
}

// ------------------------------------------------------------------ formats

/// Half the gap between 1 and the next float.
fn unit(f: Format) -> Exact {
    two_to(-f.shape().0)
}

/// The smallest normal number.
fn normal(f: Format) -> Exact {
    two_to(f.shape().1 + f.shape().0 - 1)
}

/// The gap between neighbouring floats at v.
fn gap(v: &Exact, f: Format) -> Exact {
    let (p, least, ..) = f.shape();
    if v.n.is_empty() {
        return two_to(least);
    }
    two_to((floor_log2(v) - p + 1).max(least))
}

// ------------------------------------------------------------------ the two lines

/// The allowed distance from a true value v: by_value·|v| + fixed, and `ulps` times the gap between this format's floats.
struct Line {
    by_value: Exact,
    fixed: Exact,
    ulps: Exact,
    format: Format,
}

impl Line {
    fn at(&self, v: &Exact, gap_at: &Exact) -> Exact {
        sum(&[&times(&self.by_value, &size(v)), &self.fixed, &times(&self.ulps, &gap(gap_at, self.format))])
    }
}

enum Of {
    Function(Function),
    /// Each logit at its lowest, the largest one at its highest, and the largest size that one can have.
    Classes { part: Part, low: Vec<Option<Exact>>, top: Exact, size: Exact },
    /// Their total size over the words, in bits; and how many there are.
    Losses(Exact, u64),
    Probabilities(u64),
}

/// What a question's lines depend on.
pub struct Lines {
    format: Format,
    /// Set by the caller in place of both lines.
    ulps: Option<Exact>,
    rounded: bool,
    of: Of,
    /// A printed `got` is every value it could have been cut from: it agrees only if all of them are within the lines (used with the caller's `ulps`).
    all_of_it: bool,
}

impl Lines {
    /// For a question that has an answer.
    pub fn new(q: &Question, inputs: Inputs, format: Format, ulps: Option<&str>) -> Result<Lines, String> {
        let rounded = inputs == Inputs::Rounded;
        let ulps = ulps.map(|t| read(t, 0, LISTED)).transpose()?;
        if ulps.as_ref().is_some_and(|x| x.neg) {
            return Err(String::from("ulps is 0 or more"));
        }
        let of = match *q {
            Question::Of(f, _) => Of::Function(f),
            Question::Class(part, z, _) => {
                let side = |s: i8| z.iter().map(|t| logit(t, s)).collect::<Result<Vec<_>, _>>();
                let (low, high) = (side(-(rounded as i8))?, side(rounded as i8)?);
                let top = |z: &[Option<Exact>]| z[largest(z, 0)].clone().unwrap();
                let (least, top) = (top(&low), top(&high));
                Of::Classes { part, low, size: larger(size(&least), size(&top)), top }
            }
            Question::BitsPerWord(Given::Losses, list, words) => {
                let side = |s: i8| total(list, s, true);
                let size = match (side(-(rounded as i8))?, side(rounded as i8)?) {
                    // 1/log 2 = 1.4427
                    (Ok(a), Ok(b)) => times(&times(&larger(a, b), &over(14_427, 10_000)), &over(1, words)),
                    // an infinite total has no lines
                    _ => over(0, 1),
                };
                Of::Losses(size, list.len() as u64)
            }
            Question::BitsPerWord(Given::Probabilities, list, _) => Of::Probabilities(list.len() as u64),
        };
        Ok(Lines { format, ulps, rounded, of, all_of_it: false })
    }

    /// Judge a printed `got` as the whole interval of values it stands for: agrees only if every one is within the line.
    pub fn all_of_it(mut self) -> Lines {
        self.all_of_it = true;
        self
    }

    /// Line 1 or 2 with `f`'s rounding. `None` is no limit.
    fn line(&self, class: usize, asked: Option<Part>, f: Format, second: bool) -> Option<Line> {
        let (log, root) = (|n: u64| n.next_power_of_two().trailing_zeros() as u64, |n: u64| (0..).find(|r| r * r >= n).unwrap());
        // adding up n numbers: a rule of thumb, and a proved worst case
        let adding = |n: u64| if second { n } else { log(n) + root(n) };
        let u = unit(f);
        let line = |by_value, fixed| Some(Line { by_value, fixed, ulps: over(0, 1), format: f });
        match &self.of {
            Of::Function(g) => {
                let (one, two) = match g {
                    Function::Sqrt => (over(1, 1), 1),
                    Function::Exp => (over(3, 1), 20),
                    Function::Log | Function::Log2 => (over(4, 1), 8),
                };
                Some(Line { by_value: over(0, 1), fixed: over(0, 1), ulps: if second { over(two, 1) } else { one }, format: f })
            }
            Of::Losses(size, n) => line(over(0, 1), times(&times(&over(adding(*n) + 8, 1), &u), size)),
            Of::Probabilities(n) => line(times(&over(adding(*n) + 20, 1), &u), times(&over(if second { 66_000 } else { 600 }, 1), &u)),
            Of::Classes { part, low, top, size } => {
                let n = low.len() as u64;
                let below = low[class].as_ref().map_or(over(0, 1), |x| x.plus(top, true));
                let (d, deep) = (round_up(&below), below.beyond(1_000));
                let summing = if second { over(n - 1, 1).plus(&round_up(size), false) } else { over(adding(n), 1) };
                // x/(1 − x), for x below ½
                let compounded = |k: Exact| {
                    let x = times(&k.plus(&summing, false), &u);
                    (nat_cmp(&shl(&x.n, 1), &x.d) == Ordering::Less).then(|| Exact { neg: false, d: nat_sub(&x.d, &x.n), n: x.n })
                };
                let of_p = || if deep { Some(over(0, 1)) } else { compounded(sum(&[&d, &d, &over(10 * log(n) + 82, 1)])) };
                match asked.unwrap_or(*part) {
                    Part::Gradient(t) if t != class => self.line(class, Some(Part::P), f, second),
                    Part::P if second => line(of_p()?, normal(f)),
                    Part::P => {
                        let short = self.format != f;
                        line(of_p()?, two_to(self.format.shape().1 + !short as i64))
                    }
                    Part::Rest | Part::Gradient(_) if second => line(over(0, 1), compounded(over(10 * log(n) + 82, 1))?.plus(&u, false)),
                    // a fraction of p = 1 − v
                    Part::Rest | Part::Gradient(_) => {
                        let k = of_p()?;
                        line(Exact { neg: true, ..k.clone() }, k.plus(&u, false))
                    }
                    loss => {
                        let nats = sum(&[&compounded(over(14 * log(n) + 82, 1))?, &times(&times(&over(12, 1), &d), &u)]);
                        line(over(0, 1), if loss == Part::LossBits { times(&nats, &over(3, 2)) } else { nats })
                    }
                }
            }
        }
    }

    fn lines(&self, class: usize) -> [Option<Line>; 2] {
        let f = self.format;
        if let Some(k) = &self.ulps {
            return [(); 2].map(|_| Some(Line { by_value: over(0, 1), fixed: over(0, 1), ulps: k.clone(), format: f }));
        }
        if !matches!(f, Format::F16 | Format::Bf16) {
            return [self.line(class, None, f, false), self.line(class, None, f, true)];
        }
        // the f32 line and one rounding to 16 bits
        let mut one = self.line(class, None, Format::F32, false);
        if let Some(l) = &mut one {
            l.by_value = l.by_value.plus(&unit(f), false);
        }
        [one, self.line(class, None, f, true)]
    }

    /// Compares `got` with the answer to the question. For a softmax, `class` is the class; otherwise it is not used.
    pub fn compare(&self, class: usize, answer: &Answer, got: &str, got_rounded: bool) -> Result<Comparison, String> {
        let part = if let Of::Classes { part, .. } = self.of { Some(part) } else { None };
        let reply = |says, why| Ok(Comparison { says, ulps: None, why });
        let infinite = match special(got) {
            Some(Special::Nan) => return reply(Match::Disagrees, ""),
            Some(Special::Infinite(neg)) => Some(neg),
            None => None,
        };
        let (l, u) = match answer {
            Answer::Infinite(_) => return reply(if infinite == Some(part == Some(Part::LogP)) { Match::Agrees } else { Match::Disagrees }, ""),
            Answer::Exact(t) => {
                let x = read(t, 0, (usize::MAX, 0))?;
                (x.clone(), x)
            }
            Answer::Within(b) => (of_end(&b.lower), of_end(&b.upper)),
        };
        // infinity stands for the first number that is too large
        let g = match infinite {
            Some(neg) => Exact { neg, ..two_to(self.format.shape().2 + 1) },
            None => read(got, 0, ALONE)?,
        };
        let half = if got_rounded && infinite.is_none() { g.plus(&read(got, 1, ALONE)?, true) } else { over(0, 1) };
        let distance = |v: &Exact| if infinite.is_some() && v.neg == g.neg && at_most(&size(&g), &size(v)) { over(0, 1) } else { size(&g.plus(v, true)) };
        let (dl, du) = (distance(&l), distance(&u));
        let least = if l.neg != u.neg { over(0, 1) } else if l.neg { size(&u) } else { l.clone() };
        let most = larger(size(&l), size(&u));
        let inside = at_most(&l, &g) && at_most(&g, &u);
        let [one, two] = self.lines(class);
        let within = |x: &Line, v: &Exact, d: &Exact, gap_at: &Exact| at_most(d, &x.at(v, gap_at).plus(&half, false));
        let every = self.all_of_it && !half.n.is_empty();
        // some value of the printed interval is within the line (`within`); every one is when the line holds the distance plus the half-width
        let all_within = |x: &Line, v: &Exact, d: &Exact, gap_at: &Exact| at_most(&d.plus(&half, false), &x.at(v, gap_at));
        let near = [(&l, &dl), (&u, &du)].map(|(v, d)| one.as_ref().is_some_and(|x| if every { all_within(x, v, d, &least) } else { within(x, v, d, &least) }));
        let far = [(&l, &dl), (&u, &du)].map(|(v, d)| two.as_ref().is_some_and(|x| !within(x, v, d, &most)));
        let enough = every || half.n.is_empty() || at_most(&times(&half, &over(10, 1)), &least);
        let (says, why) = if near == [true; 2] && enough {
            (Match::Agrees, "")
        } else if near != [true; 2] && part.is_some_and(|p| self.lost(class, p, &l, &u, &g, &half, infinite.is_some())) {
            (Match::CannotTell, LOST)
        } else if far == [true; 2] && !inside {
            (Match::Disagrees, "")
        } else if near == [true; 2] {
            (Match::CannotTell, FEW_DIGITS)
        } else if every {
            // the digits are the cause only if the same number written exactly would have agreed
            let exact = [(&l, &dl), (&u, &du)].map(|(v, d)| one.as_ref().is_some_and(|x| at_most(d, &x.at(v, &least))));
            (Match::CannotTell, if exact == [true; 2] { FEW_DIGITS } else { EVERY })
        } else if self.rounded && (inside || near[0] != near[1] || far[0] != far[1]) {
            (Match::CannotTell, ROUNDED)
        } else {
            (Match::CannotTell, BETWEEN)
        };
        let ulps = |d: &Exact, v: &Exact| {
            let x = times(d, &Exact { neg: false, n: gap(v, self.format).d, d: gap(v, self.format).n });
            if x.n.is_empty() { String::from("0") } else { shortened(&printed(&publish(x.size().lo, 192, false, false), false), 3) }
        };
        let (a, b) = if at_most(&dl, &du) { ((&dl, &l), (&du, &u)) } else { ((&du, &u), (&dl, &l)) };
        let ulps = infinite.is_none().then(|| [if inside { String::from("0") } else { ulps(a.0, a.1) }, ulps(b.0, b.1)]);
        Ok(Comparison { says, ulps, why })
    }

    /// Whether a loss may have been taken from a probability too small to hold: p is below twice the smallest normal float, and `got` is infinite,
    /// or between the loss of p + line 2 of p and the loss of the smallest float, give or take 4 ulps.
    fn lost(&self, class: usize, part: Part, l: &Exact, u: &Exact, g: &Exact, half: &Exact, infinite: bool) -> bool {
        // as losses, at least 0
        let (l, u, g) = match part {
            Part::LogP => (size(u), size(l), Exact { neg: !g.neg && !g.n.is_empty(), ..g.clone() }),
            Part::Loss | Part::LossBits => (l.clone(), u.clone(), g.clone()),
            _ => return false,
        };
        let f = self.format;
        // e^−x, or 2^−x
        let e = |x: &Exact| {
            let (i, most) = if part == Part::LossBits { (x.size().times(log_2()), 14_400) } else { (x.size(), MAX_EXP) };
            let cut = || I { lo: ZERO, hi: W::of(1).shifted(-14_400) };
            if x.neg || x.n.is_empty() { I::of(1) } else if x.beyond(most) { cut() } else { exp(true, i) }
        };
        let least_p = e(&u).lo;
        if self.ulps.is_some() || sub(least_p, normal(f).size().lo.shifted(1), false).is_some() || g.neg {
            return false;
        }
        if infinite {
            return true;
        }
        let give = sum(&[&times(&over(4, 1), &gap(&g, f)), half]);
        let most_p = match self.line(class, Some(Part::P), f, true) {
            None => W::of(1),
            Some(line) => {
                let p = e(&l).hi;
                add(add(p, mul(p, line.by_value.size().hi, true), true), line.fixed.size().hi, true)
            }
        };
        let least_got = e(&g.plus(&give, false)).lo;
        let most_got = e(&give.plus(&g, true)).hi;
        sub(most_p, least_got, true).is_some() && sub(most_got, two_to(f.shape().1).size().lo, true).is_some()
    }
}
