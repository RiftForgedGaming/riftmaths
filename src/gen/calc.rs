//! The derivatives of the derivative gate. An expression and its derivative are built together, as text, by this module's own
//! rules.

use super::*;
use crate::calc::notation::read;
use crate::calc::FUNCTIONS;
use crate::check::calc::in_numbers;
use crate::numeric::ranges::Range;

/// Parts, as the notation counts them.
pub const SIZES: [(usize, usize); 3] = [(3, 15), (16, 35), (36, 60)];
/// What a problem may have; tiers 2 and 3 need a least share of each.
pub const TRAITS: [&str; 9] = ["exp", "log", "sin", "cos", "tan", "sqrt", "a function inside a function", "a constant letter", "a quotient"];
pub const INSIDE: usize = 6;
pub const CONSTANT: usize = 7;
pub const QUOTIENT: usize = 8;
/// Why a problem was drawn again.
pub const REDRAWN: [&str; 4] = ["the derivative is 0", "more parts than the notation takes", "no point where both sides are defined", "the wrong formula is not different"];
pub const WRONG: [&str; 4] = ["a sign changed", "a factor 1.01", "1/100 added", "a chain factor left out"];

#[derive(Clone, Debug)]
pub struct CalcProblem {
    /// `d/dz f`
    pub question: String,
    pub right: String,
    pub wrong: String,
    /// One of `WRONG`.
    pub kind: usize,
    pub size: usize,
    pub has: [bool; TRAITS.len()],
}

/// An expression; its derivative, unless nothing in it varies; and the derivative with one chain factor left out, if there is one.
struct Built {
    f: String,
    d: Option<String>,
    broken: Option<String>,
}

pub struct CalcStream {
    s: u64,
    tier: usize,
    has: [bool; TRAITS.len()],
    pub redrawn: [u32; REDRAWN.len()],
}

impl CalcStream {
    /// `tier` is 0 to 2.
    pub fn new(seed: u64, tier: usize) -> CalcStream {
        let first = |mut s: u64| splitmix64(&mut s);
        CalcStream { s: first(first(seed) ^ tier as u64), tier, has: Default::default(), redrawn: Default::default() }
    }

    fn below(&mut self, n: usize) -> usize {
        below(&mut self.s, n as u64) as usize
    }

    pub fn next(&mut self) -> CalcProblem {
        loop {
            match self.draw() {
                Ok(p) => return p,
                Err(why) => self.redrawn[why] += 1,
            }
        }
    }

    fn draw(&mut self) -> Result<CalcProblem, usize> {
        let (least, most) = SIZES[self.tier];
        let size = least + self.below(most + 1 - least);
        self.has = Default::default();
        let Built { f, d, broken } = self.build(size, false, 0, false);
        let right = d.ok_or(0usize)?;
        let mut kind = self.below(4);
        if kind == 3 && broken.is_none() {
            kind = self.below(3);
        }
        let wrong = match kind {
            0 => format!("-({right})"),
            1 => format!("1.01*({right})"),
            2 => format!("{right} + 0.01"),
            _ => broken.unwrap(),
        };
        let question = format!("d/dx {f}");
        let p = CalcProblem { question, right, wrong, kind, size, has: self.has };
        let texts = [&p.right, &p.wrong].map(|g| format!("{} = {g}", p.question));
        // a refusal for anything but size is the gate's to report
        let limits = ["more than", "functions of more than", "too many", "the text is too long"];
        if texts.iter().filter_map(|t| read(t).err()).any(|why| limits.iter().any(|l| why.starts_with(l))) {
            return Err(1);
        }
        let [Some(x), Some(y)] = texts.map(|t| in_numbers(&t)) else { return Ok(p) };
        if x.iter().all(|p| p.is_none()) {
            return Err(2);
        }
        // different by more than the check's own derivative is uncertain there
        let apart = |(x, y): (&Option<(Range, Range)>, &Option<(Range, Range)>)| {
            let (Some((d, right)), Some((_, wrong))) = (x, y) else { return false };
            !d.plus(wrong.plus(right.neg())).meets(*d)
        };
        if !x.iter().zip(&y).any(apart) {
            return Err(3);
        }
        Ok(p)
    }

    /// `size` parts. `positive` asks for something that is positive when the letters are.
    fn build(&mut self, size: usize, positive: bool, inside: usize, powered: bool) -> Built {
        if size == 1 {
            let constant = |f: String| Built { f, d: None, broken: None };
            return match self.below(20) {
                0..=15 => self.letter(),
                16..=18 => constant(format!("{}", 1 + self.below(9))),
                _ => constant(format!("{}.{}", self.below(3), 1 + self.below(9))),
            };
        }
        if size == 2 || self.below(10) < 4 {
            if inside < 3 && (powered || self.below(3) > 0) {
                return self.function(size, positive, inside);
            }
            if !powered {
                let n = 2 + self.below(3);
                let Built { f, d, broken } = self.build(size - 1, positive, inside, true);
                let outer = if n == 2 { format!("2*({f})") } else { format!("{n}*({f})^{}", n - 1) };
                return Built { f: format!("({f})^{n}"), broken: self.chain(&outer, &d, broken), d: d.map(|d| times(&outer, &d)) };
            }
        }
        if size == 2 {
            // no function fits here
            let Built { f, d, broken } = self.letter();
            return Built { f: format!("sqrt({f})"), broken, d: d.map(|d| format!("{d}/(2*sqrt({f}))")) };
        }
        let left = 1 + self.below(size - 2);
        let kind = self.below(if positive { 8 } else { 10 });
        let (u, v) = (self.build(left, positive, inside, powered), self.build(size - 1 - left, positive, inside, powered));
        // which side's broken derivative is used, if there is a choice
        let first = self.below(2) == 0;
        let (f, g) = (&u.f, &v.f);
        let join = |du: &Option<String>, dv: &Option<String>| match kind {
            0..=2 | 8.. => match (du, dv) {
                (Some(x), Some(y)) if kind < 8 => Some(format!("{x} + {y}")),
                (Some(x), Some(y)) => Some(format!("{x} - ({y})")),
                (Some(x), None) => Some(x.clone()),
                (None, Some(y)) if kind < 8 => Some(y.clone()),
                (None, Some(y)) => Some(format!("0 - ({y})")),
                _ => None,
            },
            3..=5 => match (du, dv) {
                (Some(x), Some(y)) => Some(format!("{} + {}", times(g, x), times(f, y))),
                (Some(x), None) => Some(times(g, x)),
                (None, Some(y)) => Some(times(f, y)),
                _ => None,
            },
            _ => match (du, dv) {
                (Some(x), Some(y)) => Some(format!("({} - {})/({g})^2", times(g, x), times(f, y))),
                (Some(x), None) => Some(format!("({x})/({g})")),
                (None, Some(y)) => Some(format!("0 - {}/({g})^2", times(f, y))),
                _ => None,
            },
        };
        self.has[QUOTIENT] |= kind == 6 || kind == 7;
        let broken = match (&u.broken, &v.broken) {
            (Some(_), other) if first || other.is_none() => join(&u.broken, &v.d),
            (_, Some(_)) => join(&u.d, &v.broken),
            _ => None,
        };
        let text = match kind {
            0..=2 => format!("{f} + {g}"),
            3..=5 => times(f, g),
            6 | 7 => format!("({f})/({g})"),
            _ => format!("{f} - ({g})"),
        };
        Built { d: join(&u.d, &v.d), broken, f: text }
    }

    fn letter(&mut self) -> Built {
        let varies = self.below(16) < 9;
        self.has[CONSTANT] |= !varies;
        let f = if varies { "x" } else { ["a", "b", "c_1"][self.below(3)] };
        Built { f: f.into(), d: varies.then(|| "1".into()), broken: None }
    }

    /// A letter, or a letter and something positive. The root of a square, as in 1/(x - sqrt(x^2)), would make denominators that can be 0 for
    /// every positive x, and the check rightly can't tell.
    fn under_root(&mut self, size: usize, inside: usize) -> Built {
        let first = self.letter();
        if size == 1 {
            return first;
        }
        let Built { f, d, broken } = self.build(size - 2, true, inside, false);
        let plus = |d: Option<String>| match (&first.d, d) {
            (Some(x), Some(y)) => Some(format!("{x} + {y}")),
            (x, y) => y.or(x.clone()),
        };
        Built { f: format!("{} + {f}", first.f), broken: broken.and_then(|b| plus(Some(b))), d: plus(d) }
    }

    fn function(&mut self, size: usize, positive: bool, inside: usize) -> Built {
        let name = if positive { ["exp", "sqrt"][self.below(2)] } else { FUNCTIONS[self.below(6)] };
        let name = if name == "sqrt" && size == 3 { "exp" } else { name };
        self.has[FUNCTIONS.iter().position(|f| *f == name).unwrap()] = true;
        self.has[INSIDE] |= inside > 0;
        let Built { f: u, d, broken } = match name {
            "sqrt" => self.under_root(size - 1, inside + 1),
            _ => self.build(size - 1, positive || name == "log", inside + 1, false),
        };
        let outer = match name {
            "exp" => format!("exp({u})"),
            "log" => format!("1/({u})"),
            "sin" => format!("cos({u})"),
            "cos" => format!("(0 - sin({u}))"),
            "tan" => format!("(1 + tan({u})^2)"),
            _ => format!("1/(2*sqrt({u}))"),
        };
        Built { f: format!("{name}({u})"), broken: self.chain(&outer, &d, broken), d: d.map(|d| times(&outer, &d)) }
    }

    /// The chain factor left out here, or further in.
    fn chain(&mut self, outer: &str, d: &Option<String>, broken: Option<String>) -> Option<String> {
        match broken {
            Some(b) if self.below(2) == 0 => Some(times(outer, &b)),
            b => d.as_ref().filter(|d| *d != "1").map(|_| outer.to_string()).or_else(|| b.map(|b| times(outer, &b))),
        }
    }
}

fn times(x: &str, y: &str) -> String {
    if y == "1" { format!("({x})") } else { format!("({x})*({y})") }
}
