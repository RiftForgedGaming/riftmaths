//! Whether g is the derivative of f.
//!
//! Two ways, neither using the engine's algebra. They share the engine's reader of the text (`calc::notation::read`, `calc::letter_name`) and its interval type `Range`:
//! - **Exactly** (`ring`). Value and derivative together, as fractions of polynomials in the letters and one or two unknowns for each function.
//! - **In numbers** (`numeric::ranges`), at ten fixed points. Ranges that have no number in common are different.

mod ring;

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::*;
use crate::numeric::ranges::Range;
use crate::value::KIND_EXPR;
use ring::{int, Fraction, Got, Ring, Stop};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Proved,
    /// And at which values of the letters.
    Wrong(String),
    CannotTell(&'static str),
    /// Equal by one way and different by the other.
    Disagree(String),
}

pub const TOO_LARGE: &str = "too large";
pub const NOT_SHOWN: &str = "not shown equal";
pub const NO_POINT: &str = "no point where both sides are defined";
pub const DENOMINATOR: &str = "a denominator could be 0 everywhere";

// ------------------------------------------------------------------ expressions

#[derive(Clone, Debug)]
enum Node {
    Number(Big, Big),
    Letter(u32),
    Sum(Vec<usize>),
    Product(Vec<usize>),
    Power(usize, i32),
    Function(usize, usize),
}

/// In the order of the engine's rows.
const NAMES: [&str; 6] = ["exp", "log", "sin", "cos", "tan", "sqrt"];
const EXP: usize = 0;
const LOG: usize = 1;
const SIN: usize = 2;
const COS: usize = 3;
const SQRT: usize = 5;

/// Every part comes before the whole.
type Nodes = Vec<Node>;

fn node(nodes: &mut Nodes, n: Node) -> usize {
    nodes.push(n);
    nodes.len() - 1
}

/// The engine's rows as expressions. `None` for a malformed one.
#[derive(Default)]
struct Rows {
    seen: BTreeMap<u32, usize>,
}

impl Rows {
    fn node(&mut self, a: &Arena, v: u32, nodes: &mut Nodes, depth: usize) -> Option<usize> {
        if let Some(&i) = self.seen.get(&v) {
            return Some(i);
        }
        ((v as usize) < a.kind.len() && depth < 1000).then_some(())?;
        spend(1);
        let n = if a.kind[v as usize] != KIND_EXPR {
            mcell_ok(a, v).then_some(())?;
            let (n, d) = parts(a, v);
            Node::Number(n, d)
        } else {
            let (from, len) = (a.off[v as usize] as usize, a.len[v as usize] as usize);
            let rows = a.cells.get(from..from + len)?;
            let mut ps = Vec::new();
            for &r in rows {
                ps.push(if r < v { self.node(a, r, nodes, depth + 1)? } else { return None });
            }
            let (what, data) = (a.num[v as usize], a.den[v as usize]);
            match (what, ps.len()) {
                (0, 0) => Node::Letter(data),
                (1, 2..) => Node::Sum(ps),
                (2, 2..) => Node::Product(ps),
                (3, 1) if data != 0 && (data as i32).unsigned_abs() <= 64 => Node::Power(ps[0], data as i32),
                (4..=9, 1) => Node::Function(what as usize - 4, ps[0]),
                _ => return None,
            }
        };
        let i = node(nodes, n);
        self.seen.insert(v, i);
        Some(i)
    }
}

fn letter_row(a: &Arena, v: u32) -> Option<u32> {
    let i = v as usize;
    (i < a.kind.len() && a.kind[i] == KIND_EXPR && a.num[i] == 0 && a.len[i] == 0).then(|| a.den[i])
}

// ------------------------------------------------------------------ the question's text

/// A question that `calc::notation` has read, read again in another way.
#[derive(Default)]
struct Text {
    nodes: Nodes,
    meanings: BTreeMap<u32, usize>,
}

struct Side<'a> {
    s: &'a [u8],
    at: usize,
}

impl Side<'_> {
    fn is(&mut self, c: u8) -> bool {
        let yes = self.s.get(self.at) == Some(&c);
        self.at += yes as usize;
        yes
    }
    fn run(&mut self, ok: fn(&u8) -> bool) -> String {
        let t: String = self.s[self.at..].iter().take_while(|c| ok(c)).map(|&c| c as char).collect();
        self.at += t.len();
        t
    }
    /// A letter with its number, from its first character.
    fn letter(&mut self) -> Option<u32> {
        let c = *self.s.get(self.at).filter(|c| c.is_ascii_lowercase())? - b'a';
        self.at += 1;
        let number = if self.is(b'_') { 1 + self.run(u8::is_ascii_digit).parse::<u32>().ok().filter(|&k| k < 1000)? } else { 0 };
        Some(c as u32 + 26 * number)
    }
}

impl Text {
    fn whole(&mut self, s: &str) -> Option<usize> {
        let bare: Vec<u8> = s.bytes().filter(|c| !c.is_ascii_whitespace()).collect();
        let mut side = Side { s: &bare, at: 0 };
        self.sum(&mut side).filter(|_| side.at == bare.len())
    }
    fn sum(&mut self, s: &mut Side) -> Option<usize> {
        let mut terms = Vec::new();
        loop {
            let minus = s.is(b'-');
            if !minus && !s.is(b'+') && !terms.is_empty() {
                break;
            }
            let mut t = self.product(s)?;
            if minus {
                let m = node(&mut self.nodes, Node::Number(Big::of_i64(-1), Big::of_u64(1)));
                t = node(&mut self.nodes, Node::Product(vec![m, t]));
            }
            terms.push(t);
        }
        Some(node(&mut self.nodes, Node::Sum(terms)))
    }
    fn product(&mut self, s: &mut Side) -> Option<usize> {
        let mut factors = vec![self.power(s)?];
        loop {
            let under = s.is(b'/');
            // a number right before something multiplies it
            let more = s.s.get(s.at).is_some_and(|c| c.is_ascii_lowercase() || *c == b'(');
            if !under && !s.is(b'*') && !more {
                break;
            }
            let f = self.power(s)?;
            factors.push(if under { node(&mut self.nodes, Node::Power(f, -1)) } else { f });
        }
        Some(node(&mut self.nodes, Node::Product(factors)))
    }
    fn power(&mut self, s: &mut Side) -> Option<usize> {
        let base = self.single(s)?;
        if !s.is(b'^') {
            return Some(base);
        }
        let open = s.is(b'(');
        let minus = s.is(b'-');
        let n: i32 = s.run(u8::is_ascii_digit).parse().ok().filter(|n| (1..=64).contains(n))?;
        (!open || s.is(b')')).then(|| node(&mut self.nodes, Node::Power(base, if minus { -n } else { n })))
    }
    fn single(&mut self, s: &mut Side) -> Option<usize> {
        if s.is(b'(') {
            return self.sum(s).filter(|_| s.is(b')'));
        }
        let digits = s.run(u8::is_ascii_digit);
        if !digits.is_empty() {
            let after = if s.is(b'.') { s.run(u8::is_ascii_digit) } else { String::new() };
            let big = |t: String| Big::of_digits(&t.bytes().rev().map(|b| b - b'0').collect::<Vec<u8>>());
            let ten = format!("1{}", "0".repeat(after.len()));
            return Some(node(&mut self.nodes, Node::Number(big(digits + &after), big(ten))));
        }
        let from = s.at;
        let name = s.run(u8::is_ascii_lowercase);
        if s.is(b'(') {
            let f = NAMES.iter().position(|f| *f == if name == "ln" { "log" } else { &name })?;
            let v = self.sum(s).filter(|_| s.is(b')'))?;
            return Some(node(&mut self.nodes, Node::Function(f, v)));
        }
        s.at = from;
        let letter = s.letter()?;
        Some(self.meanings.get(&letter).copied().unwrap_or_else(|| node(&mut self.nodes, Node::Letter(letter))))
    }
}

/// The expressions, the letter after `d/d`, the left side and the right side.
fn read(text: &str) -> Option<(Nodes, Option<u32>, usize, Option<usize>)> {
    let (asked, meanings) = text.split_once("where").map_or((text, None), |(a, m)| (a, Some(m)));
    let mut t = Text::default();
    // each may use those after it
    for m in meanings.iter().flat_map(|m| m.rsplit(',')) {
        let (name, text) = m.split_once('=')?;
        let letter = Side { s: name.trim().as_bytes(), at: 0 }.letter()?;
        let v = t.whole(text)?;
        t.meanings.insert(letter, v);
    }
    let varying = || {
        let s = asked.trim_start().strip_prefix('d')?.trim_start().strip_prefix('/')?.trim_start().strip_prefix('d')?;
        let mut side = Side { s: s.as_bytes(), at: 0 };
        let letter = side.letter()?;
        Some((letter, asked.len() - s.len() + side.at))
    };
    let (letter, asked) = varying().map_or((None, asked), |(l, at)| (Some(l), &asked[at..]));
    let mut sides = asked.split('=');
    let left = t.whole(sides.next()?)?;
    let right = match sides.next() {
        Some(r) => Some(t.whole(r)?),
        None => None,
    };
    Some((t.nodes, letter, left, right))
}

// ------------------------------------------------------------------ the two ways together

/// The letters' values at the ten points, in thirty-seconds: the first in the alphabet has the first.
const POINTS: [[i64; 16]; 10] = [
    [98, 67, 6, 50, 15, 31, 27, 17, 72, 76, 52, 75, 87, 47, 7, 85],
    [14, 80, 52, 28, 93, 53, 6, 64, 69, 75, 56, 30, 5, 77, 42, 39],
    [25, 68, 10, 78, 95, 30, 15, 7, 38, 80, 29, 54, 82, 74, 33, 21],
    [6, 93, 13, 11, 62, 35, 34, 66, 87, 40, 83, 67, 25, 5, 50, 28],
    [-70, -47, -28, -35, -91, -20, -9, -92, -80, -17, -50, -90, -85, -84, -22, -11],
    [-65, -44, -99, -79, -87, -76, -70, -35, -8, -40, -34, -31, -57, -39, -78, -36],
    [57, -40, -36, -26, 28, 11, -58, 19, -70, -54, 48, 44, 41, 63, 88, -84],
    [-84, 86, -6, -45, 13, 23, 88, 44, -90, -33, 87, 26, 62, -91, 7, -71],
    [97, -68, -79, -8, -93, -72, -16, -71, -12, 94, 20, -33, -43, -9, 99, 38],
    [-47, 50, 24, -85, 27, -39, 77, -78, -91, 8, 90, 59, -53, 71, 65, -37],
];

struct Judge {
    nodes: Nodes,
    letter: Option<u32>,
    letters: Vec<u32>,
    ring: Ring,
    /// Value and derivative.
    exact: BTreeMap<usize, Rc<(Fraction, Fraction)>>,
    ranges: Vec<BTreeMap<usize, Option<(Range, Range)>>>,
}

impl Judge {
    fn new(nodes: Nodes, letter: Option<u32>) -> Judge {
        let letters: BTreeSet<u32> = nodes.iter().filter_map(|n| if let Node::Letter(l) = n { Some(*l) } else { None }).chain(letter).collect();
        Judge { nodes, letter, letters: letters.into_iter().collect(), ring: Ring::default(), exact: BTreeMap::new(), ranges: vec![BTreeMap::new(); POINTS.len()] }
    }

    /// Everything in an expression, itself last.
    fn parts_first(&self, i: usize) -> BTreeSet<usize> {
        let (mut found, mut left) = (BTreeSet::new(), vec![i]);
        while let Some(i) = left.pop() {
            if found.insert(i) {
                match &self.nodes[i] {
                    Node::Number(..) | Node::Letter(_) => {}
                    Node::Sum(ps) | Node::Product(ps) => left.extend(ps),
                    Node::Power(p, _) | Node::Function(_, p) => left.push(*p),
                }
            }
        }
        found
    }

    fn exact(&mut self, i: usize) -> Got<Rc<(Fraction, Fraction)>> {
        if !self.exact.contains_key(&i) {
            for p in self.parts_first(i) {
                if !self.exact.contains_key(&p) {
                    let x = self.exact_one(p)?;
                    self.exact.insert(p, Rc::new(x));
                }
            }
        }
        Ok(self.exact[&i].clone())
    }

    fn exact_one(&mut self, i: usize) -> Got<(Fraction, Fraction)> {
        let ring = &mut self.ring;
        Ok(match &self.nodes[i] {
            Node::Number(n, d) => (Fraction::number(n, d), int(0)),
            Node::Letter(l) => (ring.letter(*l)?, int((self.letter == Some(*l)) as i64)),
            Node::Sum(ps) => {
                let mut sum = (int(0), int(0));
                for p in ps {
                    let x = &self.exact[p];
                    sum = (ring.plus(&sum.0, &x.0)?, ring.plus(&sum.1, &x.1)?);
                }
                sum
            }
            Node::Product(ps) => {
                let mut all = (int(1), int(0));
                for p in ps {
                    let x = &self.exact[p];
                    let (a, b) = (ring.times(&all.0, &x.1)?, ring.times(&all.1, &x.0)?);
                    all = (ring.times(&all.0, &x.0)?, ring.plus(&a, &b)?);
                }
                all
            }
            Node::Power(p, n) => {
                let x = &self.exact[p];
                let base = if *n > 0 { x.0.clone() } else { ring.under_one(&x.0)? };
                let mut before = int(1);
                for _ in 1..n.abs() {
                    before = ring.times(&before, &base)?;
                }
                let all = ring.times(&before, &base)?;
                // x^(n - 1), which has one more factor when n is below 0
                let less = if *n > 0 { before } else { ring.times(&all, &base)? };
                let less = ring.times(&less, &int(*n as i64))?;
                (all, ring.times(&less, &x.1)?)
            }
            Node::Function(f, p) => {
                let x = &self.exact[p];
                let (value, by) = match *f {
                    EXP => (ring.function(EXP, &x.0)?.0, ring.function(EXP, &x.0)?.0),
                    LOG => (ring.function(LOG, &x.0)?.0, ring.under_one(&x.0)?),
                    SQRT => {
                        let root = ring.function(SQRT, &x.0)?.0;
                        let twice = ring.times(&root, &int(2))?;
                        (root, ring.under_one(&twice)?)
                    }
                    _ => {
                        let (sin, cos) = ring.function(SIN, &x.0)?;
                        match *f {
                            SIN => (sin, cos),
                            COS => (cos, ring.times(&sin, &int(-1))?),
                            _ => {
                                let under = ring.under_one(&cos)?;
                                (ring.times(&sin, &under)?, ring.times(&under, &under)?)
                            }
                        }
                    }
                };
                (value, ring.times(&by, &x.1)?)
            }
        })
    }

    fn range(&mut self, point: usize, i: usize) -> Option<(Range, Range)> {
        if !self.ranges[point].contains_key(&i) {
            for p in self.parts_first(i) {
                if !self.ranges[point].contains_key(&p) {
                    spend(1000);
                    let r = self.range_one(point, p).filter(|r| r.0.fits() && r.1.fits());
                    self.ranges[point].insert(p, r);
                }
            }
        }
        self.ranges[point][&i]
    }

    fn range_one(&self, point: usize, i: usize) -> Option<(Range, Range)> {
        let (zero, one) = (Range::of(0, 0), Range::of(1, 0));
        let part = |p: &usize| self.ranges[point][p];
        Some(match &self.nodes[i] {
            Node::Number(n, d) => (Range::ratio(n.neg, &n.mag, &d.mag), zero),
            Node::Letter(l) => {
                let place = self.letters.iter().position(|x| x == l)?;
                (Range::of(*POINTS[point].get(place)?, 5), if self.letter == Some(*l) { one } else { zero })
            }
            Node::Sum(ps) => {
                let mut sum = (zero, zero);
                for p in ps {
                    let x = part(p)?;
                    sum = (sum.0.plus(x.0), sum.1.plus(x.1));
                }
                sum
            }
            Node::Product(ps) => {
                let mut all = (one, zero);
                for p in ps {
                    let x = part(p)?;
                    all = (all.0.times(x.0), all.0.times(x.1).plus(all.1.times(x.0)));
                }
                all
            }
            Node::Power(p, n) => {
                let x = part(p)?;
                let base = if *n > 0 { x.0 } else { x.0.under_one()? };
                let before = (1..n.abs()).fold(one, |r, _| r.times(base));
                let all = before.times(base);
                let less = if *n > 0 { before } else { all.times(base) };
                (all, less.times(Range::of(*n as i64, 0)).times(x.1))
            }
            Node::Function(f, p) => {
                let (u, du) = part(p)?;
                let (value, by) = match *f {
                    EXP => (u.exp()?, u.exp()?),
                    LOG => (u.log()?, u.under_one()?),
                    SQRT => (u.sqrt()?, u.sqrt()?.times(Range::of(2, 0)).under_one()?),
                    _ => {
                        let [sin, cos] = u.sin_cos()?;
                        match *f {
                            SIN => (sin, cos),
                            COS => (cos, sin.neg()),
                            _ => {
                                let under = cos.under_one()?;
                                (sin.times(under), under.times(under))
                            }
                        }
                    }
                };
                (value, by.times(du))
            }
        })
    }

    /// Whether g comes out like f's derivative (or like f, if there is no letter).
    fn equal(&mut self, f: usize, g: usize) -> Got<bool> {
        let (x, y) = (self.exact(f)?, self.exact(g)?);
        let left = if self.letter.is_some() { &x.1 } else { &x.0 };
        let minus = self.ring.times(&y.0, &int(-1))?;
        Ok(self.ring.plus(left, &minus)?.is_zero())
    }

    fn judge(&mut self, f: usize, g: usize) -> Verdict {
        let why = match self.equal(f, g).and_then(|same| Ok(if !same { Some(NOT_SHOWN) } else { (!self.ring.denominators_hold()?).then_some(DENOMINATOR) })) {
            Ok(why) => why,
            Err(Stop::TooLarge) => Some(TOO_LARGE),
            Err(Stop::Zero) => Some(DENOMINATOR),
        };
        let mut counted = 0;
        for p in 0..POINTS.len() {
            let (Some(x), Some(y)) = (self.range(p, f), self.range(p, g)) else { continue };
            counted += 1;
            if !(if self.letter.is_some() { x.1 } else { x.0 }).meets(y.0) {
                let at = self.letters.iter().zip(POINTS[p]).map(|(&l, n)| format!("{} = {}", crate::calc::letter_name(l), n as f64 / 32.0));
                let at = at.collect::<Vec<_>>().join(", ");
                return if why.is_none() { Verdict::Disagree(at) } else { Verdict::Wrong(at) };
            }
        }
        match why {
            Some(TOO_LARGE) => Verdict::CannotTell(TOO_LARGE),
            _ if counted == 0 => Verdict::CannotTell(NO_POINT),
            Some(why) => Verdict::CannotTell(why),
            None => Verdict::Proved,
        }
    }
}

fn code(v: Verdict) -> u8 {
    match v {
        Verdict::Proved => V_PASS,
        Verdict::Wrong(_) | Verdict::Disagree(_) => V_WRONG,
        Verdict::CannotTell(_) => V_ERROR_UNCHECKED,
    }
}

/// Whether the formula `d/dz f = g` holds. `None` if the text can't be read as one.
pub fn formula(text: &str) -> Option<Verdict> {
    crate::calc::notation::read(text).ok()?;
    let (nodes, letter, left, right) = read(text)?;
    letter?;
    Some(Judge::new(nodes, letter).judge(left, right?))
}

/// Whether a row is the derivative that the text asks for (of its left side), or equal to its left side if there is no `d/d`.
pub fn answer(text: &str, a: &Arena, v: u32) -> Option<Verdict> {
    crate::calc::notation::read(text).ok()?;
    let (mut nodes, letter, left, _) = read(text)?;
    let v = Rows::default().node(a, v, &mut nodes, 0)?;
    Some(Judge::new(nodes, letter).judge(left, v))
}

/// Both sides of the formula `d/dz f = g` at each point where they are defined.
pub fn in_numbers(text: &str) -> Option<Vec<Option<(Range, Range)>>> {
    crate::calc::notation::read(text).ok()?;
    let (nodes, letter, f, g) = read(text)?;
    let (mut judge, g) = (Judge::new(nodes, letter), g?);
    Some((0..POINTS.len()).map(|p| Some((judge.range(p, f)?.1, judge.range(p, g)?.0))).collect())
}

/// Why some of a trace's derivatives and fixed forms were not proved.
pub fn reasons(a: &Arena, t: &Trace) -> BTreeSet<&'static str> {
    let mut all = row_verdicts(a, t).unwrap_or_default();
    for i in (0..t.kind.len()).filter(|&i| t.kind[i] == K_CALL && t.outs[i][0] != NO_VALUE && (t.ins[i][0] == OP_EXPR_FORM as u32 || t.ins[i][0] == OP_DERIV as u32)) {
        let (mut nodes, mut rows) = (Vec::new(), Rows::default());
        let letter = letter_row(a, t.ins[i][2]).filter(|_| t.ins[i][0] == OP_DERIV as u32);
        if let (Some(f), Some(g)) = (rows.node(a, t.ins[i][1], &mut nodes, 0), rows.node(a, t.outs[i][0], &mut nodes, 0)) {
            all.push(Judge::new(nodes, letter).judge(f, g));
        }
    }
    all.into_iter().filter_map(|v| if let Verdict::CannotTell(why) = v { Some(why) } else { None }).collect()
}

/// One call of `EXPR_FORM` or `DERIV`.
pub(super) fn call(op: u16, args: [u32; 3], result: u32, status: u8, a: &Arena) -> u8 {
    let (mut nodes, mut rows) = (Vec::new(), Rows::default());
    let f = rows.node(a, args[0], &mut nodes, 0);
    let letter = if op == OP_DERIV { letter_row(a, args[1]).map(Some) } else { Some(None) };
    let (Some(f), Some(letter)) = (f, letter) else {
        return if status == ERR_BAD_ARG { V_ERROR_CONFIRMED } else { V_WRONG };
    };
    match status {
        ERR_NONE => match rows.node(a, result, &mut nodes, 0) {
            Some(g) => code(Judge::new(nodes, letter).judge(f, g)),
            None => V_WRONG,
        },
        ERR_DIV_BY_ZERO => match Judge::new(nodes, None).exact(f) {
            Err(Stop::Zero) => V_ERROR_CONFIRMED,
            Err(Stop::TooLarge) => V_ERROR_UNCHECKED,
            Ok(_) => V_WRONG,
        },
        ERR_TOO_LARGE | ERR_STEP_CAP => V_ERROR_UNCHECKED,
        _ => V_WRONG,
    }
}

pub(super) fn rows(a: &Arena, t: &Trace) -> u8 {
    let Some(verdicts) = row_verdicts(a, t) else { return V_WRONG };
    let codes: Vec<u8> = verdicts.into_iter().map(code).collect();
    [V_WRONG, V_ERROR_UNCHECKED].into_iter().find(|v| codes.contains(v)).unwrap_or(V_PASS)
}

/// The rows of `DERIV`: each is a derivative, judged as the answer is, and the last is the answer. `None` if one is out of place.
fn row_verdicts(a: &Arena, t: &Trace) -> Option<Vec<Verdict>> {
    let mut calls: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..t.kind.len() {
        if t.kind[i] == K_CALL && t.ins[i][0] == OP_DERIV as u32 {
            calls.insert(i, Vec::new());
        } else if t.kind[i] == K_DERIVED {
            let Some(steps) = calls.get_mut(&(t.parent[i] as usize)) else { return None };
            steps.push(i);
        }
    }
    let mut verdicts = Vec::new();
    for (call, steps) in calls.into_iter().filter(|c| !c.1.is_empty()) {
        let Some(letter) = letter_row(a, t.ins[call][2]) else { return None };
        let (mut nodes, mut rows, mut pairs) = (Vec::new(), Rows::default(), Vec::new());
        // with all the question's letters, the points are those of the answer
        rows.node(a, t.ins[call][1], &mut nodes, 0)?;
        for &i in &steps {
            let ([f, z, rule], g) = (t.ins[i], t.outs[i][0]);
            let (Some(m), Some(n)) = (rows.node(a, f, &mut nodes, 0), rows.node(a, g, &mut nodes, 0)) else { return None };
            if z != t.ins[call][2] || a.num[f as usize] != rule || matches!(nodes[m], Node::Number(..) | Node::Letter(_)) {
                return None;
            }
            pairs.push((m, n));
        }
        // the last row is for the whole, in the form that the call began with
        let form = (call + 1..t.kind.len()).find(|&i| t.parent[i] as usize == call && t.kind[i] == K_CALL);
        let last = steps[steps.len() - 1];
        let answer = t.outs[call][0];
        if answer != NO_VALUE && (t.outs[last][0] != answer || form.map(|i| t.outs[i][0]) != Some(t.ins[last][0])) {
            return None;
        }
        let mut judge = Judge::new(nodes, Some(letter));
        verdicts.extend(pairs.into_iter().map(|(f, g)| judge.judge(f, g)));
    }
    Some(verdicts)
}
