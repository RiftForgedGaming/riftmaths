//! Functions inside an expression: the engine's side.
//!
//! The text is read by this module's own parser into a tree. A part with no function call is an exact fraction. A call whose argument is exact
//! is one question to `answer`, which is the single-function engine. Everything else is worked out on `Range`s (192 bits, one pass), and at
//! every call the result is rounded outwards to the published ends (96 bits, one unit further out) and THOSE are carried upward, not the
//! tighter range. Each call leaves one entry in a certificate, in post-order. The checker (`check/numeric/walk.rs`) does not trust it.
//!
//! The engine keeps three rules so that an honest reply is never called a disagreement:
//! an exact fraction becomes a `Range` before it meets a range; the interval rules are those of add, subtract, multiply, divide, exp, log and sqrt, and no sharper ones (no
//! `x - x = 0`, no `x * x` as a square); and nothing is treated as exact unless it is a part with no call, or an exact call.

use super::ranges::Range;
use super::*;
use crate::tools::{ERR_BAD_ARG, ERR_DIV_BY_ZERO};

/// Function calls in one expression.
pub const MAX_CALLS: usize = 64;
/// Brackets inside one another that this parser reads (the tool allows 64, and a decimal adds one).
const MAX_NEST: usize = 70;
/// Bits in the top or bottom of an exact part; the checker reads 65,536.
const CAP_BITS: i64 = 16_384;

// ------------------------------------------------------------------ the certificate

/// What the engine says about one call, in post-order. Not trusted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    /// The published ends of the call's value (for log2, in bits), and for log2 the ends of the same value in nats.
    Ends { lower: End, upper: End, nats: Option<(End, End)> },
    /// The call is exact: its exact value, as `n` or `n/d`.
    Value(String),
}

/// The answer, and the certificate the checker needs to work it out again.
#[derive(Clone, Debug)]
pub struct Solved {
    /// `Answer::Exact` when the whole expression is exact, or `Answer::Within` with the ends as they are (not moved out a unit).
    pub answer: Answer,
    pub certificate: Vec<Entry>,
}

/// Why there is no answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Why {
    /// An exact bad argument or a division by zero: the status (`ERR_BAD_ARG` or `ERR_DIV_BY_ZERO`) that the checker must also find.
    Error(u8, String),
    /// The ranges do not show that an argument or a divisor is good.
    Cannot(String),
    /// Over a limit.
    Limit(String),
}

/// No answer, and the entries of the calls that were worked out before it stopped (the checker needs them to reach the same place).
#[derive(Clone, Debug)]
pub struct Failed {
    pub why: Why,
    pub certificate: Vec<Entry>,
}

// ------------------------------------------------------------------ the tree

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// Digits, with a `-` in front for a negative number.
    Lit(String),
    /// `+ - * /`, left and right child.
    Bin(u8, usize, usize),
    /// The base, and the power as typed (digits).
    Pow(usize, String),
    Call(Function, usize),
}

/// The nodes in post-order: every child comes before its parent, and the root is the last.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree {
    pub nodes: Vec<Node>,
    pub root: usize,
}

fn name(f: Function) -> &'static str {
    match f {
        Function::Exp => "exp",
        Function::Log => "log",
        Function::Log2 => "log2",
        Function::Sqrt => "sqrt",
    }
}

impl Tree {
    pub fn calls(&self) -> usize {
        self.nodes.iter().filter(|n| matches!(n, Node::Call(..))).count()
    }

    /// The expression with every bracket written out, and negative numbers in their own.
    pub fn show(&self) -> String {
        self.show_at(self.root)
    }

    fn show_at(&self, n: usize) -> String {
        match &self.nodes[n] {
            Node::Lit(t) => {
                if t.starts_with('-') && self.nodes.len() > 1 {
                    format!("({t})")
                } else {
                    t.clone()
                }
            }
            Node::Bin(op, a, b) => format!("({} {} {})", self.show_at(*a), *op as char, self.show_at(*b)),
            Node::Pow(a, k) => format!("({} ^ {k})", self.show_at(*a)),
            Node::Call(f, c) => format!("{}({})", name(*f), self.show_at(*c)),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Lit(String),
    Op(u8),
    Open,
    Close,
    Name(Function),
}

fn lex(text: &str) -> Result<Vec<Tok>, String> {
    let cs: Vec<char> = text.chars().collect();
    let (mut out, mut i) = (Vec::new(), 0usize);
    // true where an operand must come next
    let mut operand = true;
    while i < cs.len() {
        let c = cs[i];
        if c.is_whitespace() {
            i += 1;
        } else if c.is_ascii_digit() || (c == '-' && operand) {
            let start = i;
            if c == '-' {
                i += 1;
            }
            if i >= cs.len() || !cs[i].is_ascii_digit() {
                return Err(String::from("a number is missing"));
            }
            while i < cs.len() && cs[i].is_ascii_digit() {
                i += 1;
            }
            out.push(Tok::Lit(cs[start..i].iter().collect()));
            operand = false;
        } else if c.is_ascii_alphabetic() && operand {
            let start = i;
            while i < cs.len() && cs[i].is_ascii_alphanumeric() {
                i += 1;
            }
            let word: String = cs[start..i].iter().collect();
            let f = match word.as_str() {
                "exp" => Function::Exp,
                "log" => Function::Log,
                "log2" => Function::Log2,
                "sqrt" => Function::Sqrt,
                _ => return Err(format!("unknown function {word:?}; there are exp, log, log2 and sqrt")),
            };
            while i < cs.len() && cs[i].is_whitespace() {
                i += 1;
            }
            if cs.get(i) != Some(&'(') {
                return Err(format!("write {word}(...) with a bracket"));
            }
            // the bracket is read next; an operand is still wanted
            out.push(Tok::Name(f));
        } else if c == '(' {
            out.push(Tok::Open);
            operand = true;
            i += 1;
        } else if c == ')' && !operand {
            out.push(Tok::Close);
            i += 1;
        } else if !operand && matches!(c, '+' | '-' | '*' | '/' | '^') {
            out.push(Tok::Op(c as u8));
            operand = true;
            i += 1;
        } else {
            return Err(format!("cannot read {c:?}"));
        }
    }
    if out.is_empty() || operand {
        return Err(String::from("a number is missing"));
    }
    Ok(out)
}

struct Parser {
    t: Vec<Tok>,
    i: usize,
    depth: usize,
    nodes: Vec<Node>,
}

impl Parser {
    fn push(&mut self, n: Node) -> usize {
        self.nodes.push(n);
        self.nodes.len() - 1
    }

    fn op(&self, ops: &[u8]) -> Option<u8> {
        match self.t.get(self.i) {
            Some(Tok::Op(o)) if ops.contains(o) => Some(*o),
            _ => None,
        }
    }

    fn sum(&mut self) -> Result<usize, String> {
        let mut l = self.product()?;
        while let Some(o) = self.op(&[b'+', b'-']) {
            self.i += 1;
            let r = self.product()?;
            l = self.push(Node::Bin(o, l, r));
        }
        Ok(l)
    }

    fn product(&mut self) -> Result<usize, String> {
        let mut l = self.power()?;
        while let Some(o) = self.op(&[b'*', b'/']) {
            self.i += 1;
            let r = self.power()?;
            l = self.push(Node::Bin(o, l, r));
        }
        Ok(l)
    }

    /// `atom ^ digits`. The power must be a whole number written out: `x^(1+1)`, `x^-1` and `x^2^3` are not read.
    fn power(&mut self) -> Result<usize, String> {
        let b = self.atom()?;
        if self.op(&[b'^']).is_none() {
            return Ok(b);
        }
        self.i += 1;
        match self.t.get(self.i) {
            Some(Tok::Lit(d)) if !d.starts_with('-') => {
                let d = d.clone();
                self.i += 1;
                Ok(self.push(Node::Pow(b, d)))
            }
            _ => Err(String::from("a power must be a whole number, written out: write 1.5*1.5 for 1.5^2, and sqrt(2) for 2^(1/2)")),
        }
    }

    fn close(&mut self) -> Result<(), String> {
        if self.t.get(self.i) != Some(&Tok::Close) {
            return Err(String::from("a bracket is never closed"));
        }
        self.i += 1;
        self.depth -= 1;
        Ok(())
    }

    fn open(&mut self) -> Result<(), String> {
        if self.t.get(self.i) != Some(&Tok::Open) {
            return Err(String::from("a function needs a bracket"));
        }
        self.i += 1;
        self.depth += 1;
        if self.depth > MAX_NEST {
            return Err(String::from("more brackets inside one another than this reads"));
        }
        Ok(())
    }

    fn atom(&mut self) -> Result<usize, String> {
        let tok = self.t.get(self.i).cloned().ok_or_else(|| String::from("a number is missing"))?;
        self.i += 1;
        match tok {
            Tok::Lit(s) => Ok(self.push(Node::Lit(s))),
            Tok::Open => {
                self.i -= 1;
                self.open()?;
                let n = self.sum()?;
                self.close()?;
                Ok(n)
            }
            Tok::Name(f) => {
                self.open()?;
                let n = self.sum()?;
                self.close()?;
                Ok(self.push(Node::Call(f, n)))
            }
            _ => Err(String::from("a number is missing")),
        }
    }
}

/// The tree of a rewritten expression (decimals already fractions in brackets).
pub fn parse(text: &str) -> Result<Tree, String> {
    let t = lex(text)?;
    let len = t.len();
    let mut p = Parser { t, i: 0, depth: 0, nodes: Vec::new() };
    let root = p.sum()?;
    if p.i != len {
        return Err(String::from("cannot read the expression"));
    }
    Ok(Tree { nodes: p.nodes, root })
}

// ------------------------------------------------------------------ exact parts

#[derive(Clone)]
enum V {
    Exact(Exact),
    Rng(Range),
}

fn limit(why: &str) -> Why {
    Why::Limit(why.to_string())
}

fn too_large() -> Why {
    limit("the numbers get too large")
}

fn too_big(x: &Exact) -> bool {
    bits(&x.n) > CAP_BITS || bits(&x.d) > CAP_BITS
}

fn times_x(a: &Exact, b: &Exact) -> Exact {
    let n = nat_mul(&a.n, &b.n);
    Exact { neg: a.neg != b.neg && !n.is_empty(), n, d: nat_mul(&a.d, &b.d) }.reduced()
}

/// a over b, for a b that is not 0.
fn over_x(a: &Exact, b: &Exact) -> Exact {
    let n = nat_mul(&a.n, &b.d);
    Exact { neg: a.neg != b.neg && !n.is_empty(), n, d: nat_mul(&a.d, &b.n) }.reduced()
}

fn pow_x(a: &Exact, k: u32) -> Result<Exact, Why> {
    if k == 0 {
        return Ok(Exact { neg: false, n: nat_u64(1), d: nat_u64(1) });
    }
    if bits(&a.n).max(bits(&a.d)) * k as i64 > CAP_BITS {
        return Err(too_large());
    }
    let pw = |x: &Nat| (1..k).fold(x.clone(), |r, _| nat_mul(&r, x));
    Ok(Exact { neg: a.neg && k % 2 == 1, n: pw(&a.n), d: pw(&a.d) })
}

/// The power as typed, 0 to 64.
fn power_of(digits: &str) -> Option<u32> {
    let t = digits.trim_start_matches('0');
    if t.len() > 2 {
        return None;
    }
    let k = if t.is_empty() { 0 } else { t.parse::<u32>().ok()? };
    (k <= 64).then_some(k)
}

fn as_range(v: &V) -> Range {
    match v {
        V::Exact(x) => Range::ratio(x.neg, &x.n, &x.d),
        V::Rng(r) => *r,
    }
}

fn fit(r: Range) -> Result<V, Why> {
    if r.fits() && r.fits_checker() { Ok(V::Rng(r)) } else { Err(too_large()) }
}

fn exact_ok(x: Exact) -> Result<V, Why> {
    if too_big(&x) { Err(too_large()) } else { Ok(V::Exact(x)) }
}

// ------------------------------------------------------------------ the walk

fn binary(op: u8, l: &V, r: &V) -> Result<V, Why> {
    if let (V::Exact(a), V::Exact(b)) = (l, r) {
        return exact_ok(match op {
            b'+' => a.plus(b, false).reduced(),
            // −b + a
            b'-' => b.plus(a, true).reduced(),
            b'*' => times_x(a, b),
            _ => {
                if b.n.is_empty() {
                    return Err(Why::Error(ERR_DIV_BY_ZERO, String::from("division by zero")));
                }
                over_x(a, b)
            }
        });
    }
    if op == b'/' {
        if let V::Exact(b) = r {
            if b.n.is_empty() {
                return Err(Why::Error(ERR_DIV_BY_ZERO, String::from("division by zero")));
            }
        }
    }
    // rule (a): an exact fraction becomes a range first
    let (a, b) = (as_range(l), as_range(r));
    let out = match op {
        b'+' => a.plus(b),
        b'-' => a.plus(b.neg()),
        b'*' => a.times(b),
        _ => a.over(b).ok_or_else(|| Why::Cannot(String::from("the divisor's range contains 0")))?,
    };
    fit(out)
}

fn call(f: Function, arg: &V, cert: &mut Vec<Entry>) -> Result<V, Why> {
    match arg {
        V::Exact(x) => {
            match f {
                Function::Exp if x.beyond(MAX_EXP) => return Err(limit(&format!("exp takes numbers from -{MAX_EXP} to {MAX_EXP}"))),
                Function::Log | Function::Log2 if x.neg || x.n.is_empty() => {
                    return Err(Why::Error(ERR_BAD_ARG, String::from("a logarithm needs a number above 0")));
                }
                Function::Sqrt if x.neg => return Err(Why::Error(ERR_BAD_ARG, String::from("a square root needs a number that is not negative"))),
                _ => {}
            }
            let text = x.clone().text();
            match answer(&Question::Of(f, &text), Inputs::Exact) {
                Ok(Answer::Exact(t)) => {
                    let v = read(&t, 0, (usize::MAX, 0)).map_err(Why::Limit)?;
                    cert.push(Entry::Value(t));
                    Ok(V::Exact(v))
                }
                Ok(Answer::Within(b)) => {
                    let r = Range::of_published(&b.lower, &b.upper);
                    cert.push(Entry::Ends { lower: b.lower, upper: b.upper, nats: b.nats });
                    fit(r)
                }
                Ok(Answer::Infinite(_)) => Err(limit("no value")),
                Err(e) => Err(Why::Limit(e)),
            }
        }
        V::Rng(r) => {
            let r = *r;
            let (out, nats) = match f {
                Function::Exp => {
                    if !r.within(MAX_EXP as u64) {
                        return Err(limit(&format!("exp takes numbers from -{MAX_EXP} to {MAX_EXP}")));
                    }
                    (r.exp().ok_or_else(too_large)?, None)
                }
                Function::Log => (r.log().ok_or_else(|| Why::Cannot(String::from("the argument of log may be 0 or less")))?, None),
                Function::Log2 => {
                    let (bits, nats) = r.log2().ok_or_else(|| Why::Cannot(String::from("the argument of log2 may be 0 or less")))?;
                    (bits, Some(nats))
                }
                Function::Sqrt => (r.sqrt().ok_or_else(|| Why::Cannot(String::from("the argument of sqrt may be below 0, or reach 0")))?, None),
            };
            if !out.fits() || !out.fits_checker() {
                return Err(too_large());
            }
            // rounded outwards to the published ends, and those are what goes upward
            let (lower, upper) = out.published(96);
            let nats = nats.map(|n| n.published(128));
            let carried = Range::of_published(&lower, &upper);
            cert.push(Entry::Ends { lower, upper, nats });
            Ok(V::Rng(carried))
        }
    }
}

fn step(t: &Tree, i: usize, vals: &[V], cert: &mut Vec<Entry>) -> Result<V, Why> {
    go_on();
    match &t.nodes[i] {
        Node::Lit(s) => Ok(V::Exact(read(s, 0, ALONE).map_err(Why::Limit)?)),
        Node::Pow(b, digits) => {
            let k = power_of(digits).ok_or_else(|| limit("a power is a whole number from 0 to 64 in an expression with a function call"))?;
            match &vals[*b] {
                V::Exact(x) => pow_x(x, k).and_then(exact_ok),
                V::Rng(r) => fit(r.pow(k)),
            }
        }
        Node::Bin(op, l, r) => binary(*op, &vals[*l], &vals[*r]),
        Node::Call(f, c) => call(*f, &vals[*c], cert),
    }
}

/// The value of the expression: exact, or between two ends; and the certificate.
pub fn solve(t: &Tree) -> Result<Solved, Failed> {
    if t.calls() > MAX_CALLS {
        return Err(Failed { why: limit(&format!("more than {MAX_CALLS} function calls")), certificate: Vec::new() });
    }
    let mut vals: Vec<V> = Vec::with_capacity(t.nodes.len());
    let mut cert: Vec<Entry> = Vec::new();
    for i in 0..t.nodes.len() {
        match step(t, i, &vals, &mut cert) {
            Ok(v) => vals.push(v),
            Err(why) => return Err(Failed { why, certificate: cert }),
        }
    }
    let answer = match vals.swap_remove(t.root) {
        V::Exact(x) => Answer::Exact(x.text()),
        V::Rng(r) => {
            // the ends as they are: 192 bits keep every one
            let (lower, upper) = r.published(192);
            let shown = [printed(&lower, false), printed(&upper, true)];
            Answer::Within(Bounds { lower, upper, nats: None, shown })
        }
    };
    Ok(Solved { answer, certificate: cert })
}

// ------------------------------------------------------------------ comparing two values (`math_compare`)

/// What the engine finds for a statement about two values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Judged {
    True,
    False,
    Cannot,
}

/// m·2^e.
fn end_exact(e: &End) -> Exact {
    let (n, d) = if e.e >= 0 { (shl(&e.m, e.e as i64), vec![1]) } else { (e.m.clone(), shl(&[1], -(e.e as i64))) };
    Exact { neg: e.neg && !n.is_empty(), n, d }
}

fn order_x(a: &Exact, b: &Exact) -> Ordering {
    // −b + a
    let d = b.plus(a, true);
    if d.n.is_empty() {
        Ordering::Equal
    } else if d.neg {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

fn value_x(t: &str) -> Option<Exact> {
    read(t, 0, (usize::MAX, 0)).ok()
}

/// The lowest and highest the value can be.
fn ends_of(a: &Answer) -> Option<(Exact, Exact)> {
    match a {
        Answer::Exact(t) => {
            let x = value_x(t)?;
            Some((x.clone(), x))
        }
        Answer::Within(b) => Some((end_exact(&b.lower), end_exact(&b.upper))),
        Answer::Infinite(_) => None,
    }
}

/// `left op right` from the two ends of each side, by the table: proved true or false when the ends settle it, otherwise `Cannot`.
/// A side is exact when its two ends are equal. `None` if `op` is not one of the six or a side has no value.
pub fn decide(left: &Answer, op: &str, right: &Answer) -> Option<Judged> {
    use Ordering::{Equal, Greater, Less};
    let ((l1, u1), (l2, u2)) = (ends_of(left)?, ends_of(right)?);
    let (ul, lu) = (order_x(&u1, &l2), order_x(&l1, &u2));
    let same = order_x(&l1, &u1) == Equal && order_x(&l2, &u2) == Equal && order_x(&l1, &l2) == Equal;
    let holds = match op {
        "lt" => if ul == Less { Some(true) } else if lu != Less { Some(false) } else { None },
        "le" => if ul != Greater { Some(true) } else if lu == Greater { Some(false) } else { None },
        "gt" => if lu == Greater { Some(true) } else if ul != Greater { Some(false) } else { None },
        "ge" => if lu != Less { Some(true) } else if ul == Less { Some(false) } else { None },
        "ne" => if ul == Less || lu == Greater { Some(true) } else if same { Some(false) } else { None },
        "eq" => if same { Some(true) } else if ul == Less || lu == Greater { Some(false) } else { None },
        _ => return None,
    };
    Some(match holds {
        Some(true) => Judged::True,
        Some(false) => Judged::False,
        None => Judged::Cannot,
    })
}

/// left − right.
#[derive(Clone, Debug)]
pub enum Diff {
    /// Both sides are exact: the exact difference, as `n` or `n/d`.
    Exact(String),
    /// At least one side is a range: the ends of the difference, as they are.
    Within(Bounds),
}

pub fn difference(left: &Answer, right: &Answer) -> Option<Diff> {
    if let (Answer::Exact(a), Answer::Exact(b)) = (left, right) {
        let (a, b) = (value_x(a)?, value_x(b)?);
        // −b + a
        return Some(Diff::Exact(b.plus(&a, true).text()));
    }
    let range = |a: &Answer| -> Option<Range> {
        match a {
            Answer::Exact(t) => {
                let x = value_x(t)?;
                Some(Range::ratio(x.neg, &x.n, &x.d))
            }
            Answer::Within(b) => Some(Range::of_published(&b.lower, &b.upper)),
            Answer::Infinite(_) => None,
        }
    };
    let (a, b) = (range(left)?, range(right)?);
    let d = a.plus(b.neg());
    if !d.fits() || !d.fits_checker() {
        return None;
    }
    let (lower, upper) = d.published(192);
    let shown = [printed(&lower, false), printed(&upper, true)];
    Some(Diff::Within(Bounds { lower, upper, nats: None, shown }))
}

/// A side's value as two printed ends (the same text twice when it is exact).
pub fn shown(a: &Answer) -> [String; 2] {
    match a {
        Answer::Exact(t) => [t.clone(), t.clone()],
        Answer::Within(b) => b.shown.clone(),
        Answer::Infinite(_) => [String::from("infinity"), String::from("infinity")],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn solved(text: &str) -> Solved {
        solve(&parse(text).unwrap()).unwrap()
    }

    #[test]
    fn the_tree_is_written_back_fully_bracketed() {
        let t = parse("2/(exp(1)*log(2))").unwrap();
        assert_eq!(t.show(), "(2 / (exp(1) * log(2)))");
        assert_eq!(t.calls(), 2);
        assert_eq!(parse("(-2)^2+exp(0)").unwrap().show(), "(((-2) ^ 2) + exp(0))");
    }

    #[test]
    fn powers_must_be_written_out() {
        for text in ["2^(1/2)+exp(0)", "2^-1+exp(0)", "2^2^3+exp(0)", "exp(1)^exp(0)"] {
            assert!(parse(text).is_err(), "{text}");
        }
    }

    #[test]
    fn exact_calls_stay_exact() {
        for (text, want) in [("exp(0)", "1"), ("log(1)", "0"), ("log2(8)", "3"), ("sqrt(4)+1", "3"), ("(1/2)^2+exp(0)", "5/4")] {
            match solved(text).answer {
                Answer::Exact(t) => assert_eq!(t, want, "{text}"),
                a => panic!("{text}: {a:?}"),
            }
        }
    }

    #[test]
    fn every_call_leaves_one_entry_in_post_order() {
        let s = solved("exp(0)+log(2)+sqrt(4)");
        assert_eq!(s.certificate.len(), 3);
        assert!(matches!(s.certificate[0], Entry::Value(_)));
        assert!(matches!(s.certificate[1], Entry::Ends { .. }));
        assert!(matches!(s.certificate[2], Entry::Value(_)));
    }

    #[test]
    fn a_power_of_zero_is_a_range_of_one_for_a_range() {
        match solved("exp(1)^0").answer {
            Answer::Within(b) => assert_eq!((b.shown[0].as_str(), b.shown[1].as_str()), ("1", "1")),
            a => panic!("{a:?}"),
        }
    }

    #[test]
    fn a_divisor_that_may_be_zero_is_cannot_tell_and_an_exact_one_is_an_error() {
        let f = solve(&parse("1/(exp(1)-exp(1))").unwrap()).unwrap_err();
        assert!(matches!(f.why, Why::Cannot(_)));
        let f = solve(&parse("1/(exp(0)-1)").unwrap()).unwrap_err();
        assert!(matches!(f.why, Why::Error(ERR_DIV_BY_ZERO, _)));
        assert_eq!(f.certificate.len(), 1);
    }

    #[test]
    fn the_table_of_section_4() {
        let x = |t: &str| Answer::Exact(t.to_string());
        assert_eq!(decide(&x("1"), "lt", &x("2")), Some(Judged::True));
        assert_eq!(decide(&x("2"), "lt", &x("2")), Some(Judged::False));
        assert_eq!(decide(&x("2"), "le", &x("2")), Some(Judged::True));
        assert_eq!(decide(&x("2"), "eq", &x("2")), Some(Judged::True));
        assert_eq!(decide(&x("2"), "ne", &x("2")), Some(Judged::False));
        let e = solved("exp(1)").answer;
        assert_eq!(decide(&e, "eq", &e), Some(Judged::Cannot));
        assert_eq!(decide(&e, "lt", &x("3")), Some(Judged::True));
        assert_eq!(decide(&e, "gt", &x("3")), Some(Judged::False));
        assert_eq!(decide(&e, "bad", &x("3")), None);
    }
}
