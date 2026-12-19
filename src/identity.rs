//! `math_identity`, the engine's route.
//! Two expressions in named variables, with `given` substitutions, are shown equal or different.
//!
//! This module is small and untraced, as `numeric.rs` is. It reads the two sides, applies the `given` entries as substitutions, and
//! expands each side to a pair (numerator, denominator) of sparse polynomials in many variables with whole-number coefficients, with
//! no polynomial division. The sides are equal when the numerator of left - right (N_L·D_R - N_R·D_L) has no terms. A divisor whose
//! numerator or denominator is the zero polynomial is zero for every value; the innermost one is reported. The witness point (every
//! divisor has a value and is not zero there) and the point where the sides differ are found by trying small whole numbers in a fixed
//! order. The univariate polynomials of `poly.rs` and `KIND_RATFN` are not used (the first is one variable, the second is unused). Its big integers are `poly`'s
//! `Nat`, with a sign here.
//!
//! Nothing here sets `proved`: `check/identity.rs` works the answer out again with a different method (a grid), from the question's
//! text and from `read`, and shares no code with this file.

use crate::poly::{nat_add, nat_cmp, nat_divrem, nat_divrem_small, nat_mul, nat_mul_small, nat_sub, nat_u64, Nat};
use crate::stop::go_on;
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// Variables in one question, `given` left sides included.
pub const MAX_VARIABLES: usize = 16;
pub const MAX_GIVEN: usize = 16;
/// Nodes (numbers, variables, operators, powers) in one side after substitution.
pub const MAX_NODES: usize = 5_000;
/// Terms in a polynomial of the expansion.
pub const MAX_TERMS: usize = 100_000;
/// Digits of a coefficient of the expansion (counted in bits: 6,644 bits is a little over 2,000 digits).
pub const MAX_COEFFICIENT_DIGITS: usize = 2_000;
pub const MAX_POWER: u32 = 64;
/// The highest power of one variable in the expansion.
const MAX_DEGREE: u32 = 65_535;
/// Monomial products the expansion may make in all (to be measured against the binary's 20-second limit).
const MAX_WORK: u64 = 20_000_000;
/// Bits of a value at a point, before it is called too large.
const MAX_VALUE_BITS: u64 = 1 << 16;
const MAX_COEFFICIENT_BITS: u64 = 6_644;

/// Never a variable: the function names and the comparison words.
pub const RESERVED: [&str; 13] = ["exp", "log", "log2", "sqrt", "sin", "cos", "tan", "lt", "le", "eq", "ge", "gt", "ne"];

/// A variable is a lower-case letter followed by lower-case letters, digits or `_`, and not a reserved word.
pub fn valid_name(name: &str) -> Result<(), String> {
    let shape = name.chars().next().is_some_and(|c| c.is_ascii_lowercase())
        && name.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
    if !shape {
        return Err(format!("{name:?} is not a variable: write a lower-case letter, then lower-case letters, digits or _"));
    }
    if RESERVED.contains(&name) {
        return Err(format!("{name:?} is reserved (a function or a comparison word), so it cannot be a variable"));
    }
    Ok(())
}

// ------------------------------------------------------------------ the question and the answer

/// The question, with each side and each `given` right side already in `math_eval`'s written form (decimals as fractions in brackets).
pub struct Input<'a> {
    pub left: &'a str,
    pub right: &'a str,
    /// (variable, right side)
    pub given: &'a [(String, String)],
}

/// Why there is no answer at all (nothing was worked out far enough to print).
pub enum Fail {
    /// The question is not one this tool takes; the reason names the fix.
    Refused(String),
    /// Over a limit: the reason, and `read` if it could already be printed.
    NotChecked(String, Option<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Differs {
    /// The free variables' values, in the order of `Solved::free`.
    pub free: Vec<i64>,
    /// The value each given variable takes there: (variable, exact value).
    pub given: Vec<(String, String)>,
    pub left: String,
    pub right: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// The sides are equal; the witness point holds the free variables' values, in the order of `Solved::free`.
    Equal { witness: Vec<i64> },
    Differs(Differs),
    /// The divisor with this number in `Solved::denominators` is zero for every value.
    ZeroDivisor { index: usize },
    NotChecked(String),
}

#[derive(Debug, Clone)]
pub struct Solved {
    /// `((left) = (right)), given (v = e),...` as typed, fully bracketed.
    pub read: String,
    /// The sides after substitution, fully bracketed.
    pub substituted: [String; 2],
    /// Every divisor: in the left side, the right side, then each `given` right side (as written), in the order of the text.
    pub denominators: Vec<String>,
    /// The free variables, in order of first appearance in the substituted left, the substituted right, then the `given` right sides.
    pub free: Vec<String>,
    pub outcome: Outcome,
}

// ------------------------------------------------------------------ whole numbers with a sign

#[derive(Clone, Debug, PartialEq, Eq)]
struct Z {
    neg: bool,
    mag: Nat,
}

impl Z {
    fn zero() -> Z {
        Z { neg: false, mag: Vec::new() }
    }
    fn one() -> Z {
        Z { neg: false, mag: vec![1] }
    }
    fn of_i64(x: i64) -> Z {
        Z { neg: x < 0, mag: nat_u64(x.unsigned_abs()) }
    }
    /// From decimal digits (only digits), most significant first.
    fn of_digits(neg: bool, digits: &str) -> Z {
        let bytes = digits.as_bytes();
        let mut mag: Nat = Vec::new();
        let mut i = 0;
        while i < bytes.len() {
            let end = (i + 9).min(bytes.len());
            let chunk = bytes[i..end].iter().fold(0u32, |a, c| a * 10 + (*c - b'0') as u32);
            mag = nat_add(&nat_mul_small(&mag, 10u32.pow((end - i) as u32)), &nat_u64(chunk as u64));
            i = end;
        }
        Z { neg: neg && !mag.is_empty(), mag }
    }
    fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    fn negate(&self) -> Z {
        Z { neg: !self.neg && !self.mag.is_empty(), mag: self.mag.clone() }
    }
    fn add(&self, o: &Z) -> Z {
        if self.neg == o.neg {
            return Z { neg: self.neg, mag: nat_add(&self.mag, &o.mag) };
        }
        match nat_cmp(&self.mag, &o.mag) {
            Ordering::Equal => Z::zero(),
            Ordering::Greater => Z { neg: self.neg, mag: nat_sub(&self.mag, &o.mag) },
            Ordering::Less => Z { neg: o.neg, mag: nat_sub(&o.mag, &self.mag) },
        }
    }
    fn sub(&self, o: &Z) -> Z {
        self.add(&o.negate())
    }
    fn mul(&self, o: &Z) -> Z {
        let mag = nat_mul(&self.mag, &o.mag);
        Z { neg: self.neg != o.neg && !mag.is_empty(), mag }
    }
    fn bits(&self) -> u64 {
        self.mag.last().map_or(0, |l| self.mag.len() as u64 * 32 - l.leading_zeros() as u64)
    }
    /// self^k; the caller has bounded the size.
    fn pow(&self, mut k: u32) -> Z {
        let (mut r, mut b) = (Z::one(), self.clone());
        while k > 0 {
            if k & 1 == 1 {
                r = r.mul(&b);
            }
            k >>= 1;
            if k > 0 {
                b = b.mul(&b);
            }
        }
        r
    }
    fn decimal(&self) -> String {
        let mut n = self.mag.clone();
        let mut groups: Vec<u32> = Vec::new();
        while !n.is_empty() {
            let (q, r) = nat_divrem_small(&n, 1_000_000_000);
            groups.push(r);
            n = q;
        }
        let Some(first) = groups.pop() else { return "0".to_string() };
        let mut s = format!("{}{first}", if self.neg { "-" } else { "" });
        for g in groups.iter().rev() {
            s += &format!("{g:09}");
        }
        s
    }
}

fn nat_gcd(a: &Nat, b: &Nat) -> Nat {
    let (mut x, mut y) = (a.clone(), b.clone());
    while !y.is_empty() {
        go_on();
        let r = nat_divrem(&x, &y).1;
        x = y;
        y = r;
    }
    x
}

/// n/d in lowest terms with the sign on the top: `n`, or `n/d` as the tool prints exact values. d is not zero.
fn rational(n: &Z, d: &Z) -> String {
    if n.is_zero() {
        return "0".to_string();
    }
    let g = nat_gcd(&n.mag, &d.mag);
    let top = Z { neg: n.neg != d.neg, mag: nat_divrem(&n.mag, &g).0 };
    let bottom = nat_divrem(&d.mag, &g).0;
    if bottom == vec![1u32] {
        top.decimal()
    } else {
        format!("{}/{}", top.decimal(), Z { neg: false, mag: bottom }.decimal())
    }
}

// ------------------------------------------------------------------ reading

#[derive(Clone, Debug, PartialEq, Eq)]
enum Node {
    /// negative?, digits
    Lit(bool, String),
    /// index into the names
    Var(usize),
    Bin(u8, usize, usize),
    Pow(usize, u32),
}

/// A node table in post-order: every node's children come before it, the left subtree before the right, and the root is last.
#[derive(Clone, Debug)]
struct Tree {
    nodes: Vec<Node>,
}

impl Tree {
    fn root(&self) -> usize {
        self.nodes.len() - 1
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Num(bool, String),
    Name(String),
    Op(u8),
    Open,
    Close,
}

const POWER: &str = "a power is written ^ and a whole number from 0 to 64 written out, such as (a+b)^2 or a^0";
const NO_OPERATOR: &str = "two values with nothing between them: write * between them";

fn lex(text: &str) -> Result<Vec<Tok>, String> {
    let cs: Vec<char> = text.chars().collect();
    let (mut out, mut i, mut operand) = (Vec::new(), 0usize, true);
    while i < cs.len() {
        let c = cs[i];
        if c.is_whitespace() {
            i += 1;
        } else if c.is_ascii_digit() || (c == '-' && operand) {
            if !operand {
                return Err(NO_OPERATOR.into());
            }
            let neg = c == '-';
            if neg {
                i += 1;
                if !cs.get(i).is_some_and(|d| d.is_ascii_digit()) {
                    return Err("a minus goes before a number only: write 0 - a for a minus before a variable or a bracket".into());
                }
            }
            let start = i;
            while i < cs.len() && cs[i].is_ascii_digit() {
                i += 1;
            }
            out.push(Tok::Num(neg, cs[start..i].iter().collect()));
            operand = false;
        } else if c == '(' {
            if !operand {
                return Err(NO_OPERATOR.into());
            }
            out.push(Tok::Open);
            i += 1;
        } else if c == ')' {
            if operand {
                return Err("a value is missing before a closing bracket".into());
            }
            out.push(Tok::Close);
            i += 1;
        } else if matches!(c, '+' | '-' | '*' | '/' | '^') {
            if operand {
                return Err("a value is missing before an operator".into());
            }
            out.push(Tok::Op(c as u8));
            operand = true;
            i += 1;
        } else if c.is_ascii_lowercase() {
            if !operand {
                return Err(NO_OPERATOR.into());
            }
            let start = i;
            while i < cs.len() && (cs[i].is_ascii_lowercase() || cs[i].is_ascii_digit() || cs[i] == '_') {
                i += 1;
            }
            let word: String = cs[start..i].iter().collect();
            valid_name(&word)?;
            out.push(Tok::Name(word));
            operand = false;
        } else {
            return Err(format!("cannot read {c:?}: an expression has numbers, lower-case variables, + - * / ^ and round brackets"));
        }
        // a bracket opened wants a value next; one closed has just given one
        if let Some(last) = out.last() {
            match last {
                Tok::Open => operand = true,
                Tok::Close => operand = false,
                _ => {}
            }
        }
    }
    if out.is_empty() || operand {
        return Err("a value is missing".into());
    }
    Ok(out)
}

struct Parser<'a> {
    t: &'a [Tok],
    i: usize,
    depth: usize,
    nodes: Vec<Node>,
    names: &'a mut Vec<String>,
}

const MAX_NESTING: usize = 256;

/// The exponent's value: whole, written out, 0 to 64.
fn exponent(digits: &str) -> Option<u32> {
    let t = digits.trim_start_matches('0');
    if t.is_empty() {
        return Some(0);
    }
    if t.len() > 2 {
        return None;
    }
    t.parse::<u32>().ok().filter(|k| *k <= MAX_POWER)
}

impl Parser<'_> {
    fn op(&self, ops: &[u8]) -> Option<u8> {
        match self.t.get(self.i) {
            Some(Tok::Op(o)) if ops.contains(o) => Some(*o),
            _ => None,
        }
    }

    fn push(&mut self, n: Node) -> usize {
        self.nodes.push(n);
        self.nodes.len() - 1
    }

    fn sum(&mut self) -> Result<usize, String> {
        let mut l = self.product()?;
        while let Some(o) = self.op(b"+-") {
            self.i += 1;
            let r = self.product()?;
            l = self.push(Node::Bin(o, l, r));
        }
        Ok(l)
    }

    fn product(&mut self) -> Result<usize, String> {
        let mut l = self.power()?;
        while let Some(o) = self.op(b"*/") {
            self.i += 1;
            let r = self.power()?;
            l = self.push(Node::Bin(o, l, r));
        }
        Ok(l)
    }

    fn power(&mut self) -> Result<usize, String> {
        let b = self.atom()?;
        if self.op(b"^").is_none() {
            return Ok(b);
        }
        self.i += 1;
        let k = match self.t.get(self.i) {
            Some(Tok::Num(false, d)) => exponent(d),
            _ => None,
        };
        let Some(k) = k else { return Err(POWER.into()) };
        self.i += 1;
        if self.op(b"^").is_some() {
            return Err(POWER.into());
        }
        Ok(self.push(Node::Pow(b, k)))
    }

    fn atom(&mut self) -> Result<usize, String> {
        let Some(tok) = self.t.get(self.i).cloned() else { return Err("a value is missing".into()) };
        self.i += 1;
        match tok {
            Tok::Num(neg, d) => Ok(self.push(Node::Lit(neg, d))),
            Tok::Name(s) => {
                let x = match self.names.iter().position(|n| *n == s) {
                    Some(x) => x,
                    None => {
                        self.names.push(s);
                        self.names.len() - 1
                    }
                };
                Ok(self.push(Node::Var(x)))
            }
            Tok::Open => {
                self.depth += 1;
                if self.depth > MAX_NESTING {
                    return Err("brackets inside brackets go too deep".into());
                }
                let n = self.sum()?;
                self.depth -= 1;
                if self.t.get(self.i) != Some(&Tok::Close) {
                    return Err("a bracket is never closed".into());
                }
                self.i += 1;
                Ok(n)
            }
            _ => Err("a value is missing".into()),
        }
    }
}

/// `text` as a tree. New variable names are added to `names`, in order of first appearance.
fn parse(text: &str, names: &mut Vec<String>) -> Result<Tree, String> {
    let toks = lex(text)?;
    let mut p = Parser { t: &toks, i: 0, depth: 0, nodes: Vec::new(), names };
    p.sum()?;
    if p.i != toks.len() {
        return Err("cannot read the expression: something is left over after it".into());
    }
    Ok(Tree { nodes: p.nodes })
}

fn intern(names: &mut Vec<String>, name: &str) -> usize {
    match names.iter().position(|n| n == name) {
        Some(x) => x,
        None => {
            names.push(name.to_string());
            names.len() - 1
        }
    }
}

/// The node written with every bracket. A negative number is in its own brackets unless it is the whole side.
fn show(t: &Tree, names: &[String], i: usize) -> String {
    match &t.nodes[i] {
        Node::Lit(neg, d) => match (*neg, t.nodes.len() > 1) {
            (true, true) => format!("(-{d})"),
            (true, false) => format!("-{d}"),
            _ => d.clone(),
        },
        Node::Var(x) => names[*x].clone(),
        Node::Bin(o, a, b) => format!("({} {} {})", show(t, names, *a), *o as char, show(t, names, *b)),
        Node::Pow(a, k) => format!("({} ^ {k})", show(t, names, *a)),
    }
}

/// `t` with each `v` replaced by (a copy of) `r`.
fn substitute(t: &Tree, v: usize, r: &Tree) -> Tree {
    let mut out: Vec<Node> = Vec::with_capacity(t.nodes.len());
    let mut at: Vec<usize> = Vec::with_capacity(t.nodes.len());
    for n in &t.nodes {
        match n {
            Node::Var(x) if *x == v => {
                let base = out.len();
                for m in &r.nodes {
                    out.push(match m {
                        Node::Bin(o, a, b) => Node::Bin(*o, a + base, b + base),
                        Node::Pow(a, k) => Node::Pow(a + base, *k),
                        other => other.clone(),
                    });
                }
            }
            Node::Bin(o, a, b) => out.push(Node::Bin(*o, at[*a], at[*b])),
            Node::Pow(a, k) => out.push(Node::Pow(at[*a], *k)),
            other => out.push(other.clone()),
        }
        at.push(out.len() - 1);
    }
    Tree { nodes: out }
}

/// The divisors of the node, as node numbers, in the order of the text: for a/c, a's, then c, then c's.
fn divisors(t: &Tree, i: usize, out: &mut Vec<usize>) {
    match &t.nodes[i] {
        Node::Bin(b'/', a, c) => {
            divisors(t, *a, out);
            out.push(*c);
            divisors(t, *c, out);
        }
        Node::Bin(_, a, b) => {
            divisors(t, *a, out);
            divisors(t, *b, out);
        }
        Node::Pow(a, _) => divisors(t, *a, out),
        _ => {}
    }
}

// ------------------------------------------------------------------ sparse polynomials

type Key = [u32; MAX_VARIABLES];

#[derive(Clone, Default)]
struct Poly(BTreeMap<Key, Z>);

impl Poly {
    fn constant(z: Z) -> Poly {
        let mut m = BTreeMap::new();
        if !z.is_zero() {
            m.insert([0u32; MAX_VARIABLES], z);
        }
        Poly(m)
    }
    fn variable(x: usize) -> Poly {
        let mut k = [0u32; MAX_VARIABLES];
        k[x] = 1;
        let mut m = BTreeMap::new();
        m.insert(k, Z::one());
        Poly(m)
    }
    fn len(&self) -> usize {
        self.0.len()
    }
    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
}

enum Stop {
    /// The divisor with this number is zero for every value.
    Zero(usize),
    Limit(String),
}

fn limit<T>(why: &str) -> Result<T, Stop> {
    Err(Stop::Limit(why.to_string()))
}

struct Budget(u64);

impl Budget {
    fn spend(&mut self, n: u64) -> Result<(), Stop> {
        go_on();
        match self.0.checked_sub(n) {
            Some(left) => {
                self.0 = left;
                Ok(())
            }
            None => limit("the expansion takes too much work"),
        }
    }
}

const BIG_TERM: &str = "a polynomial in the expansion has more than 100,000 terms";
const BIG_COEFFICIENT: &str = "a coefficient in the expansion has more than 2,000 digits";
const BIG_POWER: &str = "a variable is raised to a power over 65,535 in the expansion";

fn mul(a: &Poly, b: &Poly, m: &mut Budget) -> Result<Poly, Stop> {
    m.spend((a.len() as u64).saturating_mul(b.len() as u64))?;
    let mut out: BTreeMap<Key, Z> = BTreeMap::new();
    for (ka, ca) in &a.0 {
        go_on();
        for (kb, cb) in &b.0 {
            let mut k = [0u32; MAX_VARIABLES];
            for i in 0..MAX_VARIABLES {
                let e = ka[i] + kb[i];
                if e > MAX_DEGREE {
                    return limit(BIG_POWER);
                }
                k[i] = e;
            }
            let c = ca.mul(cb);
            let slot = out.entry(k).or_insert_with(Z::zero);
            *slot = slot.add(&c);
            if slot.bits() > MAX_COEFFICIENT_BITS {
                return limit(BIG_COEFFICIENT);
            }
            let zero = slot.is_zero();
            if zero {
                out.remove(&k);
            }
            if out.len() > MAX_TERMS {
                return limit(BIG_TERM);
            }
        }
    }
    Ok(Poly(out))
}

/// a + b, or a - b.
fn add(a: &Poly, b: &Poly, minus: bool, m: &mut Budget) -> Result<Poly, Stop> {
    m.spend((a.len() + b.len()) as u64)?;
    let mut out = a.0.clone();
    for (k, c) in &b.0 {
        let c = if minus { c.negate() } else { c.clone() };
        let slot = out.entry(*k).or_insert_with(Z::zero);
        *slot = slot.add(&c);
        if slot.bits() > MAX_COEFFICIENT_BITS {
            return limit(BIG_COEFFICIENT);
        }
        let zero = slot.is_zero();
        if zero {
            out.remove(k);
        }
    }
    if out.len() > MAX_TERMS {
        return limit(BIG_TERM);
    }
    Ok(Poly(out))
}

fn power(a: &Poly, k: u32, m: &mut Budget) -> Result<Poly, Stop> {
    let mut result = Poly::constant(Z::one());
    let mut base = a.clone();
    let mut e = k;
    while e > 0 {
        if e & 1 == 1 {
            result = mul(&result, &base, m)?;
        }
        e >>= 1;
        if e > 0 {
            base = mul(&base, &base, m)?;
        }
    }
    Ok(result)
}

/// The side as (numerator, denominator), by these rules: a number n is (n, 1); a variable (x, 1); A + C is
/// (N_A·D_C + N_C·D_A, D_A·D_C); A - C likewise; A·C is (N_A·N_C, D_A·D_C); A/C is (N_A·D_C, D_A·N_C); A^k is (N_A^k, D_A^k).
/// A divisor with N_C or D_C zero is `Stop::Zero`, the first met in post-order (the innermost). `ord` numbers the divisor nodes of
/// this tree, and `base` is how many divisors come before it.
fn expand(t: &Tree, ord: &[Option<usize>], base: usize, m: &mut Budget) -> Result<(Poly, Poly), Stop> {
    let mut st: Vec<(Poly, Poly)> = Vec::new();
    for n in &t.nodes {
        match n {
            Node::Lit(neg, d) => st.push((Poly::constant(Z::of_digits(*neg, d)), Poly::constant(Z::one()))),
            Node::Var(x) => st.push((Poly::variable(*x), Poly::constant(Z::one()))),
            Node::Bin(o, _, c) => {
                let (Some(b), Some(a)) = (st.pop(), st.pop()) else { return limit("internal: the expression is not in order") };
                let r = match *o {
                    b'+' | b'-' => {
                        let x = mul(&a.0, &b.1, m)?;
                        let y = mul(&b.0, &a.1, m)?;
                        (add(&x, &y, *o == b'-', m)?, mul(&a.1, &b.1, m)?)
                    }
                    b'*' => (mul(&a.0, &b.0, m)?, mul(&a.1, &b.1, m)?),
                    _ => {
                        if b.0.is_zero() || b.1.is_zero() {
                            return Err(Stop::Zero(base + ord[*c].unwrap_or(0)));
                        }
                        (mul(&a.0, &b.1, m)?, mul(&a.1, &b.0, m)?)
                    }
                };
                st.push(r);
            }
            Node::Pow(_, k) => {
                let Some(a) = st.pop() else { return limit("internal: the expression is not in order") };
                st.push((power(&a.0, *k, m)?, power(&a.1, *k, m)?));
            }
        }
    }
    match st.pop() {
        Some(r) => Ok(r),
        None => limit("internal: the expression is empty"),
    }
}

/// Whether N_L·D_R - N_R·D_L has no terms.
fn cross_zero(l: &(Poly, Poly), r: &(Poly, Poly), m: &mut Budget) -> Result<bool, Stop> {
    let a = mul(&l.0, &r.1, m)?;
    let b = mul(&r.0, &l.1, m)?;
    Ok(add(&a, &b, true, m)?.is_zero())
}

// ------------------------------------------------------------------ points

type Pair = (Z, Z);

/// The side's value at a point as (N, D), worked out without dividing. `Ok(None)` if some divisor has N_C or D_C zero there.
/// `env` holds each variable's value (the free ones whole, the given ones as fractions).
fn value_at(t: &Tree, env: &[Option<Pair>]) -> Result<Option<Pair>, Stop> {
    let mut st: Vec<Pair> = Vec::new();
    for n in &t.nodes {
        go_on();
        match n {
            Node::Lit(neg, d) => st.push((Z::of_digits(*neg, d), Z::one())),
            Node::Var(x) => match env.get(*x).and_then(|v| v.clone()) {
                Some(v) => st.push(v),
                None => return limit("internal: a variable has no value"),
            },
            Node::Bin(o, _, _) => {
                let (Some(b), Some(a)) = (st.pop(), st.pop()) else { return limit("internal: the expression is not in order") };
                let v = match *o {
                    b'+' => (a.0.mul(&b.1).add(&b.0.mul(&a.1)), a.1.mul(&b.1)),
                    b'-' => (a.0.mul(&b.1).sub(&b.0.mul(&a.1)), a.1.mul(&b.1)),
                    b'*' => (a.0.mul(&b.0), a.1.mul(&b.1)),
                    _ => {
                        if b.0.is_zero() || b.1.is_zero() {
                            return Ok(None);
                        }
                        (a.0.mul(&b.1), a.1.mul(&b.0))
                    }
                };
                if v.0.bits() > MAX_VALUE_BITS || v.1.bits() > MAX_VALUE_BITS {
                    return limit("the numbers get too large");
                }
                st.push(v);
            }
            Node::Pow(_, k) => {
                let Some(a) = st.pop() else { return limit("internal: the expression is not in order") };
                if *k == 0 {
                    st.push((Z::one(), Z::one()));
                    continue;
                }
                if a.0.bits().max(a.1.bits()).saturating_mul(*k as u64) > MAX_VALUE_BITS {
                    return limit("the numbers get too large");
                }
                st.push((a.0.pow(*k), a.1.pow(*k)));
            }
        }
    }
    Ok(st.pop())
}

struct Point {
    free: Vec<i64>,
    /// each given variable's value, in the order of the entries
    given: Vec<Pair>,
    l: Pair,
    r: Pair,
}

/// Every free variable 1, then 2, then 3; then the i-th variable (counting from 1) at c + i, for c = 0 to 15.
fn candidates(n: usize) -> Vec<Vec<i64>> {
    let mut out: Vec<Vec<i64>> = (1..=3i64).map(|v| vec![v; n]).collect();
    for c in 0..=15i64 {
        out.push((1..=n as i64).map(|i| c + i).collect());
    }
    out
}

/// The point, if every divisor (in both sides and in every given right side) has a value and is not zero there.
fn at_point(sides: &[Tree; 2], lhs: &[usize], rhs: &[Tree], free: &[usize], names: usize, values: &[i64]) -> Result<Option<Point>, Stop> {
    let mut env: Vec<Option<Pair>> = vec![None; names];
    for (x, v) in free.iter().zip(values) {
        env[*x] = Some((Z::of_i64(*v), Z::one()));
    }
    // a given variable's value is its right side's, where a later given variable may stand: last entry first
    let mut given: Vec<Pair> = Vec::new();
    for j in (0..lhs.len()).rev() {
        let Some(v) = value_at(&rhs[j], &env)? else { return Ok(None) };
        env[lhs[j]] = Some(v.clone());
        given.push(v);
    }
    given.reverse();
    let Some(l) = value_at(&sides[0], &env)? else { return Ok(None) };
    let Some(r) = value_at(&sides[1], &env)? else { return Ok(None) };
    Ok(Some(Point { free: values.to_vec(), given, l, r }))
}

/// The first point in the fixed order that is a witness (`differ` false) or also shows the sides different (`differ` true).
fn find_point(sides: &[Tree; 2], lhs: &[usize], rhs: &[Tree], free: &[usize], names: usize, differ: bool) -> Result<Option<Point>, Stop> {
    for values in candidates(free.len()) {
        if let Some(p) = at_point(sides, lhs, rhs, free, names, &values)? {
            if !differ || p.l.0.mul(&p.r.1) != p.r.0.mul(&p.l.1) {
                return Ok(Some(p));
            }
        }
    }
    Ok(None)
}

// ------------------------------------------------------------------ the question

pub fn solve(q: &Input) -> Result<Solved, Fail> {
    if q.given.len() > MAX_GIVEN {
        return Err(Fail::NotChecked(format!("more than {MAX_GIVEN} given entries"), None));
    }
    let mut names: Vec<String> = Vec::new();
    let left = parse(q.left, &mut names).map_err(|e| Fail::Refused(format!("left side: {e}")))?;
    let right = parse(q.right, &mut names).map_err(|e| Fail::Refused(format!("right side: {e}")))?;
    let (mut lhs, mut rhs): (Vec<usize>, Vec<Tree>) = (Vec::new(), Vec::new());
    for (v, text) in q.given {
        valid_name(v).map_err(Fail::Refused)?;
        lhs.push(intern(&mut names, v));
        rhs.push(parse(text, &mut names).map_err(|e| Fail::Refused(format!("given `{v}`: {e}")))?);
    }
    // `read`: as typed, fully bracketed
    let mut read = format!("({} = {})", show(&left, &names, left.root()), show(&right, &names, right.root()));
    if !rhs.is_empty() {
        let items: Vec<String> = (0..rhs.len()).map(|j| format!("({} = {})", names[lhs[j]], show(&rhs[j], &names, rhs[j].root()))).collect();
        read += &format!(", given {}", items.join(", "));
    }
    if names.len() > MAX_VARIABLES {
        return Err(Fail::NotChecked(format!("more than {MAX_VARIABLES} variables"), Some(read)));
    }
    // the three rules for `given`
    let entry = |j: usize| format!("{} = {}", q.given[j].0.trim(), q.given[j].1.trim());
    for j in 0..lhs.len() {
        if (0..j).any(|k| lhs[k] == lhs[j]) {
            return Err(Fail::Refused(format!("the variable `{}` is the left side of two given entries: give each variable once", names[lhs[j]])));
        }
        let uses = |t: &Tree, v: usize| t.nodes.iter().any(|n| *n == Node::Var(v));
        if let Some(k) = (0..=j).find(|&k| uses(&rhs[j], lhs[k])) {
            let why = if k == j {
                format!("the right side of `{}` contains `{}` itself: a variable cannot be given in terms of itself", entry(j), names[lhs[j]])
            } else if uses(&rhs[k], lhs[j]) {
                format!("`{}` and `{}` depend on each other: a variable cannot be given in terms of itself", entry(k), entry(j))
            } else {
                format!("write `{}` before `{}`", entry(j), entry(k))
            };
            return Err(Fail::Refused(why));
        }
    }
    // substitution, in the order written
    let mut sides = [left, right];
    for j in 0..lhs.len() {
        for s in sides.iter_mut() {
            let occ = s.nodes.iter().filter(|n| **n == Node::Var(lhs[j])).count() as u64;
            let size = (s.nodes.len() as u64 - occ).saturating_add(occ.saturating_mul(rhs[j].nodes.len() as u64));
            if size > MAX_NODES as u64 {
                return Err(Fail::NotChecked(format!("a side has more than {MAX_NODES} nodes after substitution"), Some(read)));
            }
            if occ > 0 {
                *s = substitute(s, lhs[j], &rhs[j]);
            }
        }
    }
    let substituted = [show(&sides[0], &names, sides[0].root()), show(&sides[1], &names, sides[1].root())];
    // the trees in the order of the text: the two sides, then each given right side as written
    let trees: Vec<&Tree> = sides.iter().chain(rhs.iter()).collect();
    let mut denominators: Vec<String> = Vec::new();
    let mut ords: Vec<Vec<Option<usize>>> = Vec::new();
    let mut bases: Vec<usize> = Vec::new();
    for t in &trees {
        let mut ids = Vec::new();
        divisors(t, t.root(), &mut ids);
        let mut ord = vec![None; t.nodes.len()];
        bases.push(denominators.len());
        for (n, id) in ids.iter().enumerate() {
            ord[*id] = Some(n);
            denominators.push(show(t, &names, *id));
        }
        ords.push(ord);
    }
    // the free variables
    let mut free: Vec<usize> = Vec::new();
    for t in &trees {
        for n in &t.nodes {
            if let Node::Var(x) = n {
                if !lhs.contains(x) && !free.contains(x) {
                    free.push(*x);
                }
            }
        }
    }
    let free_names: Vec<String> = free.iter().map(|x| names[*x].clone()).collect();
    let make = |outcome: Outcome| Solved {
        read: read.clone(),
        substituted: substituted.clone(),
        denominators: denominators.clone(),
        free: free_names.clone(),
        outcome,
    };
    // the expansion; a divisor that is zero everywhere ends it
    let mut budget = Budget(MAX_WORK);
    let mut kept: Vec<(Poly, Poly)> = Vec::new();
    for (k, t) in trees.iter().enumerate() {
        match expand(t, &ords[k], bases[k], &mut budget) {
            Ok(p) => {
                if k < 2 {
                    kept.push(p);
                }
            }
            Err(Stop::Zero(index)) => return Ok(make(Outcome::ZeroDivisor { index })),
            Err(Stop::Limit(why)) => return Ok(make(Outcome::NotChecked(why))),
        }
    }
    if kept.len() != 2 {
        return Ok(make(Outcome::NotChecked("internal: a side was not expanded".to_string())));
    }
    let equal = match cross_zero(&kept[0], &kept[1], &mut budget) {
        Ok(b) => b,
        Err(Stop::Limit(why)) => return Ok(make(Outcome::NotChecked(why))),
        Err(Stop::Zero(_)) => return Ok(make(Outcome::NotChecked("internal: a product was divided".to_string()))),
    };
    drop(kept);
    let found = match find_point(&sides, &lhs, &rhs, &free, names.len(), !equal) {
        Ok(f) => f,
        Err(Stop::Limit(why)) => return Ok(make(Outcome::NotChecked(why))),
        Err(Stop::Zero(_)) => return Ok(make(Outcome::NotChecked("internal: a point was divided".to_string()))),
    };
    let Some(p) = found else {
        let why = if equal {
            "no assignment of small whole numbers gives every divisor a value that is not zero"
        } else {
            "no assignment of small whole numbers, with every divisor a value that is not zero, shows the sides different"
        };
        return Ok(make(Outcome::NotChecked(why.to_string())));
    };
    if equal {
        return Ok(make(Outcome::Equal { witness: p.free }));
    }
    let given: Vec<(String, String)> = (0..lhs.len()).map(|j| (names[lhs[j]].clone(), rational(&p.given[j].0, &p.given[j].1))).collect();
    let (left, right) = (rational(&p.l.0, &p.l.1), rational(&p.r.0, &p.r.1));
    Ok(make(Outcome::Differs(Differs { free: p.free, given, left, right })))
}
