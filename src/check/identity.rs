//! The check of `math_identity`, worked out again by a different method.
//!
//! The engine expands both sides to polynomials. This checker never expands: it works with values only, at whole-number points, with
//! the checker's own `Big`, and decides by a grid. It shares nothing with `identity.rs` (the engine's route): it has its own reader of
//! the text, its own tree, its own substitution, its own list of divisors and its own printing, and it reads the question's text and
//! the displayed `read` separately.
//!
//! Every node is a pair (N, D) of whole numbers, worked out without dividing: a number n is (n, 1); a variable (value, 1);
//! A + C is (N_A·D_C + N_C·D_A, D_A·D_C); A − C likewise; A·C is (N_A·N_C, D_A·D_C); A/C is (N_A·D_C, D_A·N_C); A^k is (N_A^k, D_A^k).
//! The pair is the numerator and denominator polynomials, evaluated. A polynomial of degree at most d_v in each variable v that is zero
//! on the grid {0, …, d_v} for every v is the zero polynomial; d_v comes from the degree rule over the same pairs.
//!
//! WHAT IS PROVED, and only this:
//! - **equal:** N of left − right is 0 at every grid point, and the witness point is confirmed here (every divisor, in both substituted
//! sides and in every given right side, has N_C and D_C both non-zero at it). No witness, no proof: `(a−a)/(a−a)` against `1` has a
//! zero grid and no witness.
//! - **different:** at the point shown, every divisor has N_C and D_C non-zero, the given values shown are the givens' values there,
//! both sides' values are as shown, and N_L·D_R ≠ N_R·D_L. No grid is needed.
//! - **a divisor zero for every value:** the grid on that divisor's own numerator is all zero.
//!
//! Any disagreement with the engine (the tree from the text and from `read`, the substituted sides, the divisors, the point) is
//! `V_WRONG`. What this checker cannot read, or a grid over the cap, or too much work, is `V_ERROR_UNCHECKED`.

use super::*;

const MAX_VARIABLES: usize = 16;
const MAX_GIVEN: usize = 16;
const MAX_NODES: usize = 5_000;
/// The most points of the grid (to be measured against the binary's 20-second limit).
const MAX_POINTS: u64 = 100_000;
const MAX_POWER: u32 = 64;
const MAX_TOKENS: usize = 20_000;
const MAX_NESTING: usize = 256;
/// Names that are never variables (this checker's own copy of the list).
const RESERVED: [&str; 13] = ["exp", "log", "log2", "sqrt", "sin", "cos", "tan", "lt", "le", "eq", "ge", "gt", "ne"];

/// What the engine says the question is, in the texts the checker reads.
pub struct IdentityQuestion<'a> {
    /// The two sides as the engine read them (decimals already written as fractions in brackets).
    pub left: &'a str,
    pub right: &'a str,
    /// (variable, right side), in the order written.
    pub given: &'a [(String, String)],
    /// The reply's `read`: `(left = right), given (v = e), (w = f)` fully bracketed.
    pub read: &'a str,
    /// The reply's `substituted_left` and `substituted_right`.
    pub substituted: [&'a str; 2],
    /// The reply's `denominators`.
    pub denominators: &'a [String],
}

/// What the engine claims about it.
pub enum IdentityClaim<'a> {
    /// The sides are equal, and this (free variable, value) point is a witness.
    Equal { witness: &'a [(String, i64)] },
    /// The sides differ at this point: the free variables, each given variable's value, and the two sides' values.
    Differs { free: &'a [(String, i64)], given: &'a [(String, String)], left: &'a str, right: &'a str },
    /// The divisor with this number in `denominators` is zero for every value.
    ZeroDivisor { index: usize },
}

/// `V_PASS` for a proved equality or a proved difference; `V_ERROR_CONFIRMED` for a divisor zero for every value; `V_ERROR_UNCHECKED`
/// when this checker cannot settle it; `V_WRONG` when it disagrees with the engine.
pub fn check_identity(q: &IdentityQuestion, claim: &IdentityClaim) -> u8 {
    bounded(|| judge(q, claim))
}

// ------------------------------------------------------------------ reading

type Pair = (Big, Big);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Nd {
    /// Whether the number is negative, and its digits.
    Num(bool, String),
    Var(usize),
    Bin(u8, usize, usize),
    Pow(usize, u32),
}

/// A table in post-order: children before parents, the root last.
#[derive(Clone, Debug)]
struct Tr {
    n: Vec<Nd>,
}

impl Tr {
    fn root(&self) -> usize {
        self.n.len() - 1
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tk {
    Num(bool, String),
    Name(String),
    Op(u8),
    Open,
    Close,
}

fn id_name_ok(name: &str) -> bool {
    name.chars().next().is_some_and(|c| c.is_ascii_lowercase())
        && name.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
        && !RESERVED.contains(&name)
}

fn id_tokens(text: &str) -> Option<Vec<Tk>> {
    let cs: Vec<char> = text.chars().collect();
    let mut out: Vec<Tk> = Vec::new();
    let (mut i, mut operand) = (0usize, true);
    while i < cs.len() {
        if out.len() > MAX_TOKENS {
            return None;
        }
        let c = cs[i];
        if c.is_whitespace() {
            i += 1;
        } else if c.is_ascii_digit() || (c == '-' && operand) {
            if !operand {
                return None;
            }
            let neg = c == '-';
            if neg {
                i += 1;
                if !cs.get(i).is_some_and(|d| d.is_ascii_digit()) {
                    return None;
                }
            }
            let start = i;
            while i < cs.len() && cs[i].is_ascii_digit() {
                i += 1;
            }
            out.push(Tk::Num(neg, cs[start..i].iter().collect()));
            operand = false;
        } else if c == '(' {
            if !operand {
                return None;
            }
            out.push(Tk::Open);
            operand = true;
            i += 1;
        } else if c == ')' {
            if operand {
                return None;
            }
            out.push(Tk::Close);
            operand = false;
            i += 1;
        } else if matches!(c, '+' | '-' | '*' | '/' | '^') {
            if operand {
                return None;
            }
            out.push(Tk::Op(c as u8));
            operand = true;
            i += 1;
        } else if c.is_ascii_lowercase() {
            if !operand {
                return None;
            }
            let start = i;
            while i < cs.len() && (cs[i].is_ascii_lowercase() || cs[i].is_ascii_digit() || cs[i] == '_') {
                i += 1;
            }
            let word: String = cs[start..i].iter().collect();
            if !id_name_ok(&word) {
                return None;
            }
            out.push(Tk::Name(word));
            operand = false;
        } else {
            return None;
        }
    }
    if out.is_empty() || operand {
        None
    } else {
        Some(out)
    }
}

struct IdParser<'a> {
    t: &'a [Tk],
    i: usize,
    depth: usize,
    n: Vec<Nd>,
    names: &'a mut Vec<String>,
}

/// The exponent: a whole number written out, 0 to 64.
fn id_exponent(digits: &str) -> Option<u32> {
    let t = digits.trim_start_matches('0');
    if t.is_empty() {
        return Some(0);
    }
    if t.len() > 2 {
        return None;
    }
    t.parse::<u32>().ok().filter(|k| *k <= MAX_POWER)
}

impl IdParser<'_> {
    fn op_in(&self, ops: &[u8]) -> Option<u8> {
        match self.t.get(self.i) {
            Some(Tk::Op(o)) if ops.contains(o) => Some(*o),
            _ => None,
        }
    }

    fn push(&mut self, x: Nd) -> usize {
        self.n.push(x);
        self.n.len() - 1
    }

    fn sum(&mut self) -> Option<usize> {
        let mut l = self.product()?;
        while let Some(o) = self.op_in(b"+-") {
            self.i += 1;
            let r = self.product()?;
            l = self.push(Nd::Bin(o, l, r));
        }
        Some(l)
    }

    fn product(&mut self) -> Option<usize> {
        let mut l = self.raised()?;
        while let Some(o) = self.op_in(b"*/") {
            self.i += 1;
            let r = self.raised()?;
            l = self.push(Nd::Bin(o, l, r));
        }
        Some(l)
    }

    /// An atom, and `^` with a whole-number literal after it (and nothing more raised after that).
    fn raised(&mut self) -> Option<usize> {
        let b = self.atom()?;
        if self.op_in(b"^").is_none() {
            return Some(b);
        }
        self.i += 1;
        let k = match self.t.get(self.i) {
            Some(Tk::Num(false, d)) => id_exponent(d)?,
            _ => return None,
        };
        self.i += 1;
        if self.op_in(b"^").is_some() {
            return None;
        }
        Some(self.push(Nd::Pow(b, k)))
    }

    fn atom(&mut self) -> Option<usize> {
        let tok = self.t.get(self.i)?.clone();
        self.i += 1;
        match tok {
            Tk::Num(neg, d) => Some(self.push(Nd::Num(neg, d))),
            Tk::Name(s) => {
                let x = match self.names.iter().position(|m| *m == s) {
                    Some(x) => x,
                    None => {
                        self.names.push(s);
                        self.names.len() - 1
                    }
                };
                Some(self.push(Nd::Var(x)))
            }
            Tk::Open => {
                self.depth += 1;
                if self.depth > MAX_NESTING {
                    return None;
                }
                let n = self.sum()?;
                self.depth -= 1;
                if self.t.get(self.i) != Some(&Tk::Close) {
                    return None;
                }
                self.i += 1;
                Some(n)
            }
            _ => None,
        }
    }
}

/// The text as a table; new variable names are added to `names` in order of first appearance.
fn id_parse(text: &str, names: &mut Vec<String>) -> Option<Tr> {
    let toks = id_tokens(text)?;
    let mut p = IdParser { t: &toks, i: 0, depth: 0, n: Vec::new(), names };
    p.sum()?;
    if p.i != toks.len() {
        return None;
    }
    Some(Tr { n: p.n })
}

fn id_intern(names: &mut Vec<String>, name: &str) -> usize {
    match names.iter().position(|m| m == name) {
        Some(x) => x,
        None => {
            names.push(name.to_string());
            names.len() - 1
        }
    }
}

/// Fully bracketed; a negative number is in brackets unless it is the whole expression.
fn id_show(t: &Tr, names: &[String], i: usize) -> String {
    match &t.n[i] {
        Nd::Num(neg, d) => match (*neg, t.n.len() > 1) {
            (true, true) => format!("(-{d})"),
            (true, false) => format!("-{d}"),
            _ => d.clone(),
        },
        Nd::Var(x) => names[*x].clone(),
        Nd::Bin(o, a, b) => format!("({} {} {})", id_show(t, names, *a), *o as char, id_show(t, names, *b)),
        Nd::Pow(a, k) => format!("({} ^ {k})", id_show(t, names, *a)),
    }
}

/// The displayed `read`: `(left = right)`, then `, given ` and the entries `(v = e)` joined by `, `. The texts are not read here.
fn id_split_read(read: &str) -> Option<(String, String, Vec<(String, String)>)> {
    let (first, rest) = match read.split_once(", given ") {
        Some((f, r)) => (f, Some(r)),
        None => (read, None),
    };
    let inner = first.strip_prefix('(')?.strip_suffix(')')?;
    let (l, r) = inner.split_once(" = ")?;
    let mut given: Vec<(String, String)> = Vec::new();
    if let Some(rest) = rest {
        for item in rest.split(", ") {
            let item = item.strip_prefix('(')?.strip_suffix(')')?;
            let (v, e) = item.split_once(" = ")?;
            given.push((v.to_string(), e.to_string()));
        }
    }
    Some((l.to_string(), r.to_string(), given))
}

/// `t` with each `v` replaced by a copy of `r`.
fn id_subst(t: &Tr, v: usize, r: &Tr) -> Tr {
    let mut out: Vec<Nd> = Vec::with_capacity(t.n.len());
    let mut at: Vec<usize> = Vec::with_capacity(t.n.len());
    for x in &t.n {
        match x {
            Nd::Var(y) if *y == v => {
                let base = out.len();
                for m in &r.n {
                    out.push(match m {
                        Nd::Bin(o, a, b) => Nd::Bin(*o, a + base, b + base),
                        Nd::Pow(a, k) => Nd::Pow(a + base, *k),
                        other => other.clone(),
                    });
                }
            }
            Nd::Bin(o, a, b) => out.push(Nd::Bin(*o, at[*a], at[*b])),
            Nd::Pow(a, k) => out.push(Nd::Pow(at[*a], *k)),
            other => out.push(other.clone()),
        }
        at.push(out.len() - 1);
    }
    Tr { n: out }
}

/// The divisors of node `i` (as node numbers) in the order of the text: for A/C, A's, then C, then C's.
fn id_divisors(t: &Tr, i: usize, out: &mut Vec<usize>) {
    match &t.n[i] {
        Nd::Bin(b'/', a, c) => {
            id_divisors(t, *a, out);
            out.push(*c);
            id_divisors(t, *c, out);
        }
        Nd::Bin(_, a, b) => {
            id_divisors(t, *a, out);
            id_divisors(t, *b, out);
        }
        Nd::Pow(a, _) => id_divisors(t, *a, out),
        _ => {}
    }
}

fn id_sizes(t: &Tr) -> Vec<usize> {
    let mut s: Vec<usize> = Vec::with_capacity(t.n.len());
    for x in &t.n {
        let v = match x {
            Nd::Bin(_, a, b) => 1 + s[*a] + s[*b],
            Nd::Pow(a, _) => 1 + s[*a],
            _ => 1,
        };
        s.push(v);
    }
    s
}

// ------------------------------------------------------------------ values and degrees

fn id_big(neg: bool, digits: &str) -> Big {
    let ds: Vec<u8> = digits.bytes().rev().map(|c| c - b'0').collect();
    let b = Big::of_digits(&ds);
    if neg {
        b.neg()
    } else {
        b
    }
}

/// The pairs (N, D) of nodes `lo` to `hi` (a whole subtree, or the whole table), worked out without dividing; index `i - lo`.
/// `env` is the value of each variable. None if a value is past the checker's size, or a variable has no value.
fn id_values(t: &Tr, lo: usize, hi: usize, env: &[Option<Pair>]) -> Option<Vec<Pair>> {
    let mut v: Vec<Pair> = Vec::with_capacity(hi + 1 - lo);
    for i in lo..=hi {
        let p: Pair = match &t.n[i] {
            Nd::Num(neg, d) => (id_big(*neg, d), Big::of_u64(1)),
            Nd::Var(x) => env.get(*x)?.clone()?,
            Nd::Bin(o, a, b) => {
                let (x, y) = (&v[*a - lo], &v[*b - lo]);
                match *o {
                    b'+' => (x.0.mul(&y.1).add(&y.0.mul(&x.1)), x.1.mul(&y.1)),
                    b'-' => (x.0.mul(&y.1).add(&y.0.mul(&x.1).neg()), x.1.mul(&y.1)),
                    b'*' => (x.0.mul(&y.0), x.1.mul(&y.1)),
                    b'/' => (x.0.mul(&y.1), x.1.mul(&y.0)),
                    _ => return None,
                }
            }
            Nd::Pow(a, k) => {
                let x = &v[*a - lo];
                if *k == 0 {
                    (Big::of_u64(1), Big::of_u64(1))
                } else {
                    if x.0.bits().max(x.1.bits()).checked_mul(*k as u64)? > CHECK_MAX_BITS {
                        return None;
                    }
                    (big_pow(&x.0, *k as u64), big_pow(&x.1, *k as u64))
                }
            }
        };
        if p.0.bits().max(p.1.bits()) > CHECK_MAX_BITS {
            return None;
        }
        v.push(p);
    }
    Some(v)
}

/// Whether every division in the table has N_C and D_C non-zero; `vals` is `id_values` for the whole table.
fn id_divisors_ok(t: &Tr, vals: &[Pair]) -> bool {
    t.n.iter().all(|x| match x {
        Nd::Bin(b'/', _, c) => !vals[*c].0.is_zero() && !vals[*c].1.is_zero(),
        _ => true,
    })
}

/// The degree bound of each node in the variable `v`, as the pair (n, d): a number (0, 0); the variable v (1, 0); any other
/// variable (0, 0); sum or difference (max(n_A + d_C, n_C + d_A), d_A + d_C); product (n_A + n_C, d_A + d_C); quotient
/// (n_A + d_C, d_A + n_C); power k (k·n_A, k·d_A). None on overflow.
fn id_degs(t: &Tr, v: usize) -> Option<Vec<(u64, u64)>> {
    let mut out: Vec<(u64, u64)> = Vec::with_capacity(t.n.len());
    for x in &t.n {
        let p: (u64, u64) = match x {
            Nd::Num(..) => (0, 0),
            Nd::Var(y) => ((*y == v) as u64, 0),
            Nd::Bin(o, a, b) => {
                let ((na, da), (nb, db)) = (out[*a], out[*b]);
                match *o {
                    b'+' | b'-' => (na.checked_add(db)?.max(nb.checked_add(da)?), da.checked_add(db)?),
                    b'*' => (na.checked_add(nb)?, da.checked_add(db)?),
                    _ => (na.checked_add(db)?, da.checked_add(nb)?),
                }
            }
            Nd::Pow(a, k) => {
                let (na, da) = out[*a];
                (na.checked_mul(*k as u64)?, da.checked_mul(*k as u64)?)
            }
        };
        out.push(p);
    }
    Some(out)
}

/// Visits each point of the grid {0, …, d} for each listed (variable, d), with `env` filled for those variables; stops at the first
/// `false`. None if the grid has more than `MAX_POINTS` points (counted by checked multiplication), or the count overflows.
fn id_for_grid(vars: &[(usize, u64)], names: usize, mut visit: impl FnMut(&[Option<Pair>]) -> bool) -> Option<bool> {
    let mut total: u64 = 1;
    for (_, d) in vars {
        total = total.checked_mul(d.checked_add(1)?)?;
        if total > MAX_POINTS {
            return None;
        }
    }
    let mut at = vec![0u64; vars.len()];
    let mut env: Vec<Option<Pair>> = vec![None; names];
    loop {
        spend(vars.len() + 1);
        for (k, (x, _)) in vars.iter().enumerate() {
            env[*x] = Some((Big::of_u64(at[k]), Big::of_u64(1)));
        }
        if !visit(&env[..]) {
            return Some(false);
        }
        let mut k = 0;
        loop {
            if k == vars.len() {
                return Some(true);
            }
            if at[k] < vars[k].1 {
                at[k] += 1;
                break;
            }
            at[k] = 0;
            k += 1;
        }
    }
}

/// n/d in lowest terms with the sign on the top, as the tool prints an exact value; None if d is zero.
fn id_text(p: &Pair) -> Option<String> {
    if p.1.is_zero() {
        return None;
    }
    let (n, d) = lowest(p.clone());
    Some(if d == Big::of_u64(1) { n.decimal() } else { format!("{}/{}", n.decimal(), d.decimal()) })
}

// ------------------------------------------------------------------ the question, read twice

/// The question as this checker reads it from its text, and agrees with `read`.
struct Work {
    names: Vec<String>,
    /// the variable of each given entry
    lhs: Vec<usize>,
    /// each given right side, as written
    rhs: Vec<Tr>,
    /// the two sides after substitution
    sides: [Tr; 2],
    /// the free variables, in order of first appearance in the substituted left, the substituted right, then the given right sides
    free: Vec<usize>,
    /// (tree, node) of each divisor in the order of the text; tree 0 is the left side, 1 the right, 2 + j the right side of given j
    divisors: Vec<(usize, usize)>,
}

impl Work {
    fn tree(&self, k: usize) -> &Tr {
        if k < 2 {
            &self.sides[k]
        } else {
            &self.rhs[k - 2]
        }
    }
}

/// Reads the question from its text and from `read`, substitutes, lists the divisors. The error is the verdict to give.
fn prepare(q: &IdentityQuestion) -> Result<Work, u8> {
    let unread = V_ERROR_UNCHECKED;
    if q.given.len() > MAX_GIVEN {
        return Err(unread);
    }
    let mut names: Vec<String> = Vec::new();
    let left = id_parse(q.left, &mut names).ok_or(unread)?;
    let right = id_parse(q.right, &mut names).ok_or(unread)?;
    let (mut lhs, mut rhs): (Vec<usize>, Vec<Tr>) = (Vec::new(), Vec::new());
    for (v, text) in q.given {
        if !id_name_ok(v) {
            return Err(unread);
        }
        lhs.push(id_intern(&mut names, v));
        rhs.push(id_parse(text, &mut names).ok_or(unread)?);
    }
    // the displayed `read` must give the same trees
    let (rl, rr, rg) = id_split_read(q.read).ok_or(unread)?;
    let mut other: Vec<String> = Vec::new();
    let read_left = id_parse(&rl, &mut other).ok_or(unread)?;
    let read_right = id_parse(&rr, &mut other).ok_or(unread)?;
    if rg.len() != q.given.len() {
        return Err(V_WRONG);
    }
    let mut same = id_show(&read_left, &other, read_left.root()) == id_show(&left, &names, left.root())
        && id_show(&read_right, &other, read_right.root()) == id_show(&right, &names, right.root());
    for (j, (v, e)) in rg.iter().enumerate() {
        let tree = id_parse(e, &mut other).ok_or(unread)?;
        same = same && *v == q.given[j].0 && id_show(&tree, &other, tree.root()) == id_show(&rhs[j], &names, rhs[j].root());
    }
    if !same {
        return Err(V_WRONG);
    }
    if names.len() > MAX_VARIABLES {
        return Err(unread);
    }
    // the rules for `given`: each variable once; a right side has no variable of its own or an earlier entry
    for j in 0..lhs.len() {
        if (0..j).any(|k| lhs[k] == lhs[j]) {
            return Err(V_WRONG);
        }
        if (0..=j).any(|k| rhs[j].n.iter().any(|x| *x == Nd::Var(lhs[k]))) {
            return Err(V_WRONG);
        }
    }
    // its own substitution, in the order written
    let mut sides = [left, right];
    for j in 0..lhs.len() {
        for s in sides.iter_mut() {
            let occ = s.n.iter().filter(|x| **x == Nd::Var(lhs[j])).count() as u64;
            let size = (s.n.len() as u64 - occ).saturating_add(occ.saturating_mul(rhs[j].n.len() as u64));
            if size > MAX_NODES as u64 {
                return Err(unread);
            }
            if occ > 0 {
                *s = id_subst(s, lhs[j], &rhs[j]);
            }
        }
    }
    if id_show(&sides[0], &names, sides[0].root()) != q.substituted[0] || id_show(&sides[1], &names, sides[1].root()) != q.substituted[1] {
        return Err(V_WRONG);
    }
    // its own list of divisors
    let mut divisors: Vec<(usize, usize)> = Vec::new();
    let mut listed: Vec<String> = Vec::new();
    let mut free: Vec<usize> = Vec::new();
    for k in 0..2 + rhs.len() {
        let t = if k < 2 { &sides[k] } else { &rhs[k - 2] };
        let mut ids: Vec<usize> = Vec::new();
        id_divisors(t, t.root(), &mut ids);
        for id in ids {
            listed.push(id_show(t, &names, id));
            divisors.push((k, id));
        }
        for x in &t.n {
            if let Nd::Var(v) = x {
                if !lhs.contains(v) && !free.contains(v) {
                    free.push(*v);
                }
            }
        }
    }
    if listed.len() != q.denominators.len() || listed.iter().zip(q.denominators).any(|(a, b)| a != b) {
        return Err(V_WRONG);
    }
    Ok(Work { names, lhs, rhs, sides, free, divisors })
}

/// The values at a point and whether it is a valid one.
struct Pt {
    given: Vec<Pair>,
    l: Pair,
    r: Pair,
}

/// The point, confirmed by this checker's own evaluation: it gives each free variable (and only those) a whole value; every divisor
/// in both substituted sides and in every given right side has N_C and D_C non-zero. None if it is not such a point.
fn id_point(w: &Work, values: &[(String, i64)]) -> Option<Pt> {
    if values.len() != w.free.len() {
        return None;
    }
    let mut env: Vec<Option<Pair>> = vec![None; w.names.len()];
    for x in &w.free {
        let mut found = values.iter().filter(|p| p.0 == w.names[*x]);
        let (_, v) = found.next()?;
        if found.next().is_some() {
            return None;
        }
        env[*x] = Some((Big::of_i64(*v), Big::of_u64(1)));
    }
    // a given variable takes its right side's value, where a later given variable may stand: last entry first
    let mut given: Vec<Pair> = Vec::new();
    for j in (0..w.lhs.len()).rev() {
        let t = &w.rhs[j];
        let vals = id_values(t, 0, t.root(), &env)?;
        if !id_divisors_ok(t, &vals) {
            return None;
        }
        let v = vals.last()?.clone();
        env[w.lhs[j]] = Some(v.clone());
        given.push(v);
    }
    given.reverse();
    let mut ends: Vec<Pair> = Vec::new();
    for t in &w.sides {
        let vals = id_values(t, 0, t.root(), &env)?;
        if !id_divisors_ok(t, &vals) {
            return None;
        }
        ends.push(vals.last()?.clone());
    }
    let r = ends.pop()?;
    let l = ends.pop()?;
    Some(Pt { given, l, r })
}

/// The degree bound in `x` of N of left − right: the first of the pair for the difference, from each side's own pair.
fn id_degree(w: &Work, x: usize) -> Option<u64> {
    let l = id_degs(&w.sides[0], x)?;
    let r = id_degs(&w.sides[1], x)?;
    let (nl, dl) = *l.last()?;
    let (nr, dr) = *r.last()?;
    Some(nl.checked_add(dr)?.max(nr.checked_add(dl)?))
}

fn judge(q: &IdentityQuestion, claim: &IdentityClaim) -> u8 {
    let w = match prepare(q) {
        Ok(w) => w,
        Err(v) => return v,
    };
    match claim {
        IdentityClaim::Equal { witness } => {
            // no witness, no proof
            if id_point(&w, witness).is_none() {
                return V_WRONG;
            }
            let mut vars: Vec<(usize, u64)> = Vec::new();
            for x in &w.free {
                let Some(d) = id_degree(&w, *x) else { return V_ERROR_UNCHECKED };
                vars.push((*x, d));
            }
            // 0 all zero so far, 1 a point where N is not zero, 2 a value too large to work out
            let mut state = 0u8;
            let ran = id_for_grid(&vars, w.names.len(), |env| {
                let l = id_values(&w.sides[0], 0, w.sides[0].root(), env);
                let r = id_values(&w.sides[1], 0, w.sides[1].root(), env);
                let (Some(l), Some(r)) = (l, r) else {
                    state = 2;
                    return false;
                };
                let (Some(l), Some(r)) = (l.last(), r.last()) else {
                    state = 2;
                    return false;
                };
                let n = l.0.mul(&r.1).add(&r.0.mul(&l.1).neg());
                if n.is_zero() {
                    true
                } else {
                    state = 1;
                    false
                }
            });
            match (ran, state) {
                (None, _) => V_ERROR_UNCHECKED,
                (_, 2) => V_ERROR_UNCHECKED,
                (Some(true), 0) => V_PASS,
                _ => V_WRONG,
            }
        }
        IdentityClaim::Differs { free, given, left, right } => {
            let Some(pt) = id_point(&w, free) else { return V_WRONG };
            if given.len() != w.lhs.len() {
                return V_WRONG;
            }
            for (j, (name, value)) in given.iter().enumerate() {
                if *name != w.names[w.lhs[j]] {
                    return V_WRONG;
                }
                match id_text(&pt.given[j]) {
                    Some(t) if t == *value => {}
                    _ => return V_WRONG,
                }
            }
            match (id_text(&pt.l), id_text(&pt.r)) {
                (Some(l), Some(r)) if l == *left && r == *right => {}
                _ => return V_WRONG,
            }
            if pt.l.0.mul(&pt.r.1) != pt.r.0.mul(&pt.l.1) {
                V_PASS
            } else {
                V_WRONG
            }
        }
        IdentityClaim::ZeroDivisor { index } => {
            let Some(&(k, node)) = w.divisors.get(*index) else { return V_WRONG };
            let t = w.tree(k);
            let sizes = id_sizes(t);
            let start = node + 1 - sizes[node];
            let mut vars: Vec<usize> = Vec::new();
            for x in &t.n[start..=node] {
                if let Nd::Var(v) = x {
                    if !vars.contains(v) {
                        vars.push(*v);
                    }
                }
            }
            // the grid on the divisor's own numerator
            let mut grid: Vec<(usize, u64)> = Vec::new();
            for v in vars {
                let Some(d) = id_degs(t, v) else { return V_ERROR_UNCHECKED };
                grid.push((v, d[node].0));
            }
            let mut state = 0u8;
            let ran = id_for_grid(&grid, w.names.len(), |env| match id_values(t, start, node, env) {
                None => {
                    state = 2;
                    false
                }
                Some(vals) => {
                    if vals.last().is_some_and(|p| p.0.is_zero()) {
                        true
                    } else {
                        state = 1;
                        false
                    }
                }
            });
            match (ran, state) {
                (None, _) => V_ERROR_UNCHECKED,
                (_, 2) => V_ERROR_UNCHECKED,
                (Some(true), 0) => V_ERROR_CONFIRMED,
                _ => V_WRONG,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The question as the engine would give it, held so that a claim can be checked and then tampered with.
    struct Case {
        left: String,
        right: String,
        given: Vec<(String, String)>,
        read: String,
        subs: [String; 2],
        dens: Vec<String>,
    }

    impl Case {
        fn new(left: &str, right: &str, given: &[(&str, &str)], read: &str, subs: [&str; 2], dens: &[&str]) -> Case {
            Case {
                left: left.to_string(),
                right: right.to_string(),
                given: given.iter().map(|(v, e)| (v.to_string(), e.to_string())).collect(),
                read: read.to_string(),
                subs: [subs[0].to_string(), subs[1].to_string()],
                dens: dens.iter().map(|d| d.to_string()).collect(),
            }
        }
        fn check(&self, claim: &IdentityClaim) -> u8 {
            let q = IdentityQuestion {
                left: self.left.as_str(),
                right: self.right.as_str(),
                given: &self.given,
                read: self.read.as_str(),
                substituted: [self.subs[0].as_str(), self.subs[1].as_str()],
                denominators: &self.dens,
            };
            check_identity(&q, claim)
        }
        fn with_read(&self, read: &str) -> Case {
            Case { read: read.to_string(), ..self.clone_case() }
        }
        fn with_subs(&self, subs: [&str; 2]) -> Case {
            Case { subs: [subs[0].to_string(), subs[1].to_string()], ..self.clone_case() }
        }
        fn with_dens(&self, dens: &[&str]) -> Case {
            Case { dens: dens.iter().map(|d| d.to_string()).collect(), ..self.clone_case() }
        }
        fn clone_case(&self) -> Case {
            Case {
                left: self.left.clone(),
                right: self.right.clone(),
                given: self.given.clone(),
                read: self.read.clone(),
                subs: self.subs.clone(),
                dens: self.dens.clone(),
            }
        }
    }

    fn point(p: &[(&str, i64)]) -> Vec<(String, i64)> {
        p.iter().map(|(n, v)| (n.to_string(), *v)).collect()
    }

    fn quotient() -> Case {
        Case::new(
            "(x^2-1)/(x-1)",
            "x+1",
            &[],
            "((((x ^ 2) - 1) / (x - 1)) = (x + 1))",
            ["(((x ^ 2) - 1) / (x - 1))", "(x + 1)"],
            &["(x - 1)"],
        )
    }

    fn square() -> Case {
        Case::new("(a+b)^2", "a^2+b^2", &[], "(((a + b) ^ 2) = ((a ^ 2) + (b ^ 2)))", ["((a + b) ^ 2)", "((a ^ 2) + (b ^ 2))"], &[])
    }

    /// Two sides that are the same after `a = b + 1` and `b = c`.
    fn chain() -> Case {
        Case::new(
            "a",
            "c+1",
            &[("a", "b+1"), ("b", "c")],
            "(a = (c + 1)), given (a = (b + 1)), (b = c)",
            ["(c + 1)", "(c + 1)"],
            &[],
        )
    }

    #[test]
    fn a_true_identity_with_a_divisor_is_proved() {
        let c = quotient();
        // x = 1 makes the divisor zero; x = 2 is the first witness
        assert_eq!(c.check(&IdentityClaim::Equal { witness: &point(&[("x", 2)]) }), V_PASS);
        assert_ne!(c.check(&IdentityClaim::Equal { witness: &point(&[("x", 1)]) }), V_PASS);
    }

    #[test]
    fn givens_are_substituted_in_order() {
        let c = chain();
        assert_eq!(c.check(&IdentityClaim::Equal { witness: &point(&[("c", 1)]) }), V_PASS);
        // the same question with the substituted left side wrong
        assert_eq!(c.with_subs(["(b + 1)", "(c + 1)"]).check(&IdentityClaim::Equal { witness: &point(&[("c", 1)]) }), V_WRONG);
    }

    #[test]
    fn a_zero_over_zero_is_not_proved_equal_to_one() {
        let c = Case::new("(a-a)/(a-a)", "1", &[], "(((a - a) / (a - a)) = 1)", ["((a - a) / (a - a))", "1"], &["(a - a)"]);
        // N of left − right is 0 at every grid point, but no witness exists: a is any whole number and the divisor is 0
        for a in 0..4 {
            assert_ne!(c.check(&IdentityClaim::Equal { witness: &point(&[("a", a)]) }), V_PASS);
        }
        assert_ne!(c.check(&IdentityClaim::Equal { witness: &[] }), V_PASS);
        // the error is confirmed from the divisor's own numerator
        assert_eq!(c.check(&IdentityClaim::ZeroDivisor { index: 0 }), V_ERROR_CONFIRMED);
        // a divisor that is not zero everywhere is not confirmed as zero
        assert_ne!(quotient().check(&IdentityClaim::ZeroDivisor { index: 0 }), V_ERROR_CONFIRMED);
    }

    #[test]
    fn a_tampered_question_is_not_proved() {
        let ok = IdentityClaim::Equal { witness: &point(&[("x", 2)]) };
        let c = quotient();
        assert_eq!(c.check(&ok), V_PASS);
        // `read` shows a different question
        assert_eq!(c.with_read("((((x ^ 2) - 1) / (x - 1)) = (x + 2))").check(&ok), V_WRONG);
        // `read` that cannot be read
        assert_ne!(c.with_read("nonsense").check(&ok), V_PASS);
        // `substituted_right` is not the right side
        assert_eq!(c.with_subs(["(((x ^ 2) - 1) / (x - 1))", "(x + 2)"]).check(&ok), V_WRONG);
        // `denominators` is not the list of divisors
        assert_eq!(c.with_dens(&["(x + 1)"]).check(&ok), V_WRONG);
        assert_eq!(c.with_dens(&[]).check(&ok), V_WRONG);
        assert_eq!(c.with_dens(&["(x - 1)", "(x - 1)"]).check(&ok), V_WRONG);
    }

    #[test]
    fn a_difference_is_proved_by_one_point() {
        let c = square();
        let free = point(&[("a", 1), ("b", 1)]);
        let shown = |l: &'static str, r: &'static str| c.check(&IdentityClaim::Differs { free: &free, given: &[], left: l, right: r });
        assert_eq!(shown("4", "2"), V_PASS);
        // a wrong value
        assert_eq!(shown("5", "2"), V_WRONG);
        assert_eq!(shown("4", "3"), V_WRONG);
        // the sides are equal at a = b = 0 (both 0), so that point shows nothing
        let zero = point(&[("a", 0), ("b", 0)]);
        assert_eq!(c.check(&IdentityClaim::Differs { free: &zero, given: &[], left: "0", right: "0" }), V_WRONG);
        // a point that does not give every free variable a value
        let short = point(&[("a", 1)]);
        assert_eq!(c.check(&IdentityClaim::Differs { free: &short, given: &[], left: "1", right: "1" }), V_WRONG);
    }

    #[test]
    fn a_point_where_a_divisor_is_zero_shows_nothing() {
        let c = Case::new(
            "1/(a-b)",
            "2/(a-b)",
            &[],
            "((1 / (a - b)) = (2 / (a - b)))",
            ["(1 / (a - b))", "(2 / (a - b))"],
            &["(a - b)", "(a - b)"],
        );
        // a = b = 1: the divisor is 0, whatever the sides are said to be
        let bad = point(&[("a", 1), ("b", 1)]);
        assert_eq!(c.check(&IdentityClaim::Differs { free: &bad, given: &[], left: "0", right: "0" }), V_WRONG);
        let good = point(&[("a", 2), ("b", 1)]);
        assert_eq!(c.check(&IdentityClaim::Differs { free: &good, given: &[], left: "1", right: "2" }), V_PASS);
    }

    #[test]
    fn the_given_values_shown_must_be_the_givens_values() {
        let c = Case::new(
            "a+c",
            "c+1",
            &[("a", "b+1"), ("b", "c")],
            "((a + c) = (c + 1)), given (a = (b + 1)), (b = c)",
            ["((c + 1) + c)", "(c + 1)"],
            &[],
        );
        let free = point(&[("c", 2)]);
        let given = |a: &'static str, b: &'static str| [("a".to_string(), a.to_string()), ("b".to_string(), b.to_string())];
        let at = |g: &[(String, String)], l: &'static str, r: &'static str| c.check(&IdentityClaim::Differs { free: &free, given: g, left: l, right: r });
        // c = 2, b = 2, a = 3: left is 5, right is 3
        assert_eq!(at(&given("3", "2"), "5", "3"), V_PASS);
        assert_eq!(at(&given("4", "2"), "5", "3"), V_WRONG);
        assert_eq!(at(&given("3", "3"), "5", "3"), V_WRONG);
        assert_eq!(at(&given("3", "2")[..1], "5", "3"), V_WRONG);
    }

    #[test]
    fn the_degree_rule_is_worked_by_hand() {
        let deg = |text: &str, var: &str| {
            let mut names: Vec<String> = Vec::new();
            let t = id_parse(text, &mut names).unwrap();
            let v = names.iter().position(|n| n == var).unwrap();
            *id_degs(&t, v).unwrap().last().unwrap()
        };
        // 1/(1/x): the inner quotient is (0, 1), the outer is (1, 0)
        assert_eq!(deg("1/(1/x)", "x"), (1, 0));
        // (x^2 - 1)/(x - 1): (2, 1)
        assert_eq!(deg("(x^2-1)/(x-1)", "x"), (2, 1));
        // x/(y/(x+1)): in x the inner quotient is (0, 1) and the outer (2, 0); in y the outer is (0, 1)
        assert_eq!(deg("x/(y/(x+1))", "x"), (2, 0));
        assert_eq!(deg("x/(y/(x+1))", "y"), (0, 1));
        // a power: k·n and k·d; a^0 is (0, 0)
        assert_eq!(deg("((x+1)/y)^3", "x"), (3, 0));
        assert_eq!(deg("((x+1)/y)^3", "y"), (0, 3));
        assert_eq!(deg("x^0", "x"), (0, 0));
    }

    #[test]
    fn a_grid_over_the_cap_is_not_checked() {
        // six variables of degree 9 each: 10^6 points
        let side = "(a+b+c+d+e+f)^9";
        let mut names: Vec<String> = Vec::new();
        let t = id_parse(side, &mut names).unwrap();
        let shown = id_show(&t, &names, t.root());
        let c = Case::new(side, side, &[], &format!("({shown} = {shown})"), [shown.as_str(), shown.as_str()], &[]);
        let witness = point(&[("a", 1), ("b", 1), ("c", 1), ("d", 1), ("e", 1), ("f", 1)]);
        assert_eq!(c.check(&IdentityClaim::Equal { witness: &witness }), V_ERROR_UNCHECKED);
        // a false claim of difference needs no grid: the sides are the same, so it is still rejected, as wrong
        let v = c.check(&IdentityClaim::Differs { free: &witness, given: &[], left: "6", right: "6" });
        assert_ne!(v, V_PASS);
    }

    #[test]
    fn the_reader_keeps_to_the_grammar() {
        let mut names: Vec<String> = Vec::new();
        for bad in ["a b", "2a", "A", "exp", "-a", "a^b", "a^65", "a^2^2", "a^-1", "(a", "a)", "a +", "()", "a(b)", "1.5", "a_ b", "_a"] {
            assert!(id_parse(bad, &mut names).is_none(), "{bad}");
        }
        for good in ["a", "a1_b", "(a+b)^64", "a^0", "2*(-3)", "a - -3", "((a))"] {
            assert!(id_parse(good, &mut names).is_some(), "{good}");
        }
    }
}
