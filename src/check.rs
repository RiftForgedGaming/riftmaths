//! The checker. It works each answer out again by a different method: it reads the arena's
//! columns directly and has its own digit reading, comparison and arithmetic. It shares only the data types and constants of the
//! engine (`value`, `trace`, `tools`, the matrix constants, `PolyRun`, the question, answer and `Range` types of `numeric`,
//! and the time-limit flag `stop`). Two methods:
//! - exact big integers (`Big`): every integer, fraction and expression answer, and every matrix identity, at any size;
//! - residues mod enough primes that agreement is a proof: ranks, determinants and the polynomial identities. Where the
//! 64-prime budget is not enough, the pass is labelled `V_RESIDUE_CHECKED`, never `V_PASS`.
//!
//! Its own work is bounded (`MAX_WORK`): past that a verdict is `V_ERROR_UNCHECKED`.

use std::cell::Cell;
use std::cmp::Ordering;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};

use crate::matrix::{MAT_MAX_DIM, SOLVE_INFINITE, SOLVE_NONE, SOLVE_UNIQUE};
use crate::tools::*;
use crate::trace::*;
use crate::value::{Arena, KIND_INT, KIND_LIST, KIND_MAT, KIND_POLY, KIND_RAT};

pub mod calc;
mod compare;
mod eigen;
mod identity;
mod numeric;
mod poly_text;
mod realroots;
pub use compare::{check_nearest, Judge};
pub use identity::{check_identity, IdentityClaim, IdentityQuestion};
pub use numeric::{check_all, check_compare_calls, check_expr_calls, check_expr_calls_error, check_numeric, CmpSide};
pub use poly_text::check_poly_text;

pub const PRIMES: [u64; 3] = [(1u64 << 61) - 1, 1_000_000_007, 998_244_353];

/// Verdicts.
pub const V_PASS: u8 = 0;
/// The engine returned an error and the checker agrees it must.
pub const V_ERROR_CONFIRMED: u8 = 1;
/// `TooLarge` where no argument is bad: the checker cannot recompute what was refused.
pub const V_ERROR_UNCHECKED: u8 = 2;
pub const V_WRONG: u8 = 3;
/// Every prime the checker could use agrees, but their product does not reach the height
/// bound, so the pass is a residue check, not a proof. Reported apart from `V_PASS` (proved) and from
/// `V_ERROR_UNCHECKED`.
pub const V_RESIDUE_CHECKED: u8 = 4;
/// "Divisor-checked": a nested `POLY_GCD` row shows only that h is a monic
/// divisor of its first argument (h canonical, monic, f = h·u); "common" and "greatest" are not in the row. Such a row is
/// never counted as proved: it is reported under this label, apart from `V_PASS` and `V_RESIDUE_CHECKED`. The rule that goes
/// with it: an opcode may nest `POLY_GCD` only if its own certificate covers its result (as `POLY_SQFREE`'s does), so the
/// outer verdict never rests on a divisor-checked row.
pub const V_DIVISOR_CHECKED: u8 = 5;

// ------------------------------------------------------------------ the bound on the checker's own work

/// The most work one call, expression or trace may cost the checker, in steps of very roughly a nanosecond. They are counted, not
/// timed, so a verdict never depends on the machine. The most an engine run has needed is 200,000,000 (a trace of 8M rows).
const MAX_WORK: u64 = 4_000_000_000;

thread_local! {
    /// What is left of it; `u64::MAX` when nothing is being judged.
    static WORK: Cell<u64> = const { Cell::new(u64::MAX) };
}

// `spend` stops the checker by unwinding, so a build that aborts on a panic would end the program instead.
#[cfg(not(panic = "unwind"))]
compile_error!("riftmaths's checker needs panic = \"unwind\"");

struct OverWork;

/// Every loop whose length depends on the size of the numbers, matrices or trace says what it is about to do.
fn spend(n: usize) {
    crate::stop::go_on();
    let left = WORK.get();
    if left == u64::MAX {
        return;
    }
    match left.checked_sub(n as u64) {
        Some(left) => WORK.set(left),
        // unwinds quietly to `bounded`; it is not a panic
        None => resume_unwind(Box::new(OverWork)),
    }
}

/// `judge`'s verdict, or `V_ERROR_UNCHECKED` if it needs more than `MAX_WORK`. Inside another `bounded`, the outer limit holds.
fn bounded(judge: impl FnOnce() -> u8) -> u8 {
    if WORK.get() != u64::MAX {
        return judge();
    }
    numeric::KEPT.take();
    WORK.set(MAX_WORK);
    let v = catch_unwind(AssertUnwindSafe(judge));
    WORK.set(u64::MAX);
    v.unwrap_or_else(|e| if e.is::<OverWork>() { V_ERROR_UNCHECKED } else { resume_unwind(e) })
}

fn is_int(a: &Arena, v: u32) -> bool {
    (v as usize) < a.kind.len() && a.kind[v as usize] == KIND_INT
}

fn ds(a: &Arena, v: u32) -> &[u8] {
    // only an integer row has digits; a matrix or polynomial row's `off` and `len` index the cell table
    if a.kind[v as usize] != KIND_INT {
        return &[];
    }
    let o = a.off[v as usize] as usize;
    spend(a.len[v as usize] as usize / 8 + 1);
    a.digits.get(o..o + a.len[v as usize] as usize).unwrap_or(&[])
}

/// Normal form: no high zero digit, every digit 0-9, sign 0 exactly when there are no digits.
fn normal(a: &Arena, v: u32) -> bool {
    let d = ds(a, v);
    let s = a.sign[v as usize];
    d.iter().all(|&x| x < 10) && d.last() != Some(&0) && ((s == 0) == d.is_empty()) && (-1..=1).contains(&s)
}

/// Residue of an integer row mod p.
pub fn residue(a: &Arena, v: u32, p: u64) -> u64 {
    let mut r: u64 = 0;
    spend(8 * ds(a, v).len());
    for &d in ds(a, v).iter().rev() {
        r = ((r as u128 * 10 + d as u128) % p as u128) as u64;
    }
    if a.sign[v as usize] < 0 && r != 0 {
        p - r
    } else {
        r
    }
}

fn mm(x: u64, y: u64, p: u64) -> u64 {
    ((x as u128 * y as u128) % p as u128) as u64
}

fn ad(x: u64, y: u64, p: u64) -> u64 {
    ((x as u128 + y as u128) % p as u128) as u64
}

fn sb(x: u64, y: u64, p: u64) -> u64 {
    ad(x, p - y % p, p)
}

fn pw(mut b: u64, mut e: u64, p: u64) -> u64 {
    let mut r = 1 % p;
    b %= p;
    while e > 0 {
        if e & 1 == 1 {
            r = mm(r, b, p);
        }
        b = mm(b, b, p);
        e >>= 1;
    }
    r
}

fn as_i128(a: &Arena, v: u32) -> Option<i128> {
    let d = ds(a, v);
    if d.len() > 38 {
        return None;
    }
    let mut m: i128 = 0;
    for &x in d.iter().rev() {
        m = m * 10 + x as i128;
    }
    Some(if a.sign[v as usize] < 0 { -m } else { m })
}

fn cmp_size(x: &[u8], y: &[u8]) -> Ordering {
    match x.len().cmp(&y.len()) {
        Ordering::Equal => x.iter().rev().cmp(y.iter().rev()),
        o => o,
    }
}

/// (numerator, denominator) rows of a rational-slot argument; an integer stands for n/1.
fn frac(a: &Arena, v: u32) -> (u32, Option<u32>) {
    if a.kind[v as usize] == KIND_RAT {
        (a.num[v as usize], Some(a.den[v as usize]))
    } else {
        (v, None)
    }
}

/// The same two parts as exact integers.
fn parts(a: &Arena, v: u32) -> (Big, Big) {
    let (n, d) = frac(a, v);
    (Big::of_int(a, n), d.map_or(Big::of_u64(1), |d| Big::of_int(a, d)))
}

/// `+ - * /` on fractions, exactly, not reduced.
fn frac_op(op: u8, (n, d): &(Big, Big), (m, e): &(Big, Big)) -> (Big, Big) {
    match op {
        b'+' => (n.mul(e).add(&m.mul(d)), d.mul(e)),
        b'-' => (n.mul(e).add(&m.mul(d).neg()), d.mul(e)),
        b'*' => (n.mul(m), d.mul(e)),
        _ => (n.mul(e), d.mul(m)),
    }
}

/// b^e by repeated squaring; the caller bounds the size.
fn big_pow(b: &Big, mut e: u64) -> Big {
    let (mut r, mut b) = (Big::of_u64(1), b.clone());
    while e > 0 {
        if e & 1 == 1 {
            r = r.mul(&b);
        }
        e >>= 1;
        if e > 0 {
            b = b.mul(&b);
        }
    }
    r
}

/// The checker's own argument check, in this order: a bad argument first, then a zero divisor.
fn arg_problem(op: u16, args: [u32; 3], a: &Arena) -> Option<u8> {
    let tool = TOOLS.get(op as usize)?;
    if op == OP_NONE {
        return Some(ERR_BAD_ARG);
    }
    if is_matrix_op(op) {
        return mat_problem(op, args, a);
    }
    if is_poly_op(op) {
        return poly_problem(op, args, a);
    }
    // each argument must be a well-formed number (a rational slot also takes an integer, never a matrix or a polynomial)
    if !(0..tool.arity as usize).all(|i| mcell_ok(a, args[i]) && (tool.arg_kinds[i] != KIND_INT || is_int(a, args[i]))) {
        return Some(ERR_BAD_ARG);
    }
    let zero = |v: u32| ds(a, frac(a, v).0).is_empty();
    match op {
        OP_POW if a.sign[args[1] as usize] < 0 => Some(ERR_BAD_ARG),
        OP_DIVMOD | OP_RAT_REDUCE | OP_RAT_DIV if zero(args[1]) => Some(ERR_DIV_BY_ZERO),
        _ => None,
    }
}

/// Checks one call's outcome against its arguments. Returns a verdict. An `EVAL_EXPR` call is unchecked: its text is not in the
/// arena, so use `check_expr`.
pub fn check_call(op: u16, args: [u32; 3], result: u32, aux: [u32; 4], status: u8, a: &Arena) -> u8 {
    if op == OP_EVAL_EXPR {
        return V_ERROR_UNCHECKED;
    }
    bounded(|| {
        spend(100);
        judge_call(op, args, result, aux, status, a)
    })
}

fn judge_call(op: u16, args: [u32; 3], result: u32, aux: [u32; 4], status: u8, a: &Arena) -> u8 {
    let Some(_) = TOOLS.get(op as usize) else {
        return if status == ERR_BAD_ARG { V_ERROR_CONFIRMED } else { V_WRONG };
    };
    if is_calc_op(op) {
        return calc::call(op, args, result, status, a);
    }
    let problem = arg_problem(op, args, a);
    // The checker restates the caps, so a polynomial call refused as too large while its
    // arguments are under every cap is a wrong refusal, not an unchecked one. The assumptions:
    // - the call ran with the default limits (`limits_for`); the checker cannot see them, so a call made under smaller
    // custom limits and legitimately refused would be judged wrong here;
    // - no argument under a cap reaches the step cap. That rests on the measured worst case of 20 seeded draws per
    // cell (at or under 1M rows against the 4M step cap), not on a proved bound. Because a step stop has
    // its own status (`ERR_STEP_CAP`, always unchecked), this assumption no longer decides a verdict.
    // - within 20 digits and under the caps no value can pass `max_digits` before 4M rows (a 10,000-digit value
    // needs a product costing far more), so a TooLarge there is a wrong refusal.
    if is_poly_op(op) && status == ERR_TOO_LARGE && problem.is_none() && !poly_over_cap(op, args, a) {
        return V_WRONG;
    }
    if op == OP_POLY_EXQUO && status == ERR_BAD_ARG && problem.is_none() {
        return exquo_refusal(args, a);
    }
    if status != ERR_NONE {
        return match (problem, status) {
            (Some(p), s) if p == s => V_ERROR_CONFIRMED,
            // a singular matrix refused as too large before the zero pivot was reached: the checker
            // cannot recompute what was refused
            (Some(ERR_DIV_BY_ZERO), ERR_TOO_LARGE) if is_matrix_op(op) => V_ERROR_UNCHECKED,
            // the same for a number that isn't an eigenvalue, where the arguments have the right shape
            (Some(ERR_BAD_ARG), ERR_TOO_LARGE | ERR_STEP_CAP) if op == OP_MAT_EIGVECS && eigen_matrix(args, a).is_some() => V_ERROR_UNCHECKED,
            (None, ERR_BAD_ARG) if op == OP_MAT_EIGVECS && eigen_matrix(args, a).is_some_and(|m| eigen::no_eigenvalue(a, &m, args[1]).is_none()) => V_ERROR_UNCHECKED,
            (None, ERR_TOO_LARGE) => V_ERROR_UNCHECKED,
            // a call stopped by the step cap cannot be recomputed. A singular matrix found only during
            // elimination is the same case; any other bad argument the checker sees up front stays wrong.
            (None, ERR_STEP_CAP) => V_ERROR_UNCHECKED,
            (Some(ERR_DIV_BY_ZERO), ERR_STEP_CAP) if is_matrix_op(op) => V_ERROR_UNCHECKED,
            // a refused inverse where no prime is live to judge singularity by
            (None, ERR_DIV_BY_ZERO) if op == OP_INV && inv_undecidable(args, a) => V_ERROR_UNCHECKED,
            _ => V_WRONG,
        };
    }
    if problem.is_some() {
        return V_WRONG;
    }
    if is_poly_op(op) {
        return check_poly(op, args, result, aux, a);
    }
    if is_matrix_op(op) {
        return check_matrix(op, args, result, aux, a);
    }
    if check_ok(op, args, result, aux, a) {
        V_PASS
    } else {
        V_WRONG
    }
}

/// An integer or fraction answer, checked exactly at every size, not modulo `PRIMES`.
fn check_ok(op: u16, args: [u32; 3], res: u32, aux: [u32; 4], a: &Arena) -> bool {
    let (x, y) = (args[0], args[1]);
    let n = a.kind.len() as u32;
    let int_ok = |v: u32| v < n && is_int(a, v) && normal(a, v);
    let big = |v: u32| Big::of_int(a, v);
    match op {
        OP_ADD => int_ok(res) && big(x).add(&big(y)) == big(res),
        OP_SUB => int_ok(res) && big(x).add(&big(y).neg()) == big(res),
        OP_MUL => int_ok(res) && big(x).mul(&big(y)) == big(res),
        OP_DIVMOD => {
            let (q, r) = (res, aux[0]);
            int_ok(q)
                && int_ok(r)
                && a.sign[r as usize] >= 0
                && cmp_size(ds(a, r), ds(a, y)) == Ordering::Less
                && big(q).mul(&big(y)).add(&big(r)) == big(x)
        }
        OP_GCD => {
            let g = res;
            if !int_ok(g) || !aux.iter().all(|&v| int_ok(v)) || a.sign[g as usize] < 0 {
                return false;
            }
            if ds(a, x).is_empty() && ds(a, y).is_empty() {
                return ds(a, g).is_empty();
            }
            // g divides both, and s·(x/g) + t·(y/g) = 1 makes it the greatest
            let [cx, cy, s, t] = aux.map(big);
            big(g).mul(&cx) == big(x) && big(g).mul(&cy) == big(y) && s.mul(&cx).add(&t.mul(&cy)) == Big::of_u64(1)
        }
        OP_POW => {
            if !int_ok(res) {
                return false;
            }
            let (b, e, want) = (big(x), ds(a, y), big(res));
            if b.bits() <= 1 {
                // 0, 1 or -1
                let odd = e.first().map_or(false, |d| d % 2 == 1);
                return want == if e.is_empty() { Big::of_u64(1) } else if b.neg && !odd { b.neg() } else { b };
            }
            if e.len() > 19 {
                return false;
            }
            // the length first: |b|^e has at least e·(bits(b) − 1) + 1 bits, so the product stays below twice the answer's length
            let e = e.iter().rev().fold(0u64, |acc, &d| acc * 10 + d as u64);
            e.checked_mul(b.bits() - 1).map_or(false, |m| m < want.bits()) && big_pow(&b, e) == want
        }
        OP_RAT_ADD | OP_RAT_SUB | OP_RAT_MUL | OP_RAT_DIV | OP_RAT_REDUCE => {
            if res >= n || a.kind[res as usize] != KIND_RAT {
                return false;
            }
            let (rn, rd) = (a.num[res as usize], a.den[res as usize]);
            if !int_ok(rn) || !int_ok(rd) || a.sign[rd as usize] <= 0 {
                return false;
            }
            let (u, v) = match op {
                OP_RAT_REDUCE => (big(x), big(y)),
                OP_RAT_ADD => frac_op(b'+', &parts(a, x), &parts(a, y)),
                OP_RAT_SUB => frac_op(b'-', &parts(a, x), &parts(a, y)),
                OP_RAT_MUL => frac_op(b'*', &parts(a, x), &parts(a, y)),
                _ => frac_op(b'/', &parts(a, x), &parts(a, y)),
            };
            let (rn, rd) = (big(rn), big(rd));
            rn.mul(&v) == u.mul(&rd) && gcd_limbs(rn.mag, rd.mag) == [1]
        }
        OP_RAT_CMP => {
            let want = match cmp_rats(a, x, y) {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            };
            int_ok(res) && as_i128(a, res) == Some(want)
        }
        _ => false,
    }
}

// ------------------------------------------------------------------ EVAL_EXPR
//
// `check_expr` re-derives an expression's value from its ORIGINAL text. It has its own tokenizer and
// recursive-descent parser, and it calls nothing in `expr.rs`, `engine.rs` or the engine's arithmetic,
// so a precedence bug in the engine's parser cannot be checked against itself. Grammar, loosest first:
//
//   sum     := product { ('+' | '-') product }     left-associative
//   product := power   { ('*' | '/') power }       left-associative
//   power   := atom [ '^' power ]                  right-associative, binds tightest
//   atom    := literal | '(' sum ')'
//   literal := [ '-' ] digit { digit }             a '-' is a sign only where an operand is expected
//
// A value is an exact fraction at every size. The answer
// must equal it, in lowest terms. A value past `CHECK_MAX_BITS`, or too much work in all, is left unchecked: the engine's own caps
// stop well below both.

/// The expression tree as this checker reads it from the text.
#[derive(Debug)]
enum CNode {
    Lit { neg: bool, digits: String },
    /// operator, left and right child (indices into the node table, both smaller than this node's own)
    Bin(u8, usize, usize),
    /// A function call: 0 exp, 1 log, 2 log2, 3 sqrt, and the argument's index. `eval` does not read it.
    Call(u8, usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CTok {
    Lit(bool, String),
    Op(u8),
    Open,
    Close,
    /// A function name (0 exp, 1 log, 2 log2, 3 sqrt) that the next token's bracket opens (only where calls are allowed).
    Name(u8),
}

/// Parenthesis and power nesting the checker will read; deeper text is left unchecked.
const CHECK_MAX_DEPTH: usize = 256;

/// Operators the checker will read. A longer text is left unchecked before the node table is built, so
/// the table, and the one pass over it, stays bounded.
const CHECK_MAX_OPERATORS: usize = 10_000;

fn tokens(text: &str) -> Option<Vec<CTok>> {
    tokens_with(text, false)
}

/// `calls`: the four names `exp`, `log`, `log2` and `sqrt` may stand where an operand is expected, each followed by a bracket.
fn tokens_with(text: &str, calls: bool) -> Option<Vec<CTok>> {
    let cs: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut operators = 0usize;
    // true where an operand must come next: at the start, after an operator, after '('
    let mut operand = true;
    while i < cs.len() {
        let c = cs[i];
        if c.is_whitespace() {
            i += 1;
        } else if c.is_ascii_digit() || (c == '-' && operand) {
            let neg = c == '-';
            if neg {
                i += 1;
                if i >= cs.len() || !cs[i].is_ascii_digit() {
                    return None;
                }
            }
            let start = i;
            while i < cs.len() && cs[i].is_ascii_digit() {
                i += 1;
            }
            out.push(CTok::Lit(neg, cs[start..i].iter().collect()));
            operand = false;
        } else if c == '(' {
            out.push(CTok::Open);
            operand = true;
            i += 1;
        } else if c == ')' && !operand {
            out.push(CTok::Close);
            operand = false;
            i += 1;
        } else if !operand && matches!(c, '+' | '-' | '*' | '/' | '^') {
            operators += 1;
            if operators > CHECK_MAX_OPERATORS {
                return None;
            }
            out.push(CTok::Op(c as u8));
            operand = true;
            i += 1;
        } else if calls && operand && c.is_ascii_alphabetic() {
            let start = i;
            while i < cs.len() && cs[i].is_ascii_alphanumeric() {
                i += 1;
            }
            let word: String = cs[start..i].iter().collect();
            let f = ["exp", "log", "log2", "sqrt"].iter().position(|n| *n == word)? as u8;
            while i < cs.len() && cs[i].is_whitespace() {
                i += 1;
            }
            if cs.get(i) != Some(&'(') {
                return None;
            }
            // the bracket is read next, and an operand is still wanted
            out.push(CTok::Name(f));
        } else {
            return None;
        }
    }
    if out.is_empty() || operand {
        return None;
    }
    Some(out)
}

/// Recursive descent over the tokens. Nodes go into a flat table as they are made, so every child is
/// pushed before its parent: the table is already in post-order, and the evaluator needs no recursion.
struct CParser<'a> {
    t: &'a [CTok],
    i: usize,
    depth: usize,
    nodes: Vec<CNode>,
}

impl CParser<'_> {
    fn op_in(&self, ops: &[u8]) -> Option<u8> {
        match self.t.get(self.i) {
            Some(CTok::Op(o)) if ops.contains(o) => Some(*o),
            _ => None,
        }
    }

    fn bin(&mut self, op: u8, l: usize, r: usize) -> usize {
        self.nodes.push(CNode::Bin(op, l, r));
        self.nodes.len() - 1
    }

    fn sum(&mut self) -> Option<usize> {
        let mut l = self.product()?;
        while let Some(o) = self.op_in(&[b'+', b'-']) {
            self.i += 1;
            let r = self.product()?;
            l = self.bin(o, l, r);
        }
        Some(l)
    }

    fn product(&mut self) -> Option<usize> {
        let mut l = self.power()?;
        while let Some(o) = self.op_in(&[b'*', b'/']) {
            self.i += 1;
            let r = self.power()?;
            l = self.bin(o, l, r);
        }
        Some(l)
    }

    fn power(&mut self) -> Option<usize> {
        let b = self.atom()?;
        if self.op_in(&[b'^']).is_none() {
            return Some(b);
        }
        self.i += 1;
        self.depth += 1;
        if self.depth > CHECK_MAX_DEPTH {
            return None;
        }
        let e = self.power()?;
        self.depth -= 1;
        Some(self.bin(b'^', b, e))
    }

    fn atom(&mut self) -> Option<usize> {
        let tok = self.t.get(self.i)?.clone();
        self.i += 1;
        match tok {
            CTok::Lit(neg, digits) => {
                self.nodes.push(CNode::Lit { neg, digits });
                Some(self.nodes.len() - 1)
            }
            CTok::Open => {
                self.depth += 1;
                if self.depth > CHECK_MAX_DEPTH {
                    return None;
                }
                let n = self.sum()?;
                self.depth -= 1;
                if self.t.get(self.i) != Some(&CTok::Close) {
                    return None;
                }
                self.i += 1;
                Some(n)
            }
            CTok::Name(f) => {
                if self.t.get(self.i) != Some(&CTok::Open) {
                    return None;
                }
                self.i += 1;
                self.depth += 1;
                if self.depth > CHECK_MAX_DEPTH {
                    return None;
                }
                let n = self.sum()?;
                self.depth -= 1;
                if self.t.get(self.i) != Some(&CTok::Close) {
                    return None;
                }
                self.i += 1;
                self.nodes.push(CNode::Call(f, n));
                Some(self.nodes.len() - 1)
            }
            _ => None,
        }
    }
}

/// The node table and the index of the root, or None if the text is not in the grammar.
fn parse_text(text: &str) -> Option<(Vec<CNode>, usize)> {
    parse_with(text, false)
}

/// The same with function calls allowed. A power's exponent is any power node here; the walk accepts only a whole-number literal.
fn parse_calls(text: &str) -> Option<(Vec<CNode>, usize)> {
    parse_with(text, true)
}

fn parse_with(text: &str, calls: bool) -> Option<(Vec<CNode>, usize)> {
    let t = tokens_with(text, calls)?;
    let mut p = CParser { t: &t, i: 0, depth: 0, nodes: Vec::new() };
    let root = p.sum()?;
    if p.i != t.len() {
        return None;
    }
    Some((p.nodes, root))
}

/// The largest numerator or denominator the checker works out: twice the engine's 10,000 digits.
const CHECK_MAX_BITS: u64 = 1 << 16;

/// Why evaluation stopped: an error the engine must also report, or a value this checker cannot decide.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stop {
    Error(u8),
    Unknown,
}

fn gcd_u(mut x: u128, mut y: u128) -> u128 {
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x
}

/// n/d in lowest terms with d > 0; d is not zero.
fn reduce((n, d): (Big, Big)) -> (Big, Big) {
    let g = gcd_limbs(n.mag.clone(), d.mag.clone());
    let part = |x: &Big| if g == [1] { x.mag.clone() } else { div_exact_limbs(&x.mag, &g) };
    let mag = part(&n);
    (Big { neg: n.neg != d.neg && !mag.is_empty(), mag }, Big { neg: false, mag: part(&d) })
}

/// One binary operator on two exact values. A power is refused with BadArg for a rational base, or an exponent that is rational or
/// negative, exactly as the engine refuses them.
fn combine(op: u8, a: &(Big, Big), b: &(Big, Big)) -> Result<(Big, Big), Stop> {
    let one = Big::of_u64(1);
    let v = if op == b'^' {
        let (a, b) = (reduce(a.clone()), reduce(b.clone()));
        if a.1 != one || b.1 != one || b.0.neg {
            return Err(Stop::Error(ERR_BAD_ARG));
        }
        let (n, e) = (a.0, b.0);
        if n.bits() <= 1 {
            let odd = e.mag.first().map_or(false, |x| x % 2 == 1);
            (if e.is_zero() { one.clone() } else if n.neg && !odd { n.neg() } else { n }, one)
        } else {
            let e = e.mag.iter().rev().try_fold(0u64, |x, &l| x.checked_mul(1 << 32)?.checked_add(l as u64)).ok_or(Stop::Unknown)?;
            e.checked_mul(n.bits()).filter(|&b| b <= CHECK_MAX_BITS).ok_or(Stop::Unknown)?;
            (big_pow(&n, e), one)
        }
    } else {
        if op == b'/' && b.0.is_zero() {
            return Err(Stop::Error(ERR_DIV_BY_ZERO));
        }
        frac_op(op, a, b)
    };
    if v.0.bits().max(v.1.bits()) <= CHECK_MAX_BITS {
        return Ok(v);
    }
    let v = reduce(v);
    if v.0.bits().max(v.1.bits()) <= CHECK_MAX_BITS { Ok(v) } else { Err(Stop::Unknown) }
}

/// The value of the tree. The table is in post-order (children before parents, left subtree before
/// right), which is the engine's order of application, so the first error met is the one both report.
/// One pass, no recursion: a long chain costs a longer table, not a deeper stack.
fn eval(nodes: &[CNode], root: usize) -> Result<(Big, Big), Stop> {
    let mut vals: Vec<(Big, Big)> = Vec::with_capacity(nodes.len());
    for n in nodes {
        let v = match n {
            CNode::Lit { neg, digits } => {
                let mag = limbs_of(&digits.bytes().rev().map(|c| c - b'0').collect::<Vec<u8>>());
                (Big { neg: *neg && !mag.is_empty(), mag }, Big::of_u64(1))
            }
            CNode::Bin(op, l, r) => combine(*op, &vals[*l], &vals[*r])?,
            // a call is for the numeric walk, not for this exact one
            CNode::Call(..) => return Err(Stop::Unknown),
        };
        vals.push(v);
    }
    Ok(vals.swap_remove(root))
}

// Bignum gcd on digits, for the reducedness check beyond i128. Limbs are base 2^32, least significant
// first, normalised (no high zero limb; zero is the empty vector). Binary gcd: shifts, compares and
// subtractions only, so there is no division to get wrong.

/// Limbs of a digit string, least significant digit first as the arena stores it.
fn limbs_of(digits: &[u8]) -> Vec<u32> {
    let mut x: Vec<u32> = Vec::with_capacity(digits.len() / 9 + 1);
    spend(digits.len() + digits.len() / 9 * (digits.len() / 18));
    for nine in digits.chunks(9).rev() {
        // x = x * 10^9 + nine digits, most significant first
        let mut carry = nine.iter().rev().fold(0u64, |acc, &d| acc * 10 + d as u64);
        for limb in x.iter_mut() {
            let v = *limb as u64 * 1_000_000_000 + carry;
            *limb = v as u32;
            carry = v >> 32;
        }
        while carry > 0 {
            x.push(carry as u32);
            carry >>= 32;
        }
    }
    x
}

fn trim(x: &mut Vec<u32>) {
    while x.last() == Some(&0) {
        x.pop();
    }
}

fn cmp_limbs(x: &[u32], y: &[u32]) -> Ordering {
    x.len().cmp(&y.len()).then_with(|| x.iter().rev().cmp(y.iter().rev()))
}

/// x -= y, for x >= y.
fn sub_limbs(x: &mut Vec<u32>, y: &[u32]) {
    spend(x.len());
    let mut borrow = 0i64;
    for i in 0..x.len() {
        let mut v = x[i] as i64 - y.get(i).copied().unwrap_or(0) as i64 - borrow;
        borrow = if v < 0 {
            v += 1 << 32;
            1
        } else {
            0
        };
        x[i] = v as u32;
    }
    trim(x);
}

/// Number of trailing zero bits of a non-zero limb vector.
fn trailing_zeros_limbs(x: &[u32]) -> u64 {
    let i = x.iter().position(|&l| l != 0).unwrap_or(0);
    i as u64 * 32 + x[i].trailing_zeros() as u64
}

fn shr_limbs(x: &mut Vec<u32>, k: u64) {
    let words = ((k / 32) as usize).min(x.len());
    x.drain(..words);
    let bits = (k % 32) as u32;
    if bits > 0 {
        let n = x.len();
        for i in 0..n {
            let hi = if i + 1 < n { x[i + 1] << (32 - bits) } else { 0 };
            x[i] = (x[i] >> bits) | hi;
        }
    }
    trim(x);
}

fn shl_limbs(x: &mut Vec<u32>, k: u64) {
    if x.is_empty() {
        return;
    }
    let bits = (k % 32) as u32;
    if bits > 0 {
        let mut carry = 0u32;
        for limb in x.iter_mut() {
            let v = *limb;
            *limb = (v << bits) | carry;
            carry = v >> (32 - bits);
        }
        if carry > 0 {
            x.push(carry);
        }
    }
    let words = (k / 32) as usize;
    if words > 0 {
        let mut y = vec![0u32; words];
        y.append(x);
        *x = y;
    }
}

/// gcd of two normalised limb vectors, by the binary method.
fn gcd_limbs(mut a: Vec<u32>, mut b: Vec<u32>) -> Vec<u32> {
    if a.is_empty() {
        return b;
    }
    if b.is_empty() {
        return a;
    }
    let (za, zb) = (trailing_zeros_limbs(&a), trailing_zeros_limbs(&b));
    shr_limbs(&mut a, za);
    loop {
        spend(3 * (a.len() + b.len()) + 10);
        let zb_now = trailing_zeros_limbs(&b);
        shr_limbs(&mut b, zb_now);
        if cmp_limbs(&a, &b) == Ordering::Greater {
            std::mem::swap(&mut a, &mut b);
        }
        sub_limbs(&mut b, &a);
        if b.is_empty() {
            break;
        }
    }
    shl_limbs(&mut a, za.min(zb));
    a
}

/// The engine's row `r` is the checker's value: an integer, or a fraction in lowest terms with a denominator above 1.
fn value_ok(v: &(Big, Big), r: u32, a: &Arena) -> bool {
    if !canon_cell(a, r) {
        return false;
    }
    let (n, d) = parts(a, r);
    n.mul(&v.1) == v.0.mul(&d)
}

/// `EVAL_EXPR`'s check: the engine's outcome for `expr_text`, judged from the text
/// alone. V_PASS when the status is success and the result is the value; V_WRONG for any other
/// disagreement; V_ERROR_CONFIRMED when the engine's error is the one this checker derives (a zero
/// divisor, or a power the engine must refuse); V_ERROR_UNCHECKED for TooLarge, for text this grammar
/// does not read (including more than `CHECK_MAX_OPERATORS` operators), and for a value past the checker's
/// own limits. `expr_text` is the ORIGINAL text.
pub fn check_expr(expr_text: &str, result: u32, status: u8, a: &Arena) -> u8 {
    if status == ERR_TOO_LARGE || status == ERR_STEP_CAP {
        return V_ERROR_UNCHECKED;
    }
    let Some((nodes, root)) = parse_text(expr_text) else {
        return V_ERROR_UNCHECKED;
    };
    bounded(|| match eval(&nodes, root) {
        Err(Stop::Unknown) => V_ERROR_UNCHECKED,
        Err(Stop::Error(code)) if status == code => V_ERROR_CONFIRMED,
        Err(Stop::Error(_)) => V_WRONG,
        Ok(v) if status == ERR_NONE && value_ok(&v, result, a) => V_PASS,
        Ok(_) => V_WRONG,
    })
}

// ------------------------------------------------------------------ comparison of two expressions (`math_compare`)

/// What this checker finds for "left op right", from the text of the two sides alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CmpCheck {
    /// Both sides have a value: whether the statement holds, and left - right in lowest terms (`n` or `n/d`).
    Holds { holds: bool, difference: String },
    /// A side the engine must also refuse: which one, and the error code (`ERR_DIV_BY_ZERO` or `ERR_BAD_ARG`).
    Error { right: bool, status: u8 },
    /// The text is not in the grammar, the op is not one of the six, a value is past this checker's limits, or the work is.
    Unknown,
}

/// n/d in lowest terms with d > 0, and 0 as 0/1.
fn lowest((n, d): (Big, Big)) -> (Big, Big) {
    if n.is_zero() { (Big::zero(), Big::of_u64(1)) } else { reduce((n, d)) }
}

fn compare_work(l: &(Vec<CNode>, usize), op: &str, r: &(Vec<CNode>, usize)) -> CmpCheck {
    let lv = match eval(&l.0, l.1) {
        Ok(v) => lowest(v),
        Err(Stop::Error(status)) => return CmpCheck::Error { right: false, status },
        Err(Stop::Unknown) => return CmpCheck::Unknown,
    };
    let rv = match eval(&r.0, r.1) {
        Ok(v) => lowest(v),
        Err(Stop::Error(status)) => return CmpCheck::Error { right: true, status },
        Err(Stop::Unknown) => return CmpCheck::Unknown,
    };
    // the difference uses the checker's own subtraction; its sign is the sign of the numerator, as the denominator is above 0
    let diff = lowest(frac_op(b'-', &lv, &rv));
    let sign = diff.0.sign();
    let holds = match op {
        "lt" => sign < 0,
        "le" => sign <= 0,
        "eq" => sign == 0,
        "ge" => sign >= 0,
        "gt" => sign > 0,
        "ne" => sign != 0,
        _ => return CmpCheck::Unknown,
    };
    let difference = if diff.1 == Big::of_u64(1) { diff.0.decimal() } else { format!("{}/{}", diff.0.decimal(), diff.1.decimal()) };
    CmpCheck::Holds { holds, difference }
}

/// `left op right` from the text of the two sides, in the grammar of `check_expr`. `op` is lt, le, eq, ge, gt or ne.
pub fn check_compare(left: &str, op: &str, right: &str) -> CmpCheck {
    let (Some(l), Some(r)) = (parse_text(left), parse_text(right)) else {
        return CmpCheck::Unknown;
    };
    let mut out = CmpCheck::Unknown;
    bounded(|| {
        out = compare_work(&l, op, &r);
        V_PASS
    });
    out
}

/// The same from a `read` of the form `(<left> <op> <right>)`: split at the operator word, which no side can contain, as a side has no letters.
pub fn check_compare_read(read: &str, op: &str) -> CmpCheck {
    let sep = format!(" {op} ");
    let inner = read.strip_prefix('(').and_then(|r| r.strip_suffix(')'));
    match inner.and_then(|i| i.split_once(sep.as_str())) {
        Some((l, r)) => check_compare(l, op, r),
        None => CmpCheck::Unknown,
    }
}

// ------------------------------------------------------------------ RAT_CMP and matrices
//
// The matrix checks read the arguments and the claimed answer from the arena alone, never the engine's
// elimination. For a rank or a determinant it is turned into residues mod primes (a cell n/d is n d^-1 mod p; a prime where
// some denominator vanishes is dropped for that call). Determinants and ranks are computed here by
// modular Gaussian elimination, a different method from the engine's Bareiss.
//
// WHAT IS PROVED:
// - Every identity (A + B, A B, A X = B, A A^-1 = I, A N = 0, the rows of A in the row space of a claimed RREF) is worked out
// exactly, with the denominators cleared.
// - `DET`, `RANK`, a refused `INV` (singular) and `MAT_SOLVE` "none" are decided modulo primes whose product exceeds a bound on
// the integer that would have to vanish (Hadamard's), which is a proof. The bound is under the 64-prime budget (about 3,800 bits)
// for every matrix up to 6 x 6 with cells of a few hundred digits, and larger ones with small cells. PAST THE BUDGET the pass is
// `V_RESIDUE_CHECKED`, and a refused `INV` is `V_ERROR_UNCHECKED`.
// - A rank is at least its rank mod any prime, so "the rank is full", a unique solution's rank and an RREF's are proved by one prime.
// - Result cells must be canonical: integers normalised, rationals reduced with a denominator above 1
// (checked on the digits with a bignum gcd).
// `check_trace` adds a count-and-link check of a matrix call's elimination rows (pivot count, pivot
// chain, each update linked to its pivot, its SUB and its exact DIVMOD). Removing pivot rows breaks it;
// removing only update rows does not (their number depends on the zeros skipped). The answer check above,
// not the trace, remains the guarantee that a result is right.

/// A matrix argument or result as the checker reads it.
struct MView {
    r: usize,
    c: usize,
    cells: Vec<u32>,
}

/// A well-formed number: an integer in normal form, or two of them with the lower one above 0 (it need not be in lowest terms).
fn mcell_ok(a: &Arena, x: u32) -> bool {
    let n = a.kind.len() as u32;
    if x >= n {
        return false;
    }
    match a.kind[x as usize] {
        KIND_INT => normal(a, x),
        KIND_RAT => {
            let (nu, de) = (a.num[x as usize], a.den[x as usize]);
            is_int(a, nu) && is_int(a, de) && normal(a, nu) && normal(a, de) && a.sign[de as usize] > 0
        }
        _ => false,
    }
}

fn mview(a: &Arena, v: u32) -> Option<MView> {
    if v as usize >= a.kind.len() || a.kind[v as usize] != KIND_MAT {
        return None;
    }
    let (r, c) = (a.num[v as usize] as usize, a.den[v as usize] as usize);
    let (o, l) = (a.off[v as usize] as usize, a.len[v as usize] as usize);
    if r.checked_mul(c)? != l || o.checked_add(l)? > a.cells.len() {
        return None;
    }
    spend(l);
    let cells = a.cells[o..o + l].to_vec();
    if !cells.iter().all(|&x| mcell_ok(a, x)) {
        return None;
    }
    Some(MView { r, c, cells })
}


/// The argument errors of a matrix operation: not a matrix or a malformed one, or shapes that do not fit.
/// Oversize matrices are not an argument error (the engine says TooLarge and the checker cannot recompute
/// what was refused); a singular `INV` is `DIV_BY_ZERO`.
fn mat_problem(op: u16, args: [u32; 3], a: &Arena) -> Option<u8> {
    if op == OP_MAT_EIGVECS {
        let Some(m) = eigen_matrix(args, a) else { return Some(ERR_BAD_ARG) };
        return (within_cap(std::slice::from_ref(&m)) && eigen::no_eigenvalue(a, &m, args[1]) == Some(true)).then_some(ERR_BAD_ARG);
    }
    let arity = TOOLS[op as usize].arity as usize;
    let mut vs: Vec<MView> = Vec::new();
    for i in 0..arity {
        match mview(a, args[i]) {
            Some(m) => vs.push(m),
            None => return Some(ERR_BAD_ARG),
        }
    }
    if !shapes_fit(op, &vs) {
        return Some(ERR_BAD_ARG);
    }
    if op == OP_INV && within_cap(&vs) && vs[0].r > 0 && singular(a, &vs[0]) == Some(true) {
        return Some(ERR_DIV_BY_ZERO);
    }
    None
}

/// The matrix of a `MAT_EIGVECS` call whose arguments have the right shape: a square one, and a number.
fn eigen_matrix(args: [u32; 3], a: &Arena) -> Option<MView> {
    mview(a, args[0]).filter(|m| m.r == m.c && mcell_ok(a, args[1]))
}

/// A refused `INV` of a well-formed square matrix whose singularity no prime is live to judge.
fn inv_undecidable(args: [u32; 3], a: &Arena) -> bool {
    match mview(a, args[0]) {
        Some(m) => m.r == m.c && m.r > 0 && m.r <= MAT_MAX_DIM as usize && singular(a, &m).is_none(),
        None => false,
    }
}

/// Bits of a number of `n` decimal digits (3.322 > log2 10, so 2^bits exceeds 10^n).
fn bits_of_digits(n: usize) -> u64 {
    n as u64 * 3322 / 1000 + 1
}

/// (Hadamard bits, denominator bits) of the integer matrix S made by scaling each row by the product of
/// its denominators: log2 of a bound on |det S|, of any minor of S, and log2 of the product of all row
/// factors. Each row's norm is at most sqrt(cols) times its largest entry, an entry at most its numerator
/// times the row factor.
fn bound_bits(a: &Arena, m: &MView) -> (u64, u64) {
    let cb = 64 - (m.c as u64 + 1).leading_zeros() as u64;
    let (mut had, mut dens) = (0u64, 0u64);
    for i in 0..m.r {
        let (mut mx, mut dr) = (1u64, 0u64);
        for j in 0..m.c {
            let (n, d) = frac(a, m.cells[i * m.c + j]);
            mx = mx.max(bits_of_digits(ds(a, n).len()));
            if let Some(d) = d {
                dr += bits_of_digits(ds(a, d).len());
            }
        }
        had += mx + dr + cb;
        dens += dr;
    }
    (had, dens)
}

/// Whether `n` is prime (deterministic Miller-Rabin for u64).
fn is_prime_u64(n: u64) -> bool {
    const BASES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    if n < 2 {
        return false;
    }
    for &q in &BASES {
        if n % q == 0 {
            return n == q;
        }
    }
    let (mut d, mut s) = (n - 1, 0u32);
    while d % 2 == 0 {
        d /= 2;
        s += 1;
    }
    'bases: for &b in &BASES {
        let mut x = pw(b, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 1..s {
            x = mm(x, x, n);
            if x == n - 1 {
                continue 'bases;
            }
        }
        return false;
    }
    true
}

/// How many primes beyond `PRIMES` an exact verdict may use: 3 + 61 = 64 in all, about 3,800 bits.
const EXTRA_PRIMES: usize = 61;

/// The largest primes below 2^62, found once, in descending order.
fn extra_primes() -> &'static [u64] {
    static P: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
    P.get_or_init(|| {
        let mut v = Vec::with_capacity(EXTRA_PRIMES);
        let mut x = (1u64 << 62) - 1;
        while v.len() < EXTRA_PRIMES {
            if is_prime_u64(x) {
                v.push(x);
            }
            x -= 2;
        }
        v
    })
}

/// Live primes (every cell of every list defined mod p) whose product exceeds 2^need_bits: the three of
/// `PRIMES` first, then the extras. The bool is whether the product got that large; if not, the list is
/// what was available (the verdict built on it is a check, not a proof).
fn exact_primes(a: &Arena, lists: &[&[u32]], need_bits: u64) -> (Vec<u64>, bool) {
    let live = |p: u64| lists.iter().all(|l| l.iter().all(|&x| cell_res(a, x, p).is_some()));
    let mut out = Vec::new();
    let mut have = 0u64;
    for &p in PRIMES.iter() {
        if live(p) {
            out.push(p);
            have += 63 - p.leading_zeros() as u64;
        }
    }
    // beyond PRIMES only when they do not already settle it, and never past the 64-prime budget
    if have > need_bits {
        return (out, true);
    }
    for &p in extra_primes() {
        if live(p) {
            out.push(p);
            have += 63 - p.leading_zeros() as u64;
            if have > need_bits {
                return (out, true);
            }
        }
    }
    (out, false)
}

fn residues_at(a: &Arena, cells: &[u32], p: u64) -> Vec<u64> {
    cells.iter().map(|&x| cell_res(a, x, p).unwrap_or(0)).collect()
}

/// The rank of a matrix: the largest rank mod any prime of an exact set, and whether that is proved (the set's product exceeds the
/// Hadamard bound of a minor, since some non-zero minor survives one prime; or the rank is full). None when no prime is live.
fn rank_of(a: &Arena, m: &MView) -> Option<(usize, bool)> {
    let (had, _) = bound_bits(a, m);
    let (ps, enough) = exact_primes(a, &[&m.cells], had + 2);
    if ps.is_empty() {
        return None;
    }
    let full = m.r.min(m.c);
    let mut best = 0usize;
    for &p in &ps {
        best = best.max(rank_mod(&residues_at(a, &m.cells, p), m.r, m.c, p));
        if best == full {
            return Some((best, true));
        }
    }
    Some((best, enough))
}

/// The verdict on a matrix's claimed rank `want` (`want` itself is at most the matrix's size).
fn rank_verdict(a: &Arena, m: &MView, want: usize) -> u8 {
    match rank_of(a, m) {
        None => V_ERROR_UNCHECKED,
        Some((rank, _)) if rank > want => V_WRONG,
        Some((rank, true)) => agreed(rank == want, true),
        Some((rank, false)) if rank == want => V_RESIDUE_CHECKED,
        Some(_) => V_ERROR_UNCHECKED,
    }
}

/// A comparison's verdict: a disagreement is always proved, an agreement only when there were enough primes.
fn agreed(same: bool, enough: bool) -> u8 {
    match (same, enough) {
        (false, _) => V_WRONG,
        (true, true) => V_PASS,
        (true, false) => V_RESIDUE_CHECKED,
    }
}

/// Whether `claimed` (a cell) is the determinant of the square matrix `m`: the difference to the true
/// value, cross-multiplied to an integer, is bounded and must vanish mod every prime of an exact set.
fn det_verdict(a: &Arena, m: &MView, claimed: u32) -> u8 {
    let (had, dens) = bound_bits(a, m);
    let (cn, cd) = frac(a, claimed);
    let nb = bits_of_digits(ds(a, cn).len());
    let db = cd.map_or(1, |d| bits_of_digits(ds(a, d).len()));
    let need = (nb + dens).max(db + had) + 2;
    let (ps, enough) = exact_primes(a, &[&m.cells, &[claimed]], need);
    if ps.is_empty() {
        return V_ERROR_UNCHECKED;
    }
    agreed(ps.iter().all(|&p| det_mod(&residues_at(a, &m.cells, p), m.r, p) == cell_res(a, claimed, p).unwrap_or(0)), enough)
}

/// Whether the square matrix is singular: its determinant (an integer after row scaling, bounded by
/// Hadamard) vanishes mod every prime of an exact set. None when that cannot be decided.
fn singular(a: &Arena, m: &MView) -> Option<bool> {
    let (had, _) = bound_bits(a, m);
    let (ps, enough) = exact_primes(a, &[&m.cells], had + 2);
    if !ps.iter().all(|&p| det_mod(&residues_at(a, &m.cells, p), m.r, p) == 0) {
        return Some(false);
    }
    enough.then_some(true)
}

fn shapes_fit(op: u16, vs: &[MView]) -> bool {
    match op {
        OP_MAT_ADD => vs[0].r == vs[1].r && vs[0].c == vs[1].c,
        OP_MAT_MUL => vs[0].c == vs[1].r,
        OP_MAT_SOLVE => vs[0].r == vs[1].r,
        OP_DET | OP_INV | OP_MAT_CHARPOLY | OP_MAT_EIGVALS | OP_MAT_EIGVECS => vs[0].r == vs[0].c,
        _ => true,
    }
}

fn within_cap(vs: &[MView]) -> bool {
    vs.iter().all(|m| m.r <= MAT_MAX_DIM as usize && m.c <= MAT_MAX_DIM as usize)
}

/// The cell as a residue mod p (n d^-1); None where d vanishes mod p.
fn cell_res(a: &Arena, x: u32, p: u64) -> Option<u64> {
    let (n, d) = frac(a, x);
    let rn = residue(a, n, p);
    match d {
        None => Some(rn),
        Some(d) => {
            let rd = residue(a, d, p);
            if rd == 0 {
                None
            } else {
                spend(1_000);
                Some(mm(rn, pw(rd, p - 2, p), p))
            }
        }
    }
}

/// The cells as integers over one common denominator.
fn cleared(a: &Arena, cells: impl Iterator<Item = u32>) -> (Vec<Big>, Big) {
    let ps: Vec<(Big, Big)> = cells.map(|x| parts(a, x)).collect();
    let mut l = Big::of_u64(1);
    for (_, d) in &ps {
        if *d != l {
            let g = gcd_limbs(l.mag.clone(), d.mag.clone());
            l = l.mul(&Big { neg: false, mag: div_exact_limbs(&d.mag, &g) });
        }
    }
    let up = |(n, d): (Big, Big)| if d == l { n } else { n.mul(&Big { neg: false, mag: div_exact_limbs(&l.mag, &d.mag) }) };
    (ps.into_iter().map(up).collect(), l)
}

/// Whether X·Y has the entries `want`, exactly.
fn product_is(a: &Arena, x: &MView, y: &MView, want: impl Fn(usize, usize) -> (Big, Big)) -> bool {
    // a column of X that is zero, or meets a zero row of Y, adds nothing, so its denominators need not be cleared
    let (xc, yc) = (|i: usize, k: usize| x.cells[i * x.c + k], |k: usize, j: usize| y.cells[k * y.c + j]);
    let ks: Vec<usize> = (0..x.c).filter(|&k| (0..x.r).any(|i| !cell_zero(a, xc(i, k))) && (0..y.c).any(|j| !cell_zero(a, yc(k, j)))).collect();
    let rows: Vec<(Vec<Big>, Big)> = (0..x.r).map(|i| cleared(a, ks.iter().map(|&k| xc(i, k)))).collect();
    let cols: Vec<(Vec<Big>, Big)> = (0..y.c).map(|j| cleared(a, ks.iter().map(|&k| yc(k, j)))).collect();
    rows.iter().enumerate().all(|(i, (xs, lx))| {
        cols.iter().enumerate().all(|(j, (ys, ly))| {
            let dot = xs.iter().zip(ys).fold(Big::zero(), |acc, (p, q)| if p.is_zero() || q.is_zero() { acc } else { acc.add(&p.mul(q)) });
            let (n, d) = want(i, j);
            dot.mul(&d) == n.mul(lx).mul(ly)
        })
    })
}

/// The pivot columns of Gaussian elimination mod p (their number is the rank mod p).
fn pivots_mod(m: &[u64], r: usize, c: usize, p: u64) -> Vec<usize> {
    let mut m = m.to_vec();
    let mut rank = 0usize;
    let mut cols: Vec<usize> = Vec::new();
    for col in 0..c {
        if rank == r {
            break;
        }
        spend(20 * (r - rank) * (c - col));
        let Some(piv) = (rank..r).find(|&i| m[i * c + col] != 0) else { continue };
        for j in 0..c {
            m.swap(piv * c + j, rank * c + j);
        }
        let inv = pw(m[rank * c + col], p - 2, p);
        for i in rank + 1..r {
            let f = mm(m[i * c + col], inv, p);
            if f == 0 {
                continue;
            }
            for j in col..c {
                m[i * c + j] = sb(m[i * c + j], mm(f, m[rank * c + j], p), p);
            }
        }
        rank += 1;
        cols.push(col);
    }
    cols
}

/// Rank mod p (never above the rank over Q).
fn rank_mod(m: &[u64], r: usize, c: usize, p: u64) -> usize {
    pivots_mod(m, r, c, p).len()
}

/// Determinant mod p by Gaussian elimination (an empty matrix has determinant 1).
fn det_mod(m: &[u64], n: usize, p: u64) -> u64 {
    let mut m = m.to_vec();
    let mut det = 1u64;
    for col in 0..n {
        spend(20 * (n - col) * (n - col));
        let Some(piv) = (col..n).find(|&i| m[i * n + col] != 0) else { return 0 };
        if piv != col {
            for j in 0..n {
                m.swap(piv * n + j, col * n + j);
            }
            det = sb(0, det, p);
        }
        det = mm(det, m[col * n + col], p);
        let inv = pw(m[col * n + col], p - 2, p);
        for i in col + 1..n {
            let f = mm(m[i * n + col], inv, p);
            if f == 0 {
                continue;
            }
            for j in col..n {
                m[i * n + j] = sb(m[i * n + j], mm(f, m[col * n + j], p), p);
            }
        }
    }
    det
}

fn cell_zero(a: &Arena, x: u32) -> bool {
    ds(a, frac(a, x).0).is_empty()
}

fn cell_one(a: &Arena, x: u32) -> bool {
    a.kind[x as usize] == KIND_INT && a.sign[x as usize] == 1 && ds(a, x) == [1u8]
}

/// A canonical matrix cell: a normalised integer, or a rational in lowest terms with a denominator
/// above 1 (and so a non-zero numerator).
fn canon_cell(a: &Arena, x: u32) -> bool {
    if x as usize >= a.kind.len() {
        return false;
    }
    match a.kind[x as usize] {
        KIND_INT => normal(a, x),
        KIND_RAT => {
            let (nu, de) = (a.num[x as usize], a.den[x as usize]);
            (nu as usize) < a.kind.len()
                && (de as usize) < a.kind.len()
                && is_int(a, nu)
                && is_int(a, de)
                && normal(a, nu)
                && normal(a, de)
                && a.sign[de as usize] > 0
                && ds(a, de) != [1u8]
                && !ds(a, nu).is_empty()
                && gcd_limbs(limbs_of(ds(a, nu)), limbs_of(ds(a, de))) == [1u32]
        }
        _ => false,
    }
}

/// The same number in the same representation (an integer's digits, a rational's two integers).
fn same_value(a: &Arena, x: u32, y: u32) -> bool {
    if x == y {
        return true;
    }
    match (a.kind[x as usize], a.kind[y as usize]) {
        (KIND_INT, KIND_INT) => a.sign[x as usize] == a.sign[y as usize] && ds(a, x) == ds(a, y),
        (KIND_RAT, KIND_RAT) => {
            let (nx, dx) = (a.num[x as usize], a.den[x as usize]);
            let (ny, dy) = (a.num[y as usize], a.den[y as usize]);
            a.sign[nx as usize] == a.sign[ny as usize] && ds(a, nx) == ds(a, ny) && ds(a, dx) == ds(a, dy)
        }
        _ => false,
    }
}

/// x * y for limb vectors (base 2^32, least significant first), schoolbook.
fn mul_limbs(x: &[u32], y: &[u32]) -> Vec<u32> {
    if x.is_empty() || y.is_empty() {
        return Vec::new();
    }
    spend(x.len() * y.len());
    let mut out = vec![0u32; x.len() + y.len()];
    for (i, &xi) in x.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &yj) in y.iter().enumerate() {
            let t = out[i + j] as u64 + xi as u64 * yj as u64 + carry;
            out[i + j] = t as u32;
            carry = t >> 32;
        }
        out[i + y.len()] = carry as u32;
    }
    trim(&mut out);
    out
}

/// Exact order of two rationals (an integer stands for n/1): n1 d2 against n2 d1 on the digits' limbs,
/// signs first. No residue can give an order, so this is a bignum product.
fn cmp_rats(a: &Arena, x: u32, y: u32) -> Ordering {
    let ((nx, dx), (ny, dy)) = (frac(a, x), frac(a, y));
    let (sx, sy) = (a.sign[nx as usize], a.sign[ny as usize]);
    if sx != sy {
        return sx.cmp(&sy);
    }
    if sx == 0 {
        return Ordering::Equal;
    }
    let den = |d: Option<u32>| d.map_or(vec![1u32], |d| limbs_of(ds(a, d)));
    let l = mul_limbs(&limbs_of(ds(a, nx)), &den(dy));
    let r = mul_limbs(&limbs_of(ds(a, ny)), &den(dx));
    let o = cmp_limbs(&l, &r);
    if sx < 0 {
        o.reverse()
    } else {
        o
    }
}

/// A claimed RREF: (rank, pivot columns) if the matrix is in reduced row echelon form (zero rows last,
/// each leading entry exactly 1 and strictly right of the one above, zeros above and below every pivot).
fn rref_shape(a: &Arena, e: &MView) -> Option<(usize, Vec<usize>)> {
    let (r, c) = (e.r, e.c);
    let mut pivots: Vec<usize> = Vec::new();
    let mut zero_row_seen = false;
    for i in 0..r {
        match (0..c).find(|&j| !cell_zero(a, e.cells[i * c + j])) {
            None => zero_row_seen = true,
            Some(j) => {
                if zero_row_seen || !cell_one(a, e.cells[i * c + j]) || pivots.last().map_or(false, |&l| j <= l) {
                    return None;
                }
                pivots.push(j);
            }
        }
    }
    for (i, &pc) in pivots.iter().enumerate() {
        if (0..r).any(|k| k != i && !cell_zero(a, e.cells[k * c + pc])) {
            return None;
        }
    }
    Some((pivots.len(), pivots))
}

/// A matrix result: the claimed value `v` as a view with canonical cells.
fn canon_view(a: &Arena, v: u32) -> Option<MView> {
    let m = mview(a, v)?;
    if m.cells.iter().all(|&x| canon_cell(a, x)) {
        Some(m)
    } else {
        None
    }
}

/// The checker's verdict on a matrix operation's answer.
fn check_matrix(op: u16, args: [u32; 3], res: u32, aux: [u32; 4], a: &Arena) -> u8 {
    let arity = if op == OP_MAT_EIGVECS { 1 } else { TOOLS[op as usize].arity as usize };
    let mut vs: Vec<MView> = Vec::new();
    for i in 0..arity {
        match mview(a, args[i]) {
            Some(m) => vs.push(m),
            None => return V_WRONG,
        }
    }
    // an engine that refuses an oversize matrix cannot also have answered it
    if !shapes_fit(op, &vs) || !within_cap(&vs) {
        return V_WRONG;
    }
    let n = a.kind.len() as u32;
    let count = |v: u32| if v < n && is_int(a, v) && normal(a, v) { as_i128(a, v).and_then(|x| usize::try_from(x).ok()) } else { None };
    let m = &vs[0];
    match op {
        OP_RANK => match count(res) {
            Some(want) if want <= m.r.min(m.c) => rank_verdict(a, m, want),
            _ => V_WRONG,
        },
        OP_DET if canon_cell(a, res) => det_verdict(a, m, res),
        OP_DET => V_WRONG,
        OP_MAT_SOLVE => check_solve(m, &vs[1], res, aux, a),
        OP_MAT_CHARPOLY | OP_MAT_EIGVALS | OP_MAT_EIGVECS => eigen::check(op, m, args, res, aux, a),
        OP_MAT_TRANSPOSE => {
            let Some(z) = mview(a, res) else { return V_WRONG };
            let same = |i: usize, j: usize| same_value(a, z.cells[j * z.c + i], m.cells[i * m.c + j]);
            agreed(z.r == m.c && z.c == m.r && (0..m.r).all(|i| (0..m.c).all(|j| same(i, j))), true)
        }
        _ => {
            let Some(z) = canon_view(a, res) else { return V_WRONG };
            let cell = |i: usize, j: usize| parts(a, z.cells[i * z.c + j]);
            let shape = |r: usize, c: usize| z.r == r && z.c == c;
            match op {
                OP_MAT_ADD => {
                    let sum = |i: usize| {
                        let (n, d) = frac_op(b'+', &parts(a, m.cells[i]), &parts(a, vs[1].cells[i]));
                        let (u, v) = parts(a, z.cells[i]);
                        n.mul(&v) == u.mul(&d)
                    };
                    agreed(shape(m.r, m.c) && (0..z.cells.len()).all(sum), true)
                }
                OP_MAT_MUL => agreed(shape(m.r, vs[1].c) && product_is(a, m, &vs[1], cell), true),
                OP_INV => agreed(shape(m.r, m.r) && product_is(a, m, &z, |i, j| (Big::of_u64((i == j) as u64), Big::of_u64(1))), true),
                OP_RREF => {
                    if !shape(m.r, m.c) {
                        return V_WRONG;
                    }
                    let Some((rank, pivots)) = rref_shape(a, &z) else { return V_WRONG };
                    if count(aux[0]) != Some(rank) {
                        return V_WRONG;
                    }
                    // every row of A is a combination of the rows of E, with A's entries in the pivot columns as the coefficients
                    // (so A's rank is at most E's); and A's rank is E's
                    let x = MView { r: m.r, c: rank, cells: (0..m.r).flat_map(|i| pivots.iter().map(move |&j| m.cells[i * m.c + j])).collect() };
                    let y = MView { r: rank, c: m.c, cells: z.cells[..rank * m.c].to_vec() };
                    if !product_is(a, &x, &y, |i, j| parts(a, m.cells[i * m.c + j])) {
                        return V_WRONG;
                    }
                    rank_at_least(a, m, rank)
                }
                _ => V_WRONG,
            }
        }
    }
}

/// The verdict on "the rank is at least `want`", where it cannot be more: one prime that shows it is a proof.
fn rank_at_least(a: &Arena, m: &MView, want: usize) -> u8 {
    match rank_of(a, m) {
        Some((rank, _)) if rank >= want => V_PASS,
        Some((_, true)) => V_WRONG,
        _ => V_ERROR_UNCHECKED,
    }
}

fn check_solve(am: &MView, bm: &MView, res: u32, aux: [u32; 4], a: &Arena) -> u8 {
    let n = a.kind.len() as u32;
    let code = if aux[0] < n && is_int(a, aux[0]) && normal(a, aux[0]) { as_i128(a, aux[0]) } else { None };
    let (m, cols, k) = (am.r, am.c, bm.c);
    if code == Some(SOLVE_NONE as i128) {
        // no result matrix, and the augmented matrix has a higher rank than A
        if res != NO_VALUE || aux[1] != NO_VALUE {
            return V_WRONG;
        }
        let mut aug: Vec<u32> = Vec::with_capacity(m * (cols + k));
        for i in 0..m {
            aug.extend_from_slice(&am.cells[i * cols..(i + 1) * cols]);
            aug.extend_from_slice(&bm.cells[i * k..(i + 1) * k]);
        }
        let aug = MView { r: m, c: cols + k, cells: aug };
        return match (rank_of(a, &aug), rank_of(a, am)) {
            (Some((ra, _)), Some((r, proved))) if ra > r => agreed(true, proved),
            (Some((_, true)), Some(_)) => V_WRONG,
            _ => V_ERROR_UNCHECKED,
        };
    }
    let unique = code == Some(SOLVE_UNIQUE as i128);
    if !unique && code != Some(SOLVE_INFINITE as i128) {
        return V_WRONG;
    }
    let Some(x) = canon_view(a, res) else { return V_WRONG };
    if x.r != cols || x.c != k || !product_is(a, am, &x, |i, j| parts(a, bm.cells[i * k + j])) {
        return V_WRONG;
    }
    if unique {
        return if aux[1] == NO_VALUE { rank_at_least(a, am, cols) } else { V_WRONG };
    }
    // infinite: a particular solution, and t >= 1 independent kernel vectors that span the kernel
    let Some(nb) = canon_view(a, aux[1]) else { return V_WRONG };
    let t = nb.c;
    if nb.r != cols || t == 0 || t > cols || !product_is(a, am, &nb, |_, _| (Big::zero(), Big::of_u64(1))) {
        return V_WRONG;
    }
    let convention = basis_rows(a, &nb).is_some_and(|free| free.iter().all(|&f| (0..k).all(|c2| cell_zero(a, x.cells[f * k + c2]))));
    if convention { rank_at_least(a, am, cols - t) } else { V_WRONG }
}

/// The free rows of a null-space basis, if it has the engine's form: each column ends in a 1 in its own free row, where the others are 0 (and
/// `MAT_SOLVE`'s particular solution too). So that column of A depends on the ones before it and has no pivot; with the rank at least
/// cols - t, the other columns all have pivots.
fn basis_rows(a: &Arena, nb: &MView) -> Option<Vec<usize>> {
    let t = nb.c;
    let free: Vec<usize> = (0..t).filter_map(|j| (0..nb.r).rev().find(|&i| !cell_zero(a, nb.cells[i * t + j]))).collect();
    let own = |(j, &f): (usize, &usize)| {
        (0..t).all(|j2| if j2 == j { cell_one(a, nb.cells[f * t + j2]) } else { cell_zero(a, nb.cells[f * t + j2]) })
    };
    (free.len() == t && free.windows(2).all(|w| w[0] < w[1]) && free.iter().enumerate().all(own)).then_some(free)
}

// ------------------------------------------------------------------ the elimination rows of a matrix call

/// The largest k such that the first k columns are independent (the number of pivots a forward elimination
/// finds before the first column without one). None when a rank cannot be judged.
fn leading_independent(a: &Arena, m: &MView) -> Option<usize> {
    for c in 0..m.c {
        let mut cells = Vec::with_capacity(m.r * (c + 1));
        for i in 0..m.r {
            cells.extend_from_slice(&m.cells[i * m.c..i * m.c + c + 1]);
        }
        let (rank, proved) = rank_of(a, &MView { r: m.r, c: c + 1, cells })?;
        if rank < c + 1 {
            return proved.then_some(c);
        }
    }
    Some(m.c)
}

/// A count-and-link check of the elimination rows under one successful `RREF`, `RANK`, `DET`, `INV` or
/// `MAT_SOLVE` call: the number of `K_PIVOT` rows is the rank the answer claims (`n` for `INV` and a
/// non-zero `DET`, the leading independent columns for a zero one); the pivots are numbered 0, 1, 2... in strictly rising columns;
/// the first previous pivot is 1 and each later one is the pivot before it; every `K_BAREISS_UPDATE` names
/// the current pivot and previous pivot, sits off the pivot's row and column, takes its numerator from the
/// last `SUB` under it (or its one `MUL`), and its entry is that numerator divided by the previous pivot:
/// a `DIVMOD` under it, remainder 0, or, when the previous pivot is 1, the numerator itself. Rows removed
/// from the trace break the count or a link. This does not re-derive any value (the nested rows are
/// checked as calls elsewhere, and the answer by `check_matrix`).
fn elimination_rows_ok(a: &Arena, t: &Trace, c: &Calls, ci: usize) -> bool {
    let op = c.opcode[ci];
    if !matches!(op, OP_RREF | OP_RANK | OP_DET | OP_INV | OP_MAT_SOLVE | OP_MAT_EIGVECS) || c.status[ci] != ERR_NONE {
        return true;
    }
    // an answer for an oversize matrix is `check_call`'s to refuse
    let Some(av) = mview(a, c.args[ci][0]).filter(|m| within_cap(std::slice::from_ref(m))) else { return true };
    let n = a.kind.len() as u32;
    let first = c.first_step[ci] as usize;
    let end = first + c.step_count[ci] as usize;
    if end > t.kind.len() {
        return false;
    }
    let int_of = |v: u32| if v < n && is_int(a, v) { as_i128(a, v) } else { None };
    // the pivot count the answer implies (None where nothing is implied or cannot be judged)
    let want: Option<i128> = match op {
        OP_RANK => int_of(c.result[ci]),
        OP_RREF => int_of(c.aux[ci][0]),
        OP_INV => Some(av.r as i128),
        OP_MAT_EIGVECS => match mview(a, c.result[ci]) {
            Some(v) => Some(av.c as i128 - v.c as i128),
            None => return false,
        },
        OP_DET if av.r == 0 => Some(0),
        OP_DET => {
            if c.result[ci] >= n {
                return false;
            }
            if cell_zero(a, c.result[ci]) {
                // forward elimination stops at the first column with no pivot, so it found as many pivots
                // as there are leading independent columns
                leading_independent(a, &av).map(|k| k as i128)
            } else {
                Some(av.r as i128)
            }
        }
        _ => match int_of(c.aux[ci][0]) {
            Some(x) if x == SOLVE_UNIQUE as i128 => Some(av.c as i128),
            Some(x) if x == SOLVE_INFINITE as i128 => match mview(a, c.aux[ci][1]) {
                Some(nb) => Some(av.c as i128 - nb.c as i128),
                None => return false,
            },
            _ => None,
        },
    };
    // `MAT_EIGVECS` leaves the elimination to the `MAT_SOLVE` under it
    let solve = |&i: &usize| t.kind[i] == K_CALL && t.parent[i] as usize == first && t.ins[i][0] == OP_MAT_SOLVE as u32;
    let first = if op == OP_MAT_EIGVECS { (first + 1..end).find(solve).unwrap_or(first) } else { first };
    let mut pivots = 0usize;
    let mut last: Option<(u32, usize)> = None; // (pivot value, pivot column) of the last K_PIVOT
    let mut prev_of_last = NO_VALUE;
    let mut i = first + 1;
    while i < end {
        if t.parent[i] != first as u32 {
            i += 1;
            continue;
        }
        match t.kind[i] {
            K_PIVOT => {
                let [row, col, _] = t.ins[i];
                let [p, prev] = t.outs[i];
                if row as usize != pivots || p >= n || prev >= n {
                    return false;
                }
                match last {
                    None => {
                        if !cell_one(a, prev) {
                            return false;
                        }
                    }
                    Some((lp, lc)) => {
                        if !same_value(a, prev, lp) || col as usize <= lc {
                            return false;
                        }
                    }
                }
                last = Some((p, col as usize));
                prev_of_last = prev;
                pivots += 1;
            }
            K_BAREISS_UPDATE => {
                let Some((p, pc)) = last else { return false };
                let [num, div, pv] = t.ins[i];
                let entry = t.outs[i][0];
                if num >= n || div >= n || pv >= n || entry >= n {
                    return false;
                }
                let (row, col) = ((t.pos[i] >> 8) as usize, (t.pos[i] & 255) as usize);
                if !same_value(a, div, prev_of_last) || !same_value(a, pv, p) || row == pivots - 1 || col == pc {
                    return false;
                }
                // this update's own calls: rows after it whose parent is it
                let mut kids: Vec<usize> = Vec::new();
                let mut j = i + 1;
                while j < end && t.parent[j] != NO_PARENT && t.parent[j] >= i as u32 {
                    if t.parent[j] == i as u32 && t.kind[j] == K_CALL {
                        kids.push(j);
                    }
                    j += 1;
                }
                let of = |op: u16| kids.iter().copied().filter(move |&k| t.ins[k][0] == op as u32).collect::<Vec<_>>();
                let (muls, subs, divs) = (of(OP_MUL), of(OP_SUB), of(OP_DIVMOD));
                let sv = |x: u32, y: u32| x < n && y < n && same_value(a, x, y);
                let numerator_ok = match (muls.len(), subs.len()) {
                    (1, 0) => sv(t.outs[muls[0]][0], num),
                    (_, 1) if !muls.is_empty() => {
                        let s = subs[0];
                        sv(t.outs[s][0], num)
                            && sv(t.ins[s][2], t.outs[muls[muls.len() - 1]][0])
                            && (muls.len() < 2 || sv(t.ins[s][1], t.outs[muls[0]][0]))
                    }
                    _ => false,
                };
                if !numerator_ok {
                    return false;
                }
                let division_ok = if cell_one(a, div) {
                    divs.is_empty() && sv(entry, num)
                } else {
                    divs.len() == 1 && {
                        let d = divs[0];
                        sv(t.ins[d][1], num)
                            && sv(t.ins[d][2], div)
                            && sv(t.outs[d][0], entry)
                            && t.outs[d][1] < n
                            && is_int(a, t.outs[d][1])
                            && a.sign[t.outs[d][1] as usize] == 0
                    }
                };
                if !division_ok {
                    return false;
                }
            }
            _ => {}
        }
        i += 1;
    }
    want.map_or(true, |w| pivots as i128 == w)
}

// ------------------------------------------------------------------ the trace-level checker

/// The error code of each call row, from its first ERROR child (the one the explanation prints).
fn row_errors(t: &Trace) -> Vec<u8> {
    let mut err = vec![0u8; t.kind.len()];
    for i in (0..t.kind.len()).rev() {
        let p = t.parent[i] as usize;
        if t.kind[i] == K_ERROR && p < err.len() {
            err[p] = u8::try_from(t.ins[i][0]).unwrap_or(u8::MAX);
        }
    }
    err
}

/// Re-checks everything a run recorded, from the arena: every top-level call by `check_call`, and
/// every nested CALL row (a `MUL` inside a `DIVMOD`, a `RAT_REDUCE` under a matrix answer) as a call of its
/// own, plus the new elimination rows: a Bareiss update's entry times its divisor is its numerator, each
/// division under an update leaves remainder 0, a pivot is non-zero, a swap exchanges two rows. It never
/// trusts a row for being in the trace.
///
/// Returns `V_WRONG` for the first disagreement, else `V_ERROR_UNCHECKED` if some call or row could not
/// be recomputed (a refused `TooLarge`, a row an aborted call left unfinished), else `V_PASS`; an error
/// the checker confirms counts as a pass, as in `check_call`.
///
/// Not checked: an `EVAL_EXPR` call, so its trace is `V_ERROR_UNCHECKED` (the text is not in the trace; use `check_expr`).
/// In `POLY_REALROOTS` traces: a `K_NEWTON_POINT` row's own values, and the rule number (which rule
/// chose the point) in a `K_SPLIT_POINT` row. Neither can change an answer, but neither is verified.
///
/// Every number a row or a call record holds is untrusted: an impossible one is judged, never a panic.
pub fn check_trace(a: &Arena, t: &Trace, c: &Calls) -> u8 {
    bounded(|| judge_trace(a, t, c))
}

/// The `aux` of a nested call. Its row keeps only the first value; the two calls that need a second one have it in another row:
/// `POLY_FACTOR` its content, in the `POLY_CONTENT` row it begins with, and `MAT_SOLVE` its null space, the answer of `MAT_EIGVECS`.
fn nested_aux(t: &Trace, i: usize) -> [u32; 4] {
    let (op, above) = (t.ins[i][0], t.parent[i] as usize);
    let second = if op == OP_POLY_FACTOR as u32 && t.parent.get(i + 1) == Some(&(i as u32)) && t.ins[i + 1][0] == OP_POLY_CONTENT as u32 {
        t.outs[i + 1][1]
    } else if op == OP_MAT_SOLVE as u32 && above < i && t.kind[above] == K_CALL && t.ins[above][0] == OP_MAT_EIGVECS as u32 {
        t.outs[above][0]
    } else {
        NO_VALUE
    };
    [t.outs[i][1], second, NO_VALUE, NO_VALUE]
}

/// A nested `GCD` row keeps the gcd and the first cofactor: both are worked out again.
fn nested_int_gcd_verdict([x, y]: [u32; 2], [g, u]: [u32; 2], a: &Arena) -> u8 {
    if ![x, y, g, u].iter().all(|&v| is_int(a, v) && normal(a, v)) {
        return V_WRONG;
    }
    let [x, y, g, u] = [x, y, g, u].map(|v| Big::of_int(a, v));
    let ok = !g.neg && g.mul(&u) == x && gcd_limbs(x.mag, y.mag) == g.mag;
    if ok { V_PASS } else { V_WRONG }
}

fn judge_trace(a: &Arena, t: &Trace, c: &Calls) -> u8 {
    let rows = t.kind.len();
    // a row comes after its parent; everything below indexes by `parent` and walks up it
    if (0..rows).any(|i| t.parent[i] != NO_PARENT && t.parent[i] as usize >= i) {
        return V_WRONG;
    }
    let n = a.kind.len() as u32;
    let mut unchecked = false;
    // a call whose pass was a residue check, not a proof; the trace then reports the weaker verdict
    let mut residue_only = false;
    // a nested POLY_GCD row that is only divisor-checked
    let mut divisor_only = false;
    // a POLY_FACTOR answer with a factor proved neither irreducible nor reducible
    let mut irred_unproved = false;
    let err = row_errors(t);
    let valid = |v: u32| v < n;
    // the explanation is printed from the top-level call rows, so each is its call record, and there is no other
    let tops = (0..rows).filter(|&i| t.parent[i] == NO_PARENT && t.kind[i] == K_CALL);
    let printed = tops.eq(c.first_step.iter().map(|&i| i as usize))
        && (0..c.opcode.len()).all(|k| {
            let i = c.first_step[k] as usize;
            let [op, x, y] = t.ins[i];
            let want = if c.status[k] == ERR_NONE { [c.result[k], c.aux[k][0]] } else { [NO_VALUE; 2] };
            op == c.opcode[k] as u32 && [x, y] == c.args[k][..2] && t.outs[i] == want && err[i] == c.status[k]
        });
    if !printed {
        return V_WRONG;
    }
    for i in 0..c.opcode.len() {
        if !elimination_rows_ok(a, t, c, i) {
            return V_WRONG;
        }
        match check_call(c.opcode[i], c.args[i], c.result[i], c.aux[i], c.status[i], a) {
            V_WRONG => return V_WRONG,
            V_ERROR_UNCHECKED => unchecked = true,
            V_RESIDUE_CHECKED => residue_only = true,
            V_DIVISOR_CHECKED => divisor_only = true,
            V_IRRED_UNPROVED => irred_unproved = true,
            _ => {}
        }
    }
    for i in 0..rows {
        let (ins, outs) = (t.ins[i], t.outs[i]);
        let parent_kind = if t.parent[i] == NO_PARENT { None } else { Some(t.kind[t.parent[i] as usize]) };
        match t.kind[i] {
            K_CALL if parent_kind.is_some() => {
                let op = u16::try_from(ins[0]).unwrap_or(u16::MAX);
                let status = err[i];
                if status == ERR_NONE && outs[0] == NO_VALUE {
                    unchecked = true;
                    continue;
                }
                let aux = nested_aux(t, i);
                // a nested GCD's row holds one cofactor only: checked by what the row shows
                let v = if op == OP_GCD && status == ERR_NONE {
                    nested_int_gcd_verdict([ins[1], ins[2]], outs, a)
                } else if op == OP_POLY_GCD && status == ERR_NONE {
                    nested_gcd_verdict([ins[1], ins[2], NO_VALUE], outs[0], outs[1], a)
                } else {
                    check_call(op, [ins[1], ins[2], NO_VALUE], outs[0], aux, status, a)
                };
                match v {
                    V_WRONG => return V_WRONG,
                    V_ERROR_UNCHECKED => unchecked = true,
                    V_RESIDUE_CHECKED => residue_only = true,
                    V_DIVISOR_CHECKED => divisor_only = true,
                    V_IRRED_UNPROVED => irred_unproved = true,
                    _ => {}
                }
                // a division under a Bareiss update is exact
                if op == OP_DIVMOD
                    && parent_kind == Some(K_BAREISS_UPDATE)
                    && status == ERR_NONE
                    && (!valid(outs[1]) || !is_int(a, outs[1]) || a.sign[outs[1] as usize] != 0)
                {
                    return V_WRONG;
                }
            }
            K_BAREISS_UPDATE => {
                let (num, div, entry) = (ins[0], ins[1], outs[0]);
                if num == NO_VALUE {
                    unchecked = true;
                    continue;
                }
                if !valid(num) || !valid(div) || !valid(entry) || !is_int(a, num) || !is_int(a, div) || !is_int(a, entry) {
                    return V_WRONG;
                }
                if a.sign[div as usize] == 0 || ![num, div, entry].iter().all(|&v| normal(a, v)) {
                    return V_WRONG;
                }
                if Big::of_int(a, entry).mul(&Big::of_int(a, div)) != Big::of_int(a, num) {
                    return V_WRONG;
                }
            }
            K_PIVOT => {
                if !valid(outs[0]) || !is_int(a, outs[0]) || a.sign[outs[0] as usize] == 0 {
                    return V_WRONG;
                }
            }
            K_ROW_SWAP => {
                if ins[0] == ins[1] {
                    return V_WRONG;
                }
            }
            K_RREF_SCALE => {
                if ins[1] != NO_VALUE && (!valid(ins[1]) || !is_int(a, ins[1]) || a.sign[ins[1] as usize] == 0) {
                    return V_WRONG;
                }
            }
            // a mod-p micro-op: recomputed from its parent's p; every value below p
            K_MODP_STEP => {
                let par = t.parent[i];
                if par == NO_PARENT || t.kind[par as usize] != K_MODP_POLY {
                    return V_WRONG;
                }
                let p = t.ins[par as usize][0] as u64;
                if p < 3 || p % 2 == 0 {
                    return V_WRONG;
                }
                let (x, y, acc, r) = (ins[0] as u64, ins[1] as u64, ins[2] as u64, outs[0] as u64);
                let ok = match t.pos[i] {
                    0 => x < p && y < p && acc < p && r == (acc + x * y) % p,
                    1 => x < p && y < p && acc < p && r == (acc + p - x * y % p) % p,
                    2 => x > 0 && x < p && r < p && x * r % p == 1,
                    _ => false,
                };
                if !ok {
                    return V_WRONG;
                }
            }
            // A coefficient-bound drop or stop: the bound is recomputed from h by the checker's own arithmetic, and the
            // coefficient must be past it. h is the recombination's own h (its K_RECOMBINE row's outs[1], tied by `recombine_chain`)
            K_COEFF_BOUND => {
                let par = t.parent[i];
                if par == NO_PARENT || (par as usize) >= rows || !valid(ins[2]) {
                    return V_WRONG;
                }
                let par = par as usize;
                // the K_RECOMBINE row it belongs to: its parent (pos 0) or its division row's parent (pos 1)
                let rec = match t.pos[i] {
                    0 if t.kind[par] == K_RECOMBINE && t.ins[par][2] == 4 && ins[0] != NO_VALUE => par,
                    1 if t.kind[par] == K_POLY_DIV_STEP && ins[0] == NO_VALUE => {
                        let g = t.parent[par];
                        if g == NO_PARENT || t.kind[g as usize] != K_RECOMBINE || t.ins[g as usize][2] != 2 {
                            return V_WRONG;
                        }
                        // the coefficient is the division row's quotient coefficient (traced, so not coarse)
                        if t.outs[par][0] != outs[0] {
                            return V_WRONG;
                        }
                        g as usize
                    }
                    _ => return V_WRONG,
                };
                if !valid(outs[0]) || !valid(outs[1]) || !is_int(a, outs[0]) || !is_int(a, outs[1]) {
                    return V_WRONG;
                }
                let rh = t.outs[rec][1];
                if rh == NO_VALUE || !valid(rh) || !same_poly(a, rh, ins[2]) {
                    return V_WRONG;
                }
                let Some(hv) = psmall(a, ins[2]) else { return V_WRONG };
                let n = hv.es.first().copied().unwrap_or(0);
                let m = ins[1];
                if m == 0 || m >= n || (ins[0] != NO_VALUE && ins[0] > m) {
                    return V_WRONG;
                }
                match t.pos[i] {
                    // the candidate's degree is coarse, but the tested side never exceeds half of h
                    0 if 2 * m > n => return V_WRONG,
                    // the cofactor's degree: deg h − deg pp(G), pp(G) the subset row's traced primitive part
                    1 => {
                        let Some(g) = psmall(a, t.outs[rec][0]) else { return V_WRONG };
                        if g.es.first().copied().unwrap_or(0) + m != n {
                            return V_WRONG;
                        }
                    }
                    _ => {}
                }
                let j = if ins[0] == NO_VALUE { None } else { Some(ins[0] as u64) };
                let b = fac_coeff_bound(a, &hv, m as u64, j);
                let c = Big::of_int(a, outs[0]);
                if Big::of_int(a, outs[1]) != b || cmp_limbs(&c.mag, &b.mag) != Ordering::Greater {
                    return V_WRONG;
                }
            }
            _ => {}
        }
    }
    if !recombine_chain(a, t) || !realroots::rows_ok(a, t, c) || !eigen::rows_ok(a, t) {
        return V_WRONG;
    }
    match calc::rows(a, t) {
        V_PASS => {}
        V_WRONG => return V_WRONG,
        _ => unchecked = true,
    }
    if unchecked {
        V_ERROR_UNCHECKED
    } else if irred_unproved {
        V_IRRED_UNPROVED
    } else if residue_only {
        V_RESIDUE_CHECKED
    } else if divisor_only {
        V_DIVISOR_CHECKED
    } else {
        V_PASS
    }
}

// ------------------------------------------------------------------ polynomials
//
// The checker reads polynomial rows itself (cells and exponents), checks the arguments (a bad argument first, then a zero divisor, then too large), the
// result's canonical form exactly (gcd by `gcd_limbs`), and each identity coefficient by coefficient modulo the primes
// of `exact_primes`. The height bound: with every denominator cleared (L = their product, at most 2^den_bits), each
// coefficient of the difference times L is an integer of at most `den_bits + term_bits` bits (plus the few bits a sum
// of terms adds); primes whose product exceeds twice that make agreement a proof (`V_PASS`). Fewer primes that all
// agree give `V_RESIDUE_CHECKED`; no usable prime gives `V_ERROR_UNCHECKED`.

struct PView {
    es: Vec<u32>,
    cs: Vec<u32>,
}

fn pview(a: &Arena, v: u32) -> Option<PView> {
    if v as usize >= a.kind.len() || a.kind[v as usize] != KIND_POLY || a.num[v as usize] != 1 {
        return None;
    }
    let (co, l, eo) = (a.off[v as usize] as usize, a.len[v as usize] as usize, a.den[v as usize] as usize);
    if co + l > a.cells.len() || eo + l > a.exps.len() {
        return None;
    }
    spend(l);
    Some(PView { cs: a.cells[co..co + l].to_vec(), es: a.exps[eo..eo + l].to_vec() })
}

fn cell_nonzero(a: &Arena, x: u32) -> bool {
    let (n, _) = frac(a, x);
    !ds(a, n).is_empty()
}

/// A rational coefficient's parts within 38 digits are reduced with a denominator above 1; longer parts are not judged
/// here (they are over the cap, `poly_over_cap`). The engine applies the same rule.
fn pcoef_canonical(a: &Arena, x: u32) -> bool {
    if a.kind[x as usize] != KIND_RAT {
        return true;
    }
    let (nu, de) = (a.num[x as usize], a.den[x as usize]);
    if ds(a, nu).len() > 38 || ds(a, de).len() > 38 {
        return true;
    }
    ds(a, de) != [1u8] && gcd_limbs(limbs_of(ds(a, nu)), limbs_of(ds(a, de))) == vec![1u32]
}

/// An argument a polynomial operation accepts: one variable, exponents strictly decreasing, every coefficient a non-zero number
/// in canonical form.
fn parg(a: &Arena, v: u32) -> Option<PView> {
    let p = pview(a, v)?;
    let ok = p.es.windows(2).all(|w| w[0] > w[1])
        && p.cs.iter().all(|&x| mcell_ok(a, x) && cell_nonzero(a, x) && pcoef_canonical(a, x));
    if ok {
        Some(p)
    } else {
        None
    }
}

/// The largest degree the engine answers with or for, at any cap.
const MAX_DEGREE: u32 = 64;

/// A polynomial of an answer, or of a row that only a running call writes. Its degree is checked before anything is laid out by
/// degree or exponents are added: a refused call's argument may be x^4000000000, and a forged index can pick it.
fn psmall(a: &Arena, v: u32) -> Option<PView> {
    parg(a, v).filter(|p| p.es.first().map_or(true, |&d| d <= MAX_DEGREE))
}

/// The engine's caps, restated for a call's coefficients: the largest part in digits (`d`), whether any coefficient is rational,
/// and whether the divisor is monic (its leading coefficient the integer 1 or -1).
fn poly_over_cap(op: u16, args: [u32; 3], a: &Arena) -> bool {
    let empty = || Some(PView { es: Vec::new(), cs: Vec::new() });
    let g = if is_unary_poly_op(op) { empty() } else { pview(a, args[1]) };
    let (Some(f), Some(g)) = (pview(a, args[0]), g) else { return false };
    let mut d = 0usize;
    let mut rat = false;
    for &x in f.cs.iter().chain(g.cs.iter()) {
        let (nu, de) = frac(a, x);
        d = d.max(ds(a, nu).len());
        if let Some(de) = de {
            rat = true;
            d = d.max(ds(a, de).len());
            if ds(a, nu).len() > 38 || ds(a, de).len() > 38 {
                return true;
            }
        }
    }
    // Above the measured tiers (20 digits) the step cap is the backstop, and a long sum can pass
    // `max_digits` without a cap being involved, so a TooLarge there is not judged wrong
    if d > 20 {
        return true;
    }
    let deg = |p: &PView| p.es.first().copied().unwrap_or(0);
    let (df, dg) = (deg(&f), deg(&g));
    if df > MAX_DEGREE || dg > MAX_DEGREE {
        return true;
    }
    let tier = |c5: u32, c10: u32, c20: u32| if d <= 5 { c5 } else if d <= 10 { c10 } else { c20 };
    match op {
        OP_POLY_MUL if !f.cs.is_empty() && !g.cs.is_empty() => {
            let cap = if rat { tier(8, 4, 2) } else { tier(64, 64, 32) };
            df + dg > cap
        }
        OP_POLY_DIVMOD if !g.cs.is_empty() && df >= dg => {
            let lead = g.cs[0];
            let monic = is_int(a, lead) && ds(a, lead) == [1u8];
            let cap = if rat {
                tier(4, 2, 1)
            } else if monic {
                tier(32, 32, 16)
            } else {
                tier(8, 4, 2)
            };
            df > cap
        }
        // Measured: integer arguments only
        OP_POLY_PREM if !g.cs.is_empty() && df >= dg => df > tier(24, 16, 8),
        OP_POLY_EXQUO if !g.cs.is_empty() && df >= dg => df > tier(EXQUO_TIERS[0], EXQUO_TIERS[1], EXQUO_TIERS[2]),
        OP_POLY_CONTENT => df > if rat { tier(24, 12, 4) } else { 64 },
        // Measured, restated
        OP_POLY_GCD => {
            let c = if rat { GCD_TIERS_RAT } else { GCD_TIERS_INT };
            df.max(dg) > tier(c[0], c[1], c[2])
        }
        // Measured, restated
        OP_POLY_SQFREE => {
            let c = if rat { SQF_TIERS_RAT } else { SQF_TIERS_INT };
            df > tier(c[0], c[1], c[2])
        }
        // Measured, restated: the degree cap, then the size cap on g's ends, then N
        OP_POLY_RATROOTS => {
            let c = if rat { RR_TIERS_RAT } else { RR_TIERS_INT };
            df > tier(c[0], c[1], c[2]) || ratroots_size_or_count_over(a, &f)
        }
        // (measured), restated: the degree cap, then the prime rule
        OP_POLY_FACTOR => {
            let c = if rat { FAC_TIERS_RAT } else { FAC_TIERS_INT };
            let y = if rat { FAC_YUN_TIERS_RAT } else { FAC_YUN_TIERS_INT };
            df > tier(c[0], c[1], c[2]) || factor_refused(a, &f, tier(y[0], y[1], y[2]))
        }
        // Measured, restated
        OP_POLY_REALROOTS => {
            let c = if rat { realroots::TIERS_RAT } else { realroots::TIERS_INT };
            df > tier(c[0], c[1], c[2])
        }
        _ => false,
    }
}

fn poly_problem(op: u16, args: [u32; 3], a: &Arena) -> Option<u8> {
    let Some(f) = parg(a, args[0]) else { return Some(ERR_BAD_ARG) };
    if (OP_POLY_SQFREE..=OP_POLY_REALROOTS).contains(&op) && f.cs.is_empty() {
        return Some(ERR_BAD_ARG);
    }
    if is_unary_poly_op(op) {
        return None;
    }
    let Some(g) = parg(a, args[1]) else { return Some(ERR_BAD_ARG) };
    let int_only = op == OP_POLY_PREM || op == OP_POLY_EXQUO;
    if int_only && !f.cs.iter().chain(g.cs.iter()).all(|&x| is_int(a, x)) {
        return Some(ERR_BAD_ARG);
    }
    if (op == OP_POLY_DIVMOD || int_only) && g.cs.is_empty() {
        return Some(ERR_DIV_BY_ZERO);
    }
    None
}

/// A result in canonical form: an argument, and every coefficient an integer in normal form or a reduced rational
/// whose denominator is above 1.
fn pcanon(a: &Arena, v: u32) -> Option<PView> {
    let p = psmall(a, v)?;
    for &x in &p.cs {
        if a.kind[x as usize] == KIND_INT {
            if !normal(a, x) {
                return None;
            }
            continue;
        }
        let (nu, de) = (a.num[x as usize], a.den[x as usize]);
        if !normal(a, nu) || !normal(a, de) || ds(a, de) == [1u8] {
            return None;
        }
        if gcd_limbs(limbs_of(ds(a, nu)), limbs_of(ds(a, de))) != vec![1u32] {
            return None;
        }
    }
    Some(p)
}

/// Bits of a digit count: ceil(len * log2 10).
fn bits_of_len(len: usize) -> u64 {
    (len as u64 * 3322 + 999) / 1000
}

/// (numerator bits, denominator bits) of a coefficient cell.
fn cbits(a: &Arena, x: u32) -> (u64, u64) {
    let (n, d) = frac(a, x);
    (bits_of_len(ds(a, n).len()), d.map_or(0, |d| bits_of_len(ds(a, d).len())))
}

fn log2_ceil(n: usize) -> u64 {
    (usize::BITS - n.max(1).leading_zeros()) as u64
}

/// (largest numerator bits, sum of denominator bits) over a polynomial's coefficients.
fn pbits(a: &Arena, p: &PView) -> (u64, u64) {
    p.cs.iter().map(|&x| cbits(a, x)).fold((0, 0), |(m, s), (n, d)| (m.max(n), s + d))
}

/// Adds (or subtracts) v into the coefficient of degree e, mod pr.
fn acc_add(acc: &mut std::collections::BTreeMap<u32, u64>, e: u32, v: u64, neg: bool, pr: u64) {
    let c = acc.entry(e).or_insert(0);
    let v = v % pr;
    *c = if neg { (*c + pr - v) % pr } else { (*c + v) % pr };
}

/// The identity of each opcode, written as (sum of `plus`) + (sign) (product p*q) - (sum of `minus`) = 0:
/// ADD f + g - z; SUB f - g - z; MUL f*g - z; DIVMOD f - q*g - r.
fn check_poly(op: u16, args: [u32; 3], res: u32, aux: [u32; 4], a: &Arena) -> u8 {
    if op >= OP_POLY_PREM {
        return check_poly_op(op, args, res, aux, a);
    }
    let (Some(f), Some(g)) = (psmall(a, args[0]), psmall(a, args[1])) else { return V_WRONG };
    let Some(z) = pcanon(a, res) else { return V_WRONG };
    let r = if op == OP_POLY_DIVMOD {
        let Some(rr) = pcanon(a, aux[0]) else { return V_WRONG };
        if let (Some(&dr), Some(&dg)) = (rr.es.first(), g.es.first()) {
            if dr >= dg {
                return V_WRONG;
            }
        }
        Some(rr)
    } else {
        None
    };
    let (plus, minus, prod, prod_neg): (Vec<&PView>, Vec<&PView>, Option<(&PView, &PView)>, bool) = match op {
        OP_POLY_ADD => (vec![&f, &g], vec![&z], None, false),
        OP_POLY_SUB => (vec![&f], vec![&g, &z], None, false),
        OP_POLY_MUL => (vec![], vec![&z], Some((&f, &g)), false),
        OP_POLY_DIVMOD => (vec![&f], vec![r.as_ref().unwrap()], Some((&z, &g)), true),
        _ => return V_WRONG,
    };
    // the height bound
    let (mut den_bits, mut term_bits) = (0u64, 0u64);
    for p in plus.iter().chain(minus.iter()) {
        let (m, d) = pbits(a, p);
        term_bits = term_bits.max(m);
        den_bits += d;
    }
    if let Some((p, q)) = prod {
        let ((mp, dp), (mq, dq)) = (pbits(a, p), pbits(a, q));
        den_bits += dp + dq;
        term_bits = term_bits.max(mp + mq + log2_ceil(p.cs.len().min(q.cs.len())));
    }
    let need = den_bits + term_bits + log2_ceil(plus.len() + minus.len() + 2) + 2;
    let mut lists: Vec<&[u32]> = plus.iter().chain(minus.iter()).map(|p| p.cs.as_slice()).collect();
    if let Some((p, q)) = prod {
        lists.push(&p.cs);
        lists.push(&q.cs);
    }
    let (ps, enough) = exact_primes(a, &lists, need);
    if ps.is_empty() {
        return V_ERROR_UNCHECKED;
    }
    for &pr in &ps {
        let mut acc: std::collections::BTreeMap<u32, u64> = std::collections::BTreeMap::new();
        for p in &plus {
            for (k, &x) in p.cs.iter().enumerate() {
                acc_add(&mut acc, p.es[k], cell_res(a, x, pr).unwrap_or(0), false, pr);
            }
        }
        for p in &minus {
            for (k, &x) in p.cs.iter().enumerate() {
                acc_add(&mut acc, p.es[k], cell_res(a, x, pr).unwrap_or(0), true, pr);
            }
        }
        if let Some((p, q)) = prod {
            for (i, &x) in p.cs.iter().enumerate() {
                for (j, &y) in q.cs.iter().enumerate() {
                    let v = mm(cell_res(a, x, pr).unwrap_or(0), cell_res(a, y, pr).unwrap_or(0), pr);
                    acc_add(&mut acc, p.es[i] + q.es[j], v, prod_neg, pr);
                }
            }
        }
        if acc.values().any(|&c| c != 0) {
            return V_WRONG;
        }
    }
    if enough {
        V_PASS
    } else {
        V_RESIDUE_CHECKED
    }
}

// ------------------------------------------------------------------ the identity checks
//
// One identity routine for every operation: a sum of terms, each a polynomial (optionally times a second
// polynomial, optionally times a scalar to a power, optionally differentiated), signed, must vanish. The height bound is: denominators cleared (their bits summed, a scalar's counted per power), the largest term's bits, a few bits
// for the sum; `exact_primes` then gives a proof (`V_PASS`) or a residue check (`V_RESIDUE_CHECKED`).

struct ITerm<'a> {
    p: &'a PView,
    q: Option<&'a PView>,
    scale: Option<(u32, u32)>,
    neg: bool,
    deriv: bool,
}

fn identity_verdict(a: &Arena, ts: &[ITerm]) -> u8 {
    let (mut den_bits, mut term_bits) = (0u64, 0u64);
    let mut scales: Vec<u32> = Vec::new();
    for t in ts {
        let (mut m, mut d) = pbits(a, t.p);
        if let Some(q) = t.q {
            let (mq, dq) = pbits(a, q);
            m += mq + log2_ceil(t.p.cs.len().min(q.cs.len()));
            d += dq;
        }
        if let Some((s, k)) = t.scale {
            let (ms, dsb) = cbits(a, s);
            m += ms * k as u64;
            d += dsb * k as u64;
            scales.push(s);
        }
        if t.deriv {
            // the largest exponent's bits
            m += log2_ceil(t.p.es.first().copied().unwrap_or(0) as usize + 1);
        }
        term_bits = term_bits.max(m);
        den_bits += d;
    }
    let mut lists: Vec<&[u32]> = Vec::new();
    for t in ts {
        lists.push(&t.p.cs);
        if let Some(q) = t.q {
            lists.push(&q.cs);
        }
    }
    lists.push(&scales);
    let need = den_bits + term_bits + log2_ceil(ts.len() + 2) + 2;
    let (ps, enough) = exact_primes(a, &lists, need);
    if ps.is_empty() {
        return V_ERROR_UNCHECKED;
    }
    for &pr in &ps {
        let mut acc: std::collections::BTreeMap<u32, u64> = std::collections::BTreeMap::new();
        for t in ts {
            let sc = t.scale.map_or(1 % pr, |(s, k)| pw(cell_res(a, s, pr).unwrap_or(0), k as u64, pr));
            match t.q {
                None => {
                    for (i, &x) in t.p.cs.iter().enumerate() {
                        let e = t.p.es[i];
                        let mut v = mm(cell_res(a, x, pr).unwrap_or(0), sc, pr);
                        let mut ee = e;
                        if t.deriv {
                            if e == 0 {
                                continue;
                            }
                            v = mm(v, e as u64 % pr, pr);
                            ee = e - 1;
                        }
                        acc_add(&mut acc, ee, v, t.neg, pr);
                    }
                }
                Some(q) => {
                    for (i, &x) in t.p.cs.iter().enumerate() {
                        for (j, &y) in q.cs.iter().enumerate() {
                            let v = mm(mm(cell_res(a, x, pr).unwrap_or(0), cell_res(a, y, pr).unwrap_or(0), pr), sc, pr);
                            acc_add(&mut acc, t.p.es[i] + q.es[j], v, t.neg, pr);
                        }
                    }
                }
            }
        }
        if acc.values().any(|&c| c != 0) {
            return V_WRONG;
        }
    }
    if enough {
        V_PASS
    } else {
        V_RESIDUE_CHECKED
    }
}

/// A scalar result in canonical form, exactly: an integer in normal form, or a
/// rational with normal parts, a denominator above 1 and gcd 1.
fn ccanon(a: &Arena, x: u32) -> bool {
    if a.kind[x as usize] == KIND_INT {
        return normal(a, x);
    }
    let (nu, de) = (a.num[x as usize], a.den[x as usize]);
    normal(a, nu) && normal(a, de) && ds(a, de) != [1u8] && gcd_limbs(limbs_of(ds(a, nu)), limbs_of(ds(a, de))) == vec![1u32]
}

/// `POLY_GCD`'s caps by tier, restated (the checker keeps its own copy).
const GCD_TIERS_INT: [u32; 3] = [7, 5, 3];
const GCD_TIERS_RAT: [u32; 3] = [4, 3, 3];

/// `POLY_SQFREE`'s caps by tier, restated.
const SQF_TIERS_INT: [u32; 3] = [9, 6, 5];
const SQF_TIERS_RAT: [u32; 3] = [4, 3, 2];

/// x / y for limb vectors when y divides x (shift and subtract); used for the lcm of denominators.
fn div_exact_limbs(x: &[u32], y: &[u32]) -> Vec<u32> {
    let bits = |v: &[u32]| if v.is_empty() { 0 } else { (v.len() as u64 - 1) * 32 + (32 - v[v.len() - 1].leading_zeros()) as u64 };
    let (bx, by) = (bits(x), bits(y));
    let mut rem = x.to_vec();
    let mut q: Vec<u32> = Vec::new();
    if by == 0 || bx < by {
        return q;
    }
    for k in (0..=(bx - by)).rev() {
        spend(2 * x.len() + 50);
        let mut t = y.to_vec();
        shl_limbs(&mut t, k);
        if cmp_limbs(&rem, &t) != Ordering::Less {
            sub_limbs(&mut rem, &t);
            let w = (k / 32) as usize;
            if q.len() <= w {
                q.resize(w + 1, 0);
            }
            q[w] |= 1 << (k % 32);
        }
    }
    trim(&mut q);
    q
}

/// Bits of the lcm of a polynomial's denominators, exactly.
fn lcm_den_bits(a: &Arena, p: &PView) -> u64 {
    let mut l: Vec<u32> = vec![1];
    for &x in &p.cs {
        if let (_, Some(d)) = frac(a, x) {
            let dl = limbs_of(ds(a, d));
            let g = gcd_limbs(l.clone(), dl.clone());
            l = mul_limbs(&l, &div_exact_limbs(&dl, &g));
        }
    }
    (l.len() as u64 - 1) * 32 + (32 - l[l.len() - 1].leading_zeros()) as u64
}

/// The degree of gcd(x, y) over F_p, for nonzero coefficient vectors indexed by exponent (plain Euclid, inverses by
/// Fermat).
pub(crate) fn gcd_degree_mod(mut x: Vec<u64>, mut y: Vec<u64>, pr: u64) -> usize {
    let trim0 = |v: &mut Vec<u64>| {
        while v.last() == Some(&0) {
            v.pop();
        }
    };
    trim0(&mut x);
    trim0(&mut y);
    loop {
        if y.is_empty() {
            return x.len().saturating_sub(1);
        }
        let inv = pw(*y.last().unwrap(), pr - 2, pr);
        spend(1_000 + 20 * x.len() * y.len());
        while x.len() >= y.len() {
            let t = mm(*x.last().unwrap(), inv, pr);
            let shift = x.len() - y.len();
            for (i, &c) in y.iter().enumerate() {
                x[shift + i] = sb(x[shift + i], mm(t, c, pr), pr);
            }
            trim0(&mut x);
        }
        std::mem::swap(&mut x, &mut y);
    }
}

/// Whether the polynomials u and v (both of degree >= 1) are coprime, judged mod p:
/// - a prime p dividing no denominator and neither leading coefficient: Res(ũ, ṽ) ≢ 0 (mod p) exactly when
/// gcd(u mod p, v mod p) has degree 0 (ũ, ṽ the denominator-cleared polynomials);
/// - one such prime with degree 0 proves Res ≠ 0, so coprime: `(Some(true), Some(p))`;
/// - every such prime used with a nonconstant gcd, and their product past 2^(H+1) with H the bits of Hadamard's bound
/// deg v·(b_num(u) + b_lcm(u) + bitlen(deg u + 1)) + deg u·(b_num(v) + b_lcm(v) + bitlen(deg v + 1)), proves Res = 0:
/// `(Some(false), Some(last p))`;
/// - otherwise (past the 64-prime budget) `(None, None)`.
pub fn gcd_coprime_modp(a: &Arena, u: u32, v: u32) -> (Option<bool>, Option<u64>) {
    let (Some(pu), Some(pv)) = (psmall(a, u), psmall(a, v)) else { return (None, None) };
    coprime_views(a, &pu, false, &pv, false)
}

/// One side of the coprimality test: its degree, the bits of its Hadamard factor, and its dense residues mod p (indexed
/// by exponent; None where a denominator vanishes mod p). `deriv` takes the derivative of p, formed mod p as e·c,
/// since a_i′ has no arena row.
fn coprime_side(a: &Arena, p: &PView, deriv: bool) -> Option<(u32, u64)> {
    let d0 = *p.es.first()?;
    let d = if deriv { d0.checked_sub(1)? } else { d0 };
    let num = p.cs.iter().map(|&x| bits_of_len(ds(a, frac(a, x).0).len())).max().unwrap_or(0);
    // a derivative's coefficients are at most deg·|c|
    let extra = if deriv { log2_ceil(d0 as usize + 1) } else { 0 };
    Some((d, num + extra + lcm_den_bits(a, p) + log2_ceil(d as usize + 1)))
}

fn dense_res(a: &Arena, p: &PView, deriv: bool, pr: u64) -> Option<Vec<u64>> {
    let d0 = *p.es.first()? as usize;
    let mut x = vec![0u64; d0 + 1];
    for (k, &e) in p.es.iter().enumerate() {
        x[e as usize] = cell_res(a, p.cs[k], pr)?;
    }
    if deriv {
        let mut y = vec![0u64; d0.max(1)];
        for e in 1..=d0 {
            y[e - 1] = mm(x[e], e as u64 % pr, pr);
        }
        Some(y)
    } else {
        Some(x)
    }
}

/// `gcd_coprime_modp` on views, either side optionally differentiated (for the pair (a_i, a_i′)).
/// The rule "p divides neither leading coefficient" keeps both degrees mod p; for a derivative it excludes p | deg a_i,
/// since lc(a_i′) = deg a_i·lc(a_i).
fn coprime_views(a: &Arena, pu: &PView, du_deriv: bool, pv: &PView, dv_deriv: bool) -> (Option<bool>, Option<u64>) {
    let (Some((du, su)), Some((dv, sv))) = (coprime_side(a, pu, du_deriv), coprime_side(a, pv, dv_deriv)) else { return (None, None) };
    if du == 0 || dv == 0 {
        return (Some(true), None);
    }
    let need = dv as u64 * su + du as u64 * sv + 1;
    let mut have = 0u64;
    for &pr in PRIMES.iter().chain(extra_primes().iter()) {
        let (Some(xu), Some(xv)) = (dense_res(a, pu, du_deriv, pr), dense_res(a, pv, dv_deriv, pr)) else {
            continue;
        };
        if xu[du as usize] == 0 || xv[dv as usize] == 0 {
            continue;
        }
        if gcd_degree_mod(xu, xv, pr) == 0 {
            return (Some(true), Some(pr));
        }
        have += 63 - pr.leading_zeros() as u64;
        if have > need {
            return (Some(false), Some(pr));
        }
    }
    (None, None)
}

/// The elements of a list row, read through the checker's own view: None unless the row is a list whose
/// elements are in range and are not lists.
fn lview(a: &Arena, v: u32) -> Option<Vec<u32>> {
    if v as usize >= a.kind.len() || a.kind[v as usize] != KIND_LIST {
        return None;
    }
    let (o, l) = (a.off[v as usize] as usize, a.len[v as usize] as usize);
    if o + l > a.cells.len() {
        return None;
    }
    spend(l);
    let items = a.cells[o..o + l].to_vec();
    if items.iter().all(|&x| (x as usize) < a.kind.len() && a.kind[x as usize] != KIND_LIST) {
        Some(items)
    } else {
        None
    }
}

/// Dense product of two polynomials mod p.
fn mul_dense(x: &[u64], y: &[u64], pr: u64) -> Vec<u64> {
    spend(20 * x.len() * y.len());
    let mut out = vec![0u64; x.len() + y.len() - 1];
    for (i, &xi) in x.iter().enumerate() {
        if xi == 0 {
            continue;
        }
        for (j, &yj) in y.iter().enumerate() {
            out[i + j] = ad(out[i + j], mm(xi, yj, pr), pr);
        }
    }
    out
}

/// One factor of a product-form identity: an integer polynomial row, or the linear factor d·x − n of a rational root n/d
/// (d = 1 for an integer root), which has no arena row.
enum Fac<'a> {
    Poly(&'a PView, u64),
    Lin { num: u32, den: Option<u32>, e: u64 },
}

impl Fac<'_> {
    fn deg(&self) -> u64 {
        match self {
            Fac::Poly(p, _) => p.es.first().copied().unwrap_or(0) as u64,
            Fac::Lin { .. } => 1,
        }
    }
    fn exp(&self) -> u64 {
        match self {
            Fac::Poly(_, e) | Fac::Lin { e, .. } => *e,
        }
    }
    /// Bits of ‖F‖₁: its largest coefficient's bits plus bitlen(its term count).
    fn l1_bits(&self, a: &Arena) -> u64 {
        match self {
            Fac::Poly(p, _) => pbits(a, p).0 + log2_ceil(p.cs.len()),
            Fac::Lin { num, den, .. } => {
                let bd = den.map_or(1, |d| bits_of_len(ds(a, d).len()));
                bits_of_len(ds(a, *num).len()).max(bd) + 1
            }
        }
    }
    /// Dense residues mod p, indexed by exponent.
    fn res(&self, a: &Arena, pr: u64) -> Option<Vec<u64>> {
        match self {
            Fac::Poly(p, _) => dense_res(a, p, false, pr),
            Fac::Lin { num, den, .. } => Some(vec![sb(0, residue(a, *num, pr), pr), den.map_or(1 % pr, |d| residue(a, d, pr))]),
        }
    }
    /// Exact coefficients, indexed by exponent.
    fn big(&self, a: &Arena) -> Vec<Big> {
        match self {
            Fac::Poly(p, _) => {
                let d0 = p.es.first().copied().unwrap_or(0) as usize;
                let mut v = vec![Big::zero(); d0 + 1];
                for (k, &e) in p.es.iter().enumerate() {
                    v[e as usize] = Big::of_int(a, p.cs[k]);
                }
                v
            }
            Fac::Lin { num, den, .. } => vec![Big::of_int(a, *num).neg(), den.map_or(Big::of_u64(1), |d| Big::of_int(a, d))],
        }
    }
}

/// A signed big integer for the checker's exact steps: a sign and base-2^32 limbs, least
/// significant first, no high zero limbs; zero has no limbs and is never negative.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Big {
    neg: bool,
    mag: Vec<u32>,
}

fn add_limbs(x: &[u32], y: &[u32]) -> Vec<u32> {
    spend(x.len() + y.len());
    let mut out = Vec::with_capacity(x.len().max(y.len()) + 1);
    let mut carry = 0u64;
    for i in 0..x.len().max(y.len()) {
        let t = x.get(i).copied().unwrap_or(0) as u64 + y.get(i).copied().unwrap_or(0) as u64 + carry;
        out.push(t as u32);
        carry = t >> 32;
    }
    if carry > 0 {
        out.push(carry as u32);
    }
    trim(&mut out);
    out
}

impl Big {
    pub fn zero() -> Big {
        Big { neg: false, mag: Vec::new() }
    }
    pub fn of_u64(x: u64) -> Big {
        let mut mag = vec![x as u32, (x >> 32) as u32];
        trim(&mut mag);
        Big { neg: false, mag }
    }
    pub fn of_i64(x: i64) -> Big {
        let b = Big::of_u64(x.unsigned_abs());
        if x < 0 {
            b.neg()
        } else {
            b
        }
    }
    /// From decimal digits, least significant first.
    pub fn of_digits(digits: &[u8]) -> Big {
        let mut mag = limbs_of(digits);
        trim(&mut mag);
        Big { neg: false, mag }
    }
    /// A number row as numerator and denominator.
    pub(crate) fn of_number(a: &Arena, v: u32) -> (Big, Big) {
        parts(a, v)
    }
    /// -1, 0 or 1.
    pub fn sign(&self) -> i8 {
        if self.neg {
            -1
        } else {
            !self.is_zero() as i8
        }
    }
    /// The gcd of the sizes.
    pub(crate) fn gcd(&self, y: &Big) -> Big {
        Big { neg: false, mag: gcd_limbs(self.mag.clone(), y.mag.clone()) }
    }
    /// self / y, for a y that divides it.
    pub(crate) fn over(&self, y: &Big) -> Big {
        big_div_exact(self, y)
    }
    pub(crate) fn is_square(&self) -> bool {
        big_is_square(self)
    }
    pub(crate) fn modulo(&self, m: u64) -> u64 {
        big_mod(self, m)
    }
    pub(crate) fn decimal(&self) -> String {
        let mut left = self.mag.clone();
        let mut nines: Vec<u32> = Vec::new();
        while !left.is_empty() {
            let mut r = 0u64;
            for l in left.iter_mut().rev() {
                let t = (r << 32) + *l as u64;
                *l = (t / 1_000_000_000) as u32;
                r = t % 1_000_000_000;
            }
            trim(&mut left);
            nines.push(r as u32);
        }
        let Some(top) = nines.pop() else { return String::from("0") };
        let mut s = format!("{}{top}", if self.neg { "-" } else { "" });
        for n in nines.iter().rev() {
            s.push_str(&format!("{n:09}"));
        }
        s
    }
    fn of_int(a: &Arena, v: u32) -> Big {
        let mag = limbs_of(ds(a, v));
        Big { neg: a.sign[v as usize] < 0 && !mag.is_empty(), mag }
    }
    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    /// The length in bits (0 for 0).
    fn bits(&self) -> u64 {
        self.mag.last().map_or(0, |m| self.mag.len() as u64 * 32 - m.leading_zeros() as u64)
    }
    pub fn neg(mut self) -> Big {
        self.neg = !self.neg && !self.mag.is_empty();
        self
    }
    pub fn mul(&self, y: &Big) -> Big {
        let mag = mul_limbs(&self.mag, &y.mag);
        Big { neg: self.neg != y.neg && !mag.is_empty(), mag }
    }
    pub fn add(&self, y: &Big) -> Big {
        if self.neg == y.neg {
            let mag = add_limbs(&self.mag, &y.mag);
            return Big { neg: self.neg && !mag.is_empty(), mag };
        }
        match cmp_limbs(&self.mag, &y.mag) {
            Ordering::Equal => Big::zero(),
            Ordering::Greater => {
                let mut m = self.mag.clone();
                sub_limbs(&mut m, &y.mag);
                Big { neg: self.neg, mag: m }
            }
            Ordering::Less => {
                let mut m = y.mag.clone();
                sub_limbs(&mut m, &self.mag);
                Big { neg: y.neg, mag: m }
            }
        }
    }
}

pub(crate) fn mul_big_poly(x: &[Big], y: &[Big]) -> Vec<Big> {
    let mut out = vec![Big::zero(); x.len() + y.len() - 1];
    for (i, xi) in x.iter().enumerate() {
        if xi.is_zero() {
            continue;
        }
        for (j, yj) in y.iter().enumerate() {
            out[i + j] = out[i + j].add(&xi.mul(yj));
        }
    }
    out
}

/// The product-form identity f − c·∏ F_j^{e_j} = 0, every F_j an integer polynomial or the linear
/// factor of a rational root.
/// - **Degrees first**: Σ e_j·deg F_j = deg f in checked arithmetic, else `V_WRONG`. That bounds every
/// e_j and the work below by deg f.
/// - **The height bound in bits:** ‖c·∏ F_j^{e_j}‖∞ ≤ |c|·∏ ‖F_j‖₁^{e_j}, ‖F‖₁ < 2^(bits of its largest coefficient +
/// bitlen(its term count)); with every denominator of f and c cleared (their bits summed), as the identities are.
/// - **Residues:** f mod p against c·∏ F_j^{e_j} mod p, by repeated squaring of dense polynomials mod p.
/// - **Past the prime budget** (the product is expanded exactly with the signed big integers and
/// f_i·den(c) = num(f_i)/den(f_i)… compared as num(f_i)·den(c) = den(f_i)·num(c)·P_i, so the verdict is a proof either way.
fn product_identity(a: &Arena, f: &PView, c: u32, factors: &[Fac]) -> u8 {
    let degf = f.es.first().copied().unwrap_or(0) as u64;
    let mut sum = 0u64;
    for fc in factors {
        let Some(s) = fc.deg().checked_mul(fc.exp()).and_then(|t| sum.checked_add(t)) else { return V_WRONG };
        sum = s;
    }
    if sum != degf || f.cs.is_empty() {
        return V_WRONG;
    }
    let (mf, df_den) = pbits(a, f);
    let (mc, dc) = cbits(a, c);
    let mut rhs_bits = mc;
    for fc in factors {
        let Some(t) = fc.l1_bits(a).checked_mul(fc.exp()).and_then(|t| rhs_bits.checked_add(t)) else { return V_ERROR_UNCHECKED };
        rhs_bits = t;
    }
    let need = df_den + dc + mf.max(rhs_bits) + 4;
    let cs = [c];
    let mut lists: Vec<&[u32]> = vec![f.cs.as_slice(), &cs];
    for fc in factors {
        if let Fac::Poly(p, _) = fc {
            lists.push(&p.cs);
        }
    }
    let (ps, enough) = exact_primes(a, &lists, need);
    for &pr in &ps {
        let Some(fx) = dense_res(a, f, false, pr) else { return V_ERROR_UNCHECKED };
        let mut acc = vec![cell_res(a, c, pr).unwrap_or(0)];
        for fc in factors {
            let Some(mut base) = fc.res(a, pr) else { return V_ERROR_UNCHECKED };
            let mut k = fc.exp();
            while k > 0 {
                if k & 1 == 1 {
                    acc = mul_dense(&acc, &base, pr);
                }
                k >>= 1;
                if k > 0 {
                    base = mul_dense(&base, &base, pr);
                }
            }
        }
        acc.resize(fx.len().max(acc.len()), 0);
        if acc.iter().zip(fx.iter().chain(std::iter::repeat(&0))).any(|(&x, &y)| x != y) {
            return V_WRONG;
        }
    }
    if enough {
        return V_PASS;
    }
    // past the budget (or no live prime): the exact expansion, a proof
    let mut prod = vec![Big::of_u64(1)];
    for fc in factors {
        let base = fc.big(a);
        for _ in 0..fc.exp() {
            prod = mul_big_poly(&prod, &base);
        }
    }
    let (cn, cd) = frac(a, c);
    let (cn, cd) = (Big::of_int(a, cn), cd.map_or(Big::of_u64(1), |d| Big::of_int(a, d)));
    let mut fcoef = vec![(Big::zero(), Big::of_u64(1)); degf as usize + 1];
    for (k, &e) in f.es.iter().enumerate() {
        let (n, d) = frac(a, f.cs[k]);
        fcoef[e as usize] = (Big::of_int(a, n), d.map_or(Big::of_u64(1), |d| Big::of_int(a, d)));
    }
    prod.resize(fcoef.len().max(prod.len()), Big::zero());
    for (i, pi) in prod.iter().enumerate() {
        let (fnum, fden) = fcoef.get(i).cloned().unwrap_or((Big::zero(), Big::of_u64(1)));
        if fnum.mul(&cd) != fden.mul(&cn).mul(pi) {
            return V_WRONG;
        }
    }
    V_PASS
}

/// `POLY_RATROOTS`' caps, restated; the checker keeps its own copy.
const RR_TIERS_INT: [u32; 3] = [21, 14, 12];
const RR_TIERS_RAT: [u32; 3] = [21, 14, 12];
const RR_END_DIGITS: usize = 6;
const RR_MAX_CANDIDATES: u64 = 256;

/// A positive integer of at most 18 digits as u64 (None for zero, a negative, or a longer one).
fn limbs_u64(x: &[u32]) -> Option<u64> {
    match x.len() {
        1 => Some(x[0] as u64),
        2 => Some(x[0] as u64 | (x[1] as u64) << 32),
        _ => None,
    }
}

/// The number of positive divisors of n ≥ 1, by u64 trial division up to √n.
fn divisor_count(n: u64) -> u64 {
    let mut c = 0;
    let mut i = 1u64;
    while i * i <= n {
        if n % i == 0 {
            c += if i * i == n { 1 } else { 2 };
        }
        i += 1;
    }
    c
}

/// The positive divisors of n ≥ 1, ascending.
fn divisors_u64(n: u64) -> Vec<u64> {
    let (mut lo, mut hi) = (Vec::new(), Vec::new());
    let mut i = 1u64;
    while i * i <= n {
        if n % i == 0 {
            lo.push(i);
            if i * i != n {
                hi.push(n / i);
            }
        }
        i += 1;
    }
    hi.reverse();
    lo.extend(hi);
    lo
}

/// Whether a `RATROOTS` call on f is over its size or count cap, restated from f alone: the checker's
/// own content of f (gcd of the numerators, lcm of the denominators, in limbs), g = pp(f)/x^k's two end coefficients
/// formed exactly, each compared with 10^D by digit length; only when both are within it, N = 2·d(|a₀|)·d(a_n) by u64 trial
/// division. The u64 width follows from the size cap (D ≤ 18), not from N.
fn ratroots_size_or_count_over(a: &Arena, f: &PView) -> bool {
    if f.es.first().copied().unwrap_or(0) == 0 || f.es.len() < 2 {
        return false; // a constant or a monomial: g is constant, no divisor is found
    }
    let mut g = Vec::new();
    for &x in &f.cs {
        let n = limbs_of(ds(a, frac(a, x).0));
        g = if g.is_empty() { n } else { gcd_limbs(g, n) };
    }
    let mut l: Vec<u32> = vec![1];
    for &x in &f.cs {
        if let (_, Some(d)) = frac(a, x) {
            let dl = limbs_of(ds(a, d));
            let gg = gcd_limbs(l.clone(), dl.clone());
            l = mul_limbs(&l, &div_exact_limbs(&dl, &gg));
        }
    }
    let end = |x: u32| -> Vec<u32> {
        let (n, d) = frac(a, x);
        let scale = match d {
            Some(d) => div_exact_limbs(&l, &limbs_of(ds(a, d))),
            None => l.clone(),
        };
        div_exact_limbs(&mul_limbs(&limbs_of(ds(a, n)), &scale), &g)
    };
    let (an, a0) = (end(f.cs[0]), end(f.cs[f.cs.len() - 1]));
    let mut ten: Vec<u8> = vec![0; RR_END_DIGITS];
    ten.push(1);
    let limit = limbs_of(&ten); // 10^D
    if cmp_limbs(&an, &limit) != Ordering::Less || cmp_limbs(&a0, &limit) != Ordering::Less {
        return true;
    }
    let (Some(an), Some(a0)) = (limbs_u64(&an), limbs_u64(&a0)) else { return true };
    2 * divisor_count(a0) * divisor_count(an) > RR_MAX_CANDIDATES
}

/// E = Σ h_j p^j q^{n−j} mod pr (h's dense residues, p signed).
fn homog_mod(h: &[u64], p: i64, q: u64, pr: u64) -> u64 {
    if h.is_empty() {
        return 0; // no residues: undecided here, so the exact step decides
    }
    let n = h.len() - 1;
    spend(300 * h.len());
    let pm = if p < 0 { sb(0, p.unsigned_abs() % pr, pr) } else { p as u64 % pr };
    let mut acc = 0u64;
    for j in 0..=n {
        acc = ad(acc, mm(h[j], mm(pw(pm, j as u64, pr), pw(q % pr, (n - j) as u64, pr), pr), pr), pr);
    }
    acc
}

/// `POLY_RATROOTS`' certificate:
/// - **shape, exact:** two lists of equal length; each root a canonical integer or rational, strictly increasing; each
/// multiplicity an integer ≥ 1 that converts to u64 (a longer one is `V_WRONG`); h integer, primitive,
/// lc > 0, with a constant term unless h = 1; c canonical and nonzero;
/// - **the identity** f = c·∏ (d_i x − n_i)^{m_i}·h in product form (degrees first, then residues, past the budget exact);
/// - **completeness and the multiplicities together:** h has no rational root. Its candidates p/q (p | h(0), q | lc(h),
/// coprime, both signs) are enumerated by the checker; E = h(p/q)·q^{deg h} nonzero at one prime proves it nonzero, and if
/// every prime gives 0, E is computed exactly with the signed big integers (E = 0 is `V_WRONG`, a missed root). h's ends
/// divide g's (Gauss's lemma), so past the size cap (10^D) the answer came from an over-cap call or is forged, and the
/// step is unchecked.
fn check_ratroots(a: &Arena, f: &PView, res: u32, aux: [u32; 4]) -> u8 {
    let (Some(roots), Some(mults)) = (lview(a, res), lview(a, aux[0])) else { return V_WRONG };
    let Some(h) = pcanon(a, aux[1]) else { return V_WRONG };
    let c = aux[2];
    if c as usize >= a.kind.len() || !mcell_ok(a, c) || !ccanon(a, c) || !cell_nonzero(a, c) || roots.len() != mults.len() {
        return V_WRONG;
    }
    for &r in &roots {
        if !mcell_ok(a, r) || !ccanon(a, r) {
            return V_WRONG;
        }
    }
    if roots.windows(2).any(|w| cmp_rats(a, w[0], w[1]) != Ordering::Less) {
        return V_WRONG;
    }
    let mut ms = Vec::with_capacity(mults.len());
    for &m in &mults {
        if !is_int(a, m) || !normal(a, m) || a.sign[m as usize] <= 0 {
            return V_WRONG;
        }
        let Some(v) = limbs_u64(&limbs_of(ds(a, m))) else { return V_WRONG };
        ms.push(v);
    }
    if h.cs.is_empty() || !h.cs.iter().all(|&y| is_int(a, y)) || a.sign[h.cs[0] as usize] <= 0 || int_content(a, &h) != vec![1u32] {
        return V_WRONG;
    }
    let degh = h.es[0];
    if degh > 0 && *h.es.last().unwrap() != 0 {
        return V_WRONG;
    }
    let mut factors: Vec<Fac> = roots
        .iter()
        .zip(ms.iter())
        .map(|(&r, &m)| {
            let (n, d) = frac(a, r);
            Fac::Lin { num: n, den: d, e: m }
        })
        .collect();
    factors.push(Fac::Poly(&h, 1));
    let iv = product_identity(a, f, c, &factors);
    if iv == V_WRONG || degh == 0 {
        return iv;
    }
    // h has no rational root. Its ends divide g's, which the size cap holds under 10^D, so an engine answer
    // never passes the size limit; a forged or over-cap answer with longer ends is unchecked rather than trial-divided
    match rational_root(a, &h) {
        None => return V_ERROR_UNCHECKED,
        Some(true) => return V_WRONG,
        Some(false) => {}
    }
    iv
}

/// `POLY_SQFREE`'s certificate: the shape exactly; the identity f = c·∏ a_iⁱ in product form; each
/// nonconstant a_i square-free (a_i, a_i′ coprime) and the nonconstant a_i pairwise coprime, by the mod-p test. With
/// a_i primitive, lc > 0, each 1 or nonconstant and the last not 1, that fixes the decomposition uniquely, so Yun is never rerun. The weakest verdict over the identity and every pair is returned.
fn check_sqfree(a: &Arena, f: &PView, res: u32, c: u32) -> u8 {
    let Some(items) = lview(a, res) else { return V_WRONG };
    if c as usize >= a.kind.len() || !mcell_ok(a, c) || !ccanon(a, c) || !cell_nonzero(a, c) {
        return V_WRONG;
    }
    let mut views = Vec::with_capacity(items.len());
    for &x in &items {
        let Some(p) = pcanon(a, x) else { return V_WRONG };
        if p.cs.is_empty() || !p.cs.iter().all(|&y| is_int(a, y)) || a.sign[p.cs[0] as usize] <= 0 || int_content(a, &p) != vec![1u32] {
            return V_WRONG;
        }
        views.push(p);
    }
    let constant = |p: &PView| p.es.first() == Some(&0);
    if views.last().is_some_and(|p| constant(p)) {
        return V_WRONG;
    }
    if views.is_empty() != (f.es.first().copied().unwrap_or(0) == 0) {
        return V_WRONG;
    }
    let factors: Vec<Fac> = views.iter().enumerate().map(|(i, p)| Fac::Poly(p, i as u64 + 1)).collect();
    let iv = product_identity(a, f, c, &factors);
    if iv == V_WRONG {
        return V_WRONG;
    }
    let mut unchecked = false;
    let nonconst: Vec<&PView> = views.iter().filter(|p| !constant(p)).collect();
    for (i, p) in nonconst.iter().enumerate() {
        let mut tests = vec![coprime_views(a, p, false, p, true)];
        for q in &nonconst[i + 1..] {
            tests.push(coprime_views(a, p, false, q, false));
        }
        for t in tests {
            match t.0 {
                Some(true) => {}
                Some(false) => return V_WRONG,
                None => unchecked = true,
            }
        }
    }
    if unchecked {
        V_ERROR_UNCHECKED
    } else {
        iv
    }
}

/// A `POLY_GCD` call nested inside another polynomial operation (`POLY_SQFREE`'s Yun loop). Its trace row holds h and
/// the first cofactor u only, so `check_trace` checks what the row can show: h canonical and monic (0 only when both
/// arguments are 0), and f = h·u. "Greatest" and g = h·v are not visible in the row; the outer call's own certificate
/// covers the answer they lead to. **The label:** a row that passes is
/// `V_DIVISOR_CHECKED`, never `V_PASS`; a weaker identity verdict (residue-checked, unchecked) is kept as it is.
pub fn nested_gcd_verdict(args: [u32; 3], h: u32, u: u32, a: &Arena) -> u8 {
    let (Some(f), Some(g)) = (psmall(a, args[0]), psmall(a, args[1])) else { return V_WRONG };
    let (Some(hv), Some(uv)) = (pcanon(a, h), pcanon(a, u)) else { return V_WRONG };
    if hv.cs.is_empty() {
        return if f.cs.is_empty() && g.cs.is_empty() && uv.cs.is_empty() { V_PASS } else { V_WRONG };
    }
    let lead = hv.cs[0];
    if !(is_int(a, lead) && a.sign[lead as usize] > 0 && ds(a, lead) == [1u8]) {
        return V_WRONG;
    }
    match identity_verdict(
        a,
        &[
            ITerm { p: &f, q: None, scale: None, neg: false, deriv: false },
            ITerm { p: &hv, q: Some(&uv), scale: None, neg: true, deriv: false },
        ],
    ) {
        V_PASS => V_DIVISOR_CHECKED,
        v => v,
    }
}

/// The verdict of every nested call row (a `K_CALL` with a parent), in trace order. Each is kept apart from the outer certificate.
/// A nested `POLY_GCD` row is at best `V_DIVISOR_CHECKED`.
pub fn nested_verdicts(a: &Arena, t: &Trace) -> Vec<(u16, u8)> {
    let rows = t.kind.len();
    let err = row_errors(t);
    let mut out = Vec::new();
    for i in 0..rows {
        if t.kind[i] != K_CALL || t.parent[i] == NO_PARENT {
            continue;
        }
        let (ins, outs) = (t.ins[i], t.outs[i]);
        let op = u16::try_from(ins[0]).unwrap_or(u16::MAX);
        if op == OP_GCD || op == OP_EVAL_EXPR {
            continue;
        }
        let v = if op == OP_POLY_GCD && err[i] == ERR_NONE {
            bounded(|| nested_gcd_verdict([ins[1], ins[2], NO_VALUE], outs[0], outs[1], a))
        } else {
            check_call(op, [ins[1], ins[2], NO_VALUE], outs[0], nested_aux(t, i), err[i], a)
        };
        out.push((op, v));
    }
    out
}

/// The weaker of two verdicts among pass, residue-checked and unchecked (a wrong one is handled before).
fn weaker(x: u8, y: u8) -> u8 {
    let rank = |v: u8| match v {
        V_PASS => 0,
        V_RESIDUE_CHECKED => 1,
        _ => 2,
    };
    if rank(x) >= rank(y) {
        x
    } else {
        y
    }
}

/// `POLY_EXQUO`'s caps by tier, restated (the checker keeps its own copy).
const EXQUO_TIERS: [u32; 3] = [64, 64, 48];

/// The gcd of a polynomial's integer coefficients, as limbs (empty for the zero polynomial).
fn int_content(a: &Arena, p: &PView) -> Vec<u32> {
    let mut it = p.cs.iter();
    let Some(&first) = it.next() else { return Vec::new() };
    let mut g = limbs_of(ds(a, first));
    for &x in it {
        if g == vec![1u32] {
            break;
        }
        g = gcd_limbs(g, limbs_of(ds(a, x)));
    }
    g
}

/// `POLY_EXQUO`'s `BadArg` refusal (g does not divide f in Z[x]), judged by Gauss's lemma:
/// - cont(g) ∤ cont(f) proves it (exact);
/// - a constant g divides f exactly when cont(g) | cont(f), so a refusal that passes the content test is wrong;
/// - otherwise g | f in Z[x] exactly when g | f in Q[x], and a nonzero remainder of f by g at a prime not dividing
/// lc(g) proves the refusal;
/// - else unchecked. The checker does not prove divisibility for a non-constant g, so a wrong refusal there is
/// unchecked, not wrong. A nested wrong refusal is
/// still caught, because its outer call fails.
fn exquo_refusal(args: [u32; 3], a: &Arena) -> u8 {
    let (Some(f), Some(g)) = (psmall(a, args[0]), psmall(a, args[1])) else { return V_WRONG };
    if f.cs.is_empty() {
        return V_WRONG; // 0 = 0·g
    }
    let (cf, cg) = (int_content(a, &f), int_content(a, &g));
    if gcd_limbs(cf, cg.clone()) != cg {
        return V_ERROR_CONFIRMED;
    }
    if g.es[0] == 0 {
        return V_WRONG;
    }
    let (ps, _) = exact_primes(a, &[f.cs.as_slice(), g.cs.as_slice()], 64);
    let (dg, df) = (g.es[0] as usize, f.es[0] as usize);
    for &pr in &ps {
        let lg = cell_res(a, g.cs[0], pr).unwrap_or(0);
        if lg == 0 {
            continue;
        }
        let inv = pw(lg, pr - 2, pr);
        let mut r = vec![0u64; df + 1];
        for (k, &x) in f.cs.iter().enumerate() {
            r[f.es[k] as usize] = cell_res(a, x, pr).unwrap_or(0);
        }
        let mut gd = vec![0u64; dg + 1];
        for (k, &x) in g.cs.iter().enumerate() {
            gd[g.es[k] as usize] = cell_res(a, x, pr).unwrap_or(0);
        }
        if df >= dg {
            for d in (dg..=df).rev() {
                let t = mm(r[d], inv, pr);
                if t == 0 {
                    continue;
                }
                for e in 0..=dg {
                    r[d - dg + e] = sb(r[d - dg + e], mm(t, gd[e], pr), pr);
                }
            }
        }
        if r.iter().any(|&c| c != 0) {
            return V_ERROR_CONFIRMED;
        }
    }
    V_ERROR_UNCHECKED
}

/// Whether h (integer, degree ≥ 1, h(0) ≠ 0 not required) has a rational root, by the rational root theorem: Some(true) a root,
/// Some(false) none, None when an end coefficient is at or past 10^D, so the search is skipped.
/// Each candidate's E = h(p/q)·q^{deg h} is tested at the fixed primes and, when every prime gives 0, exactly.
fn rational_root(a: &Arena, h: &PView) -> Option<bool> {
    let degh = h.es[0] as usize;
    if *h.es.last().unwrap() != 0 {
        return Some(true); // x divides h: root 0
    }
    let (h0, hn) = (limbs_u64(&limbs_of(ds(a, *h.cs.last().unwrap())))?, limbs_u64(&limbs_of(ds(a, h.cs[0])))?);
    let limit = 10u64.pow(RR_END_DIGITS as u32);
    if h0 >= limit || hn >= limit {
        return None;
    }
    let dense: Vec<Vec<u64>> = PRIMES.iter().map(|&pr| dense_res(a, h, false, pr).unwrap_or_default()).collect();
    let mut hb = vec![Big::zero(); degh + 1];
    for (k, &e) in h.es.iter().enumerate() {
        hb[e as usize] = Big::of_int(a, h.cs[k]);
    }
    for &q in &divisors_u64(hn) {
        for &p in &divisors_u64(h0) {
            if gcd_u(p as u128, q as u128) != 1 {
                continue;
            }
            for sp in [-(p as i64), p as i64] {
                if PRIMES.iter().enumerate().any(|(i, &pr)| homog_mod(&dense[i], sp, q, pr) != 0) {
                    continue;
                }
                let (bp, bq) = (Big::of_i64(sp), Big::of_u64(q));
                let mut e = Big::zero();
                for (j, hj) in hb.iter().enumerate() {
                    let mut t = hj.clone();
                    for _ in 0..j {
                        t = t.mul(&bp);
                    }
                    for _ in 0..(degh - j) {
                        t = t.mul(&bq);
                    }
                    e = e.add(&t);
                }
                if e.is_zero() {
                    return Some(true);
                }
            }
        }
    }
    Some(false)
}

// ------------------------------------------------------------------ POLY_FACTOR's certificate

/// A `POLY_FACTOR` answer whose product identity holds but one of whose factors could be proved neither
/// irreducible nor reducible (Swinnerton-Dyer polynomials, Φ₁₂ and the like are reducible mod every prime). It is
/// never counted as proved; it ranks below residue-checked and divisor-checked, above unchecked.
pub const V_IRRED_UNPROVED: u8 = 6;

/// `POLY_FACTOR`'s caps and rule, restated (the checker keeps its own copy).
const FAC_TIERS_INT: [u32; 3] = [48, 40, 32];
const FAC_TIERS_RAT: [u32; 3] = [20, 10, 4];
const FAC_SHORTCUT: usize = 24;
/// The odd primes below 100.
const FAC_SCAN: usize = 24;
const FAC_GOOD: usize = 5;
const FAC_MAX_R: usize = 16;
/// The Yun path's degree caps, restated.
const FAC_YUN_TIERS_INT: [u32; 3] = [9, 6, 5];
const FAC_YUN_TIERS_RAT: [u32; 3] = [4, 3, 2];
/// Up to this many good primes for the degree-pattern proof, stopping at the first empty intersection.
const CHECK_PRIMES: usize = 16;
/// Eisenstein primes are searched below this bound.
const EISENSTEIN_BOUND: u64 = 10_000;

/// The primes below `bound` (2 included), by a sieve.
fn primes_below(bound: u64) -> Vec<u64> {
    spend(3 * bound as usize);
    let mut sieve = vec![true; bound as usize];
    let mut out = Vec::new();
    for i in 2..bound as usize {
        if sieve[i] {
            out.push(i as u64);
            let mut j = i * i;
            while j < bound as usize {
                sieve[j] = false;
                j += i;
            }
        }
    }
    out
}

/// The first n odd primes.
fn first_odd_primes(n: usize) -> Vec<u64> {
    primes_below(8_000).into_iter().filter(|&p| p > 2).take(n).collect()
}

fn c_trim(v: &mut Vec<u64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

fn c_inv(x: u64, p: u64) -> u64 {
    pw(x % p, p - 2, p)
}

/// (a div b, a mod b) mod p, dense, lowest degree first; b ≠ 0.
fn c_divrem(a: &[u64], b: &[u64], p: u64) -> (Vec<u64>, Vec<u64>) {
    let mut r = a.to_vec();
    c_trim(&mut r);
    let mut b = b.to_vec();
    c_trim(&mut b);
    if r.len() < b.len() {
        return (Vec::new(), r);
    }
    let inv = c_inv(*b.last().unwrap(), p);
    let mut q = vec![0u64; r.len() - b.len() + 1];
    spend(200 + 20 * q.len() * b.len());
    while r.len() >= b.len() && !r.is_empty() {
        let shift = r.len() - b.len();
        let c = mm(*r.last().unwrap(), inv, p);
        q[shift] = c;
        for (j, &bj) in b.iter().enumerate() {
            r[shift + j] = sb(r[shift + j], mm(c, bj, p), p);
        }
        c_trim(&mut r);
    }
    c_trim(&mut q);
    (q, r)
}

fn c_monic(mut v: Vec<u64>, p: u64) -> Vec<u64> {
    c_trim(&mut v);
    if let Some(&l) = v.last() {
        let inv = c_inv(l, p);
        for x in v.iter_mut() {
            *x = mm(*x, inv, p);
        }
    }
    v
}

fn c_gcd(a: &[u64], b: &[u64], p: u64) -> Vec<u64> {
    let (mut x, mut y) = (a.to_vec(), b.to_vec());
    c_trim(&mut x);
    c_trim(&mut y);
    while !y.is_empty() {
        let r = c_divrem(&x, &y, p).1;
        x = y;
        y = r;
    }
    c_monic(x, p)
}

fn c_mulmod(a: &[u64], b: &[u64], h: &[u64], p: u64) -> Vec<u64> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    c_divrem(&mul_dense(a, b, p), h, p).1
}

fn c_powmod(base: &[u64], mut e: u64, h: &[u64], p: u64) -> Vec<u64> {
    let mut out = vec![1u64];
    let mut b = c_divrem(base, h, p).1;
    while e > 0 {
        if e & 1 == 1 {
            out = c_mulmod(&out, &b, h, p);
        }
        b = c_mulmod(&b, &b, h, p);
        e >>= 1;
    }
    out
}

/// h mod p (its degree kept) is square-free.
fn c_squarefree(h: &[u64], p: u64) -> bool {
    let mut d: Vec<u64> = (1..h.len()).map(|i| mm(i as u64 % p, h[i], p)).collect();
    c_trim(&mut d);
    !d.is_empty() && c_gcd(h, &d, p).len() == 1
}

/// The degrees of the irreducible factors of a square-free h mod p, by distinct-degree factorisation (the checker's own method;
/// the engine uses Berlekamp).
fn c_ddf(h: &[u64], p: u64) -> Vec<usize> {
    let mut f = c_monic(h.to_vec(), p);
    let mut out = Vec::new();
    let mut w = vec![0u64, 1];
    let mut d = 1usize;
    while f.len() - 1 >= 2 * d {
        w = c_powmod(&w, p, &f, p);
        let mut t = w.clone();
        t.resize(t.len().max(2), 0);
        t[1] = sb(t[1], 1, p);
        let g = c_gcd(&f, &t, p);
        if g.len() > 1 {
            for _ in 0..(g.len() - 1) / d {
                out.push(d);
            }
            f = c_divrem(&f, &g, p).0;
            w = c_divrem(&w, &f, p).1;
        }
        d += 1;
    }
    if f.len() > 1 {
        out.push(f.len() - 1);
    }
    out
}

/// A big integer's residue mod m.
fn big_mod(b: &Big, m: u64) -> u64 {
    let r = b.mag.iter().rev().fold(0u128, |acc, &l| ((acc << 32) + l as u128) % m as u128) as u64;
    if b.neg && r != 0 {
        m - r
    } else {
        r
    }
}

/// Two integer polynomials equal as values.
fn same_poly(a: &Arena, x: u32, y: u32) -> bool {
    if x == y {
        return true;
    }
    match (pview(a, x), pview(a, y)) {
        (Some(p), Some(q)) => p.es == q.es && p.cs.iter().zip(q.cs.iter()).all(|(&u, &v)| same_value(a, u, v)),
        _ => false,
    }
}

/// An integer polynomial's coefficients as big integers, lowest degree first.
fn pv_dense(a: &Arena, p: &PView) -> Vec<Big> {
    let n = p.es.first().copied().unwrap_or(0) as usize;
    let mut v = vec![Big::zero(); n + 1];
    for (k, &e) in p.es.iter().enumerate() {
        v[e as usize] = Big::of_int(a, p.cs[k]);
    }
    v
}

/// Each recombination's h, the polynomial its `K_COEFF_BOUND` rows take their bound from, is
/// tied to the input. The `K_RECOMBINE` rows under one parent (the chosen `K_FACTOR_PRIME` row of one square-free part) carry h in
/// outs[1], in order:
/// - the first row's h has the part's degree (the prime row's ins[2]) and divides the `POLY_FACTOR` call's input over Q;
/// - after a subset that was not accepted, h is unchanged; after an accepted one (outcome 3, pp(G) in outs[0]), h is pp(G) (the complement's case)
/// or h·pp(G) is the previous h (T's case), checked by exact multiplication;
/// - an outcome-4 subset carries its `K_COEFF_BOUND` row (pos 0), and outcomes 2 and 3 carry pp(G).
/// - in a finished call: an outcome-1 subset did no more work, so it has no rows under it; after an outcome-2 subset h is
/// not a multiple of pp(G); and what is left after the last subset (pp(G) if it was accepted, else h) is a factor of the answer.
fn recombine_chain(a: &Arena, t: &Trace) -> bool {
    let rows = t.kind.len();
    let (mut has_drop, mut has_rows) = (vec![false; rows], vec![false; rows]);
    for i in 0..rows {
        if t.parent[i] != NO_PARENT {
            has_rows[t.parent[i] as usize] = true;
        }
        if t.kind[i] == K_COEFF_BOUND && t.pos[i] == 0 && t.parent[i] != NO_PARENT && (t.parent[i] as usize) < rows {
            has_drop[t.parent[i] as usize] = true;
        }
    }
    let call_of = |mut c: u32| loop {
        spend(1);
        if t.kind[c as usize] == K_CALL && t.ins[c as usize][0] == OP_POLY_FACTOR as u32 {
            return Some(c as usize);
        }
        c = t.parent[c as usize];
        if c == NO_PARENT {
            return None;
        }
    };
    // parent row -> (the last subset row seen)
    let mut last: std::collections::BTreeMap<u32, usize> = std::collections::BTreeMap::new();
    for i in 0..rows {
        if t.kind[i] != K_RECOMBINE {
            continue;
        }
        let par = t.parent[i];
        if par == NO_PARENT || (par as usize) >= i || t.kind[par as usize] != K_FACTOR_PRIME {
            return false;
        }
        let (h, outcome) = (t.outs[i][1], t.ins[i][2]);
        if psmall(a, h).is_none() {
            return false;
        }
        match outcome {
            1 => {}
            2 | 3 if psmall(a, t.outs[i][0]).is_some() => {}
            4 if has_drop[i] => {}
            _ => return false,
        }
        match last.get(&par) {
            None => {
                // the first subset: h is the part (its degree) and divides the input
                let hv = psmall(a, h).unwrap();
                if hv.es.first().copied() != Some(t.ins[par as usize][2]) {
                    return false;
                }
                let Some(c) = call_of(par) else { return false };
                let Some(fv) = psmall(a, t.ins[c][1]) else { return false };
                let mut g = vec![Big::zero(); fv.es.first().copied().unwrap_or(0) as usize + 1];
                for (e, neg, l) in pp_int_terms(a, &fv) {
                    g[e as usize] = Big { neg, mag: l };
                }
                let hd = pv_dense(a, &hv);
                if hd.len() > g.len() || !bp_prem(&g, &hd).iter().all(|x| x.is_zero()) {
                    return false;
                }
            }
            Some(&k) => {
                let ph = t.outs[k][1];
                if t.ins[k][2] == 3 {
                    let pg = t.outs[k][0];
                    if !same_poly(a, h, pg) {
                        let (hv, gv, pv) = (psmall(a, h).unwrap(), psmall(a, pg).unwrap(), psmall(a, ph).unwrap());
                        let prod = bp_trim(mul_big_poly(&pv_dense(a, &hv), &pv_dense(a, &gv)));
                        if prod != bp_trim(pv_dense(a, &pv)) {
                            return false;
                        }
                    }
                } else if !same_poly(a, h, ph) {
                    return false;
                }
            }
        }
        last.insert(par, i);
    }
    // a finished call's labels (a run cut short may have labelled its last subset too early)
    let answer = |par: u32| call_of(par).filter(|&c| t.outs[c][0] != NO_VALUE).map(|c| lview(a, t.outs[c][0]).unwrap_or_default());
    let dense = |v: u32| pv_dense(a, &psmall(a, v).unwrap());
    for i in (0..rows).filter(|&i| t.kind[i] == K_RECOMBINE && answer(t.parent[i]).is_some()) {
        let ([_, _, outcome], [g, h]) = (t.ins[i], t.outs[i]);
        if outcome == 1 && has_rows[i] {
            return false;
        }
        if outcome == 2 && dense(g).len() > 1 && bp_prem(&dense(h), &dense(g)).iter().all(|x| x.is_zero()) {
            return false;
        }
    }
    last.iter().all(|(&par, &i)| {
        let left = t.outs[i][if t.ins[i][2] == 3 { 0 } else { 1 }];
        answer(par).map_or(true, |fs| dense(left).len() == 1 || fs.iter().any(|&f| same_poly(a, f, left)))
    })
}

/// ⌊√d⌋ for a non-negative big integer, bit by bit.
fn big_isqrt(d: &Big) -> Big {
    let bits = d.mag.len() * 32;
    let mut r = Big::zero();
    for bit in (0..=bits / 2 + 1).rev() {
        let mut m = vec![0u32; bit / 32 + 1];
        m[bit / 32] = 1 << (bit % 32);
        let t = r.add(&Big { neg: false, mag: m });
        if cmp_limbs(&t.mul(&t).mag, &d.mag) != Ordering::Greater {
            r = t;
        }
    }
    r
}

/// Mignotte's coefficient bound times |lc h|, restated: |lc h|·B_j with B_j = C(m − 1, j)·N + C(m − 1, j − 1)·|lc h| and
/// N = ⌊√Σ hᵢ²⌋ + 1; `j = None` takes the largest over j = 0 … m. Binomials in u128 (m ≤ 64 at every cap).
fn fac_coeff_bound(a: &Arena, h: &PView, m: u64, j: Option<u64>) -> Big {
    let mut sq = Big::zero();
    let mut lc = Big::zero();
    for (k, &c) in h.cs.iter().enumerate() {
        let b = Big::of_int(a, c);
        sq = sq.add(&b.mul(&b));
        if k == 0 {
            lc = Big { neg: false, mag: b.mag.clone() };
        }
    }
    let norm = big_isqrt(&sq).add(&Big::of_u64(1));
    let binom = |x: i64, y: i64| -> Big {
        if x < 0 || y < 0 || y > x {
            return Big::zero();
        }
        let v = (0..y).fold(1u128, |acc, i| acc * (x - i) as u128 / (i + 1) as u128);
        Big::of_u64(v as u64).add(&Big::of_u64((v >> 64) as u64).mul(&Big::of_u64(1 << 32)).mul(&Big::of_u64(1 << 32)))
    };
    let bj = |j: u64| binom(m as i64 - 1, j as i64).mul(&norm).add(&binom(m as i64 - 1, j as i64 - 1).mul(&lc));
    let b = match j {
        Some(j) => bj(j),
        None => (0..=m).map(bj).max_by(|x, y| cmp_limbs(&x.mag, &y.mag)).unwrap_or_else(Big::zero),
    };
    lc.mul(&b)
}

/// Whether a non-negative big integer is a perfect square (bit-by-bit integer square root).
fn big_is_square(d: &Big) -> bool {
    if d.neg {
        return false;
    }
    if d.is_zero() {
        return true;
    }
    let bits = d.mag.len() * 32;
    let mut r = Big::zero();
    for bit in (0..=bits / 2 + 1).rev() {
        let mut m = vec![0u32; bit / 32 + 1];
        m[bit / 32] = 1 << (bit % 32);
        let t = r.add(&Big { neg: false, mag: m });
        if cmp_limbs(&t.mul(&t).mag, &d.mag) != Ordering::Greater {
            r = t;
        }
    }
    r.mul(&r) == *d
}

/// Eisenstein's criterion on F(x + s) for s in −2 … 2, at primes below `EISENSTEIN_BOUND`. A prime
/// found is checked in full, so a missed one only costs a proof.
fn eisenstein_on_shifts(a: &Arena, f: &PView) -> bool {
    let n = f.es[0] as usize;
    let mut base = vec![Big::zero(); n + 1];
    for (k, &e) in f.es.iter().enumerate() {
        base[e as usize] = Big::of_int(a, f.cs[k]);
    }
    let primes = primes_below(EISENSTEIN_BOUND);
    for s in [0i64, 1, -1, 2, -2] {
        let mut c = base.clone();
        let bs = Big::of_i64(s);
        if s != 0 {
            for i in 0..n {
                for j in (i..n).rev() {
                    c[j] = c[j].add(&bs.mul(&c[j + 1]));
                }
            }
        }
        for &p in &primes {
            if big_mod(&c[0], p) != 0 || big_mod(&c[n], p) == 0 || big_mod(&c[0], p * p) == 0 {
                continue;
            }
            if c[1..n].iter().all(|x| big_mod(x, p) == 0) {
                return true;
            }
        }
    }
    false
}

enum Irr {
    Proved,
    Unproved,
    Reducible,
}

/// One factor's irreducibility: a rational root found shows it reducible; degree 2 by its
/// discriminant and degree 3 by the root search are exact; else Eisenstein on shifts, then the degree patterns at up to 16 good
/// primes (an empty intersection of subset sums is a proof); else unproved. A cubic whose ends pass 10^D falls through to the
/// patterns.
fn irreducibility(a: &Arena, f: &PView) -> Irr {
    let n = f.es[0] as usize;
    if n <= 1 {
        return Irr::Proved;
    }
    let rr = rational_root(a, f);
    if rr == Some(true) {
        return Irr::Reducible;
    }
    if n == 2 {
        let mut c = [Big::zero(), Big::zero(), Big::zero()];
        for (k, &e) in f.es.iter().enumerate() {
            c[e as usize] = Big::of_int(a, f.cs[k]);
        }
        let disc = c[1].mul(&c[1]).add(&Big::of_i64(-4).mul(&c[2]).mul(&c[0]));
        return if big_is_square(&disc) { Irr::Reducible } else { Irr::Proved };
    }
    if n == 3 && rr == Some(false) {
        return Irr::Proved;
    }
    if eisenstein_on_shifts(a, f) {
        return Irr::Proved;
    }
    let mut inter: Vec<bool> = (0..=n).map(|d| d > 0 && d < n).collect();
    let mut good = 0;
    for p in first_odd_primes(168) {
        let Some(h) = dense_res(a, f, false, p) else { continue };
        if h[n] == 0 || !c_squarefree(&h, p) {
            continue;
        }
        let mut sums = vec![false; n + 1];
        sums[0] = true;
        for d in c_ddf(&h, p) {
            for s in (d..=n).rev() {
                if sums[s - d] {
                    sums[s] = true;
                }
            }
        }
        for d in 0..=n {
            inter[d] = inter[d] && sums[d];
        }
        if !inter.iter().any(|&x| x) {
            return Irr::Proved;
        }
        good += 1;
        if good == CHECK_PRIMES {
            break;
        }
    }
    Irr::Unproved
}

/// The primitive integer form of f's terms: (exponent, negative, |coefficient| in limbs), from the checker's own content (the
/// gcd of the numerators over the lcm of the denominators).
fn pp_int_terms(a: &Arena, f: &PView) -> Vec<(u32, bool, Vec<u32>)> {
    let mut g = Vec::new();
    for &x in &f.cs {
        let n = limbs_of(ds(a, frac(a, x).0));
        g = if g.is_empty() { n } else { gcd_limbs(g, n) };
    }
    let mut l: Vec<u32> = vec![1];
    for &x in &f.cs {
        if let (_, Some(d)) = frac(a, x) {
            let dl = limbs_of(ds(a, d));
            let gg = gcd_limbs(l.clone(), dl.clone());
            l = mul_limbs(&l, &div_exact_limbs(&dl, &gg));
        }
    }
    f.es
        .iter()
        .zip(f.cs.iter())
        .map(|(&e, &x)| {
            let (n, d) = frac(a, x);
            let scale = match d {
                Some(d) => div_exact_limbs(&l, &limbs_of(ds(a, d))),
                None => l.clone(),
            };
            (e, a.sign[n as usize] < 0, div_exact_limbs(&mul_limbs(&limbs_of(ds(a, n)), &scale), &g))
        })
        .collect()
}

fn limbs_mod(l: &[u32], p: u64) -> u64 {
    l.iter().rev().fold(0u128, |acc, &x| ((acc << 32) + x as u128) % p as u128) as u64
}

// ---- the checker's own exact square-free decomposition over Z, on dense big-integer polynomials, lowest
// degree first; it is not the engine's Yun

fn bp_trim(mut v: Vec<Big>) -> Vec<Big> {
    while v.last().is_some_and(|x| x.is_zero()) {
        v.pop();
    }
    v
}

fn big_div_exact(x: &Big, y: &Big) -> Big {
    let mag = div_exact_limbs(&x.mag, &y.mag);
    Big { neg: x.neg != y.neg && !mag.is_empty(), mag }
}

/// The primitive part with a positive leading coefficient (the zero polynomial unchanged).
fn bp_pp(v: Vec<Big>) -> Vec<Big> {
    let v = bp_trim(v);
    let Some(last) = v.last() else { return v };
    let mut g: Vec<u32> = Vec::new();
    for x in &v {
        if !x.is_zero() {
            g = if g.is_empty() { x.mag.clone() } else { gcd_limbs(g, x.mag.clone()) };
        }
    }
    let d = Big { neg: last.neg, mag: g };
    v.iter().map(|x| big_div_exact(x, &d)).collect()
}

fn bp_deriv(v: &[Big]) -> Vec<Big> {
    bp_trim((1..v.len()).map(|i| v[i].mul(&Big::of_u64(i as u64))).collect())
}

/// The primitive pseudo-remainder of a by b (b ≠ 0).
fn bp_prem(a: &[Big], b: &[Big]) -> Vec<Big> {
    let mut r = bp_trim(a.to_vec());
    let lb = b.last().unwrap().clone();
    while r.len() >= b.len() && !r.is_empty() {
        let sh = r.len() - b.len();
        let lr = r.last().unwrap().clone().neg();
        let mut next: Vec<Big> = r.iter().map(|x| x.mul(&lb)).collect();
        for (j, bj) in b.iter().enumerate() {
            next[sh + j] = next[sh + j].add(&bj.mul(&lr));
        }
        r = bp_pp(next);
    }
    r
}

/// The primitive gcd with a positive leading coefficient (the primitive PRS).
fn bp_gcd(a: &[Big], b: &[Big]) -> Vec<Big> {
    let (mut x, mut y) = (bp_pp(a.to_vec()), bp_pp(b.to_vec()));
    while !y.is_empty() {
        let r = bp_prem(&x, &y);
        x = y;
        y = r;
    }
    bp_pp(x)
}

/// a / b over Z, exact by construction (b a primitive divisor of a).
fn bp_div_exact(a: &[Big], b: &[Big]) -> Vec<Big> {
    let mut r = bp_trim(a.to_vec());
    let lb = b.last().unwrap();
    let mut q = vec![Big::zero(); r.len().saturating_sub(b.len()) + 1];
    while r.len() >= b.len() && !r.is_empty() {
        let sh = r.len() - b.len();
        let t = big_div_exact(r.last().unwrap(), lb);
        for (j, bj) in b.iter().enumerate() {
            r[sh + j] = r[sh + j].add(&bj.mul(&t).neg());
        }
        q[sh] = t;
        r = bp_trim(r);
    }
    bp_trim(q)
}

/// The nonconstant square-free parts of a primitive g (Musser's algorithm by gcds).
fn bp_sqf_parts(g: &[Big]) -> Vec<Vec<Big>> {
    let mut c = bp_gcd(g, &bp_deriv(g));
    let mut w = bp_div_exact(g, &c);
    let mut out = Vec::new();
    while w.len() > 1 {
        let y = bp_gcd(&w, &c);
        let a_i = bp_div_exact(&w, &y);
        if a_i.len() > 1 {
            out.push(a_i);
        }
        c = bp_div_exact(&c, &y);
        w = y;
    }
    out
}

/// Whether the prime rule refuses a square-free primitive part h of degree ≥ 2, from its residues: over the odd primes
/// below 100, good primes (p ∤ lc, square-free mod p) are counted to 5 with the early exit at r = 1; refused when fewer than 5 are
/// good or the fewest factors exceed `FAC_MAX_R`. r by the checker's own distinct-degree factorisation.
fn prime_rule_refused(residues: &dyn Fn(u64) -> Vec<u64>, n: usize) -> bool {
    let mut good = 0;
    let mut min_r = usize::MAX;
    for p in first_odd_primes(FAC_SCAN) {
        let h = residues(p);
        if h[n] == 0 || !c_squarefree(&h, p) {
            continue;
        }
        good += 1;
        let r = c_ddf(&h, p).len();
        if r == 1 {
            return false;
        }
        min_r = min_r.min(r);
        if good == FAC_GOOD {
            break;
        }
    }
    good < FAC_GOOD || min_r > FAC_MAX_R
}

/// Whether a `POLY_FACTOR` call on f is refused by its rule, restated from f: g = pp(f)/x^k.
/// For deg g ≥ 2, the square-free shortcut at the first 3 odd primes not dividing lc(g). Square-free there: the prime rule on g.
/// Otherwise the Yun path: deg g above the Yun cap is refused; else the checker's own square-free decomposition, and the prime rule
/// on each part of degree ≥ 2.
fn factor_refused(a: &Arena, f: &PView, yun_cap: u32) -> bool {
    let terms = pp_int_terms(a, f);
    let k = terms.last().map_or(0, |t| t.0);
    let n = terms.first().map_or(0, |t| t.0) - k;
    if n <= 1 {
        return false;
    }
    let residues = |p: u64| -> Vec<u64> {
        let mut h = vec![0u64; n as usize + 1];
        for (e, neg, l) in &terms {
            let r = limbs_mod(l, p);
            h[(e - k) as usize] = if *neg && r != 0 { p - r } else { r };
        }
        h
    };
    let mut tested = 0;
    let mut shortcut = false;
    for p in first_odd_primes(FAC_SCAN) {
        if tested == FAC_SHORTCUT {
            break;
        }
        let h = residues(p);
        if h[n as usize] == 0 {
            continue;
        }
        tested += 1;
        if c_squarefree(&h, p) {
            shortcut = true;
            break;
        }
    }
    if shortcut {
        return prime_rule_refused(&residues, n as usize);
    }
    if n > yun_cap {
        return true;
    }
    let mut g = vec![Big::zero(); n as usize + 1];
    for (e, neg, l) in &terms {
        g[(e - k) as usize] = Big { neg: *neg, mag: l.clone() };
    }
    for part in bp_sqf_parts(&g) {
        let d = part.len() - 1;
        if d < 2 {
            continue;
        }
        let res = |p: u64| -> Vec<u64> { part.iter().map(|x| big_mod(x, p)).collect() };
        if prime_rule_refused(&res, d) {
            return true;
        }
    }
    false
}

/// Compares two coefficient cells, a missing one read as 0.
fn cmp_cells(a: &Arena, x: Option<u32>, y: Option<u32>) -> Ordering {
    match (x, y) {
        (Some(x), Some(y)) => cmp_rats(a, x, y),
        (Some(x), None) => a.sign[x as usize].cmp(&0),
        (None, Some(y)) => 0.cmp(&a.sign[y as usize]),
        (None, None) => Ordering::Equal,
    }
}

/// The canonical order: degree, then coefficients from the leading term down.
fn cmp_factors(a: &Arena, f: &PView, g: &PView) -> Ordering {
    let (df, dg) = (f.es[0], g.es[0]);
    if df != dg {
        return df.cmp(&dg);
    }
    for e in (0..=df).rev() {
        let x = f.es.iter().position(|&t| t == e).map(|i| f.cs[i]);
        let y = g.es.iter().position(|&t| t == e).map(|i| g.cs[i]);
        let o = cmp_cells(a, x, y);
        if o != Ordering::Equal {
            return o;
        }
    }
    Ordering::Equal
}

/// `POLY_FACTOR`'s certificate: the shape exactly (factors primitive, integer, nonconstant, lc > 0,
/// strictly increasing in the canonical order, so distinct; multiplicities ≥ 1 as u64; c canonical, nonzero); the identity
/// f = c·∏ F_i^{m_i} by `product_identity` (a proof); each factor's irreducibility (`irreducibility`): reducible is `V_WRONG`,
/// unproved is `V_IRRED_UNPROVED`.
fn check_factor(a: &Arena, f: &PView, res: u32, aux: [u32; 4]) -> u8 {
    let (Some(items), Some(mults)) = (lview(a, res), lview(a, aux[0])) else { return V_WRONG };
    let c = aux[1];
    if c as usize >= a.kind.len() || !mcell_ok(a, c) || !ccanon(a, c) || !cell_nonzero(a, c) || items.len() != mults.len() {
        return V_WRONG;
    }
    let mut views = Vec::with_capacity(items.len());
    for &x in &items {
        let Some(p) = pcanon(a, x) else { return V_WRONG };
        if p.cs.is_empty()
            || p.es[0] == 0
            || !p.cs.iter().all(|&y| is_int(a, y))
            || a.sign[p.cs[0] as usize] <= 0
            || int_content(a, &p) != vec![1u32]
        {
            return V_WRONG;
        }
        views.push(p);
    }
    if views.windows(2).any(|w| cmp_factors(a, &w[0], &w[1]) != Ordering::Less) {
        return V_WRONG;
    }
    let mut ms = Vec::with_capacity(mults.len());
    for &m in &mults {
        if !is_int(a, m) || !normal(a, m) || a.sign[m as usize] <= 0 {
            return V_WRONG;
        }
        let Some(v) = limbs_u64(&limbs_of(ds(a, m))) else { return V_WRONG };
        ms.push(v);
    }
    let factors: Vec<Fac> = views.iter().zip(ms.iter()).map(|(p, &m)| Fac::Poly(p, m)).collect();
    let iv = product_identity(a, f, c, &factors);
    if iv == V_WRONG {
        return V_WRONG;
    }
    let mut unproved = false;
    for p in &views {
        match irreducibility(a, p) {
            Irr::Reducible => return V_WRONG,
            Irr::Unproved => unproved = true,
            Irr::Proved => {}
        }
    }
    if iv != V_PASS {
        iv
    } else if unproved {
        V_IRRED_UNPROVED
    } else {
        V_PASS
    }
}

fn check_poly_op(op: u16, args: [u32; 3], res: u32, aux: [u32; 4], a: &Arena) -> u8 {
    let Some(f) = psmall(a, args[0]) else { return V_WRONG };
    let all_int = |p: &PView| p.cs.iter().all(|&x| is_int(a, x));
    let deg = |p: &PView| p.es.first().copied();
    match op {
        OP_POLY_PREM => {
            let Some(g) = psmall(a, args[1]) else { return V_WRONG };
            let (Some(r), Some(q)) = (pcanon(a, res), pcanon(a, aux[0])) else { return V_WRONG };
            if !all_int(&r) || !all_int(&q) {
                return V_WRONG;
            }
            let dg = deg(&g).unwrap_or(0);
            if deg(&r).is_some_and(|dr| dr >= dg) {
                return V_WRONG;
            }
            let delta = match deg(&f) {
                Some(d) if d >= dg => d - dg + 1,
                _ => 0,
            };
            // lc(g)^δ·f − q·g − r = 0
            identity_verdict(
                a,
                &[
                    ITerm { p: &f, q: None, scale: Some((g.cs[0], delta)), neg: false, deriv: false },
                    ITerm { p: &q, q: Some(&g), scale: None, neg: true, deriv: false },
                    ITerm { p: &r, q: None, scale: None, neg: true, deriv: false },
                ],
            )
        }
        OP_POLY_EXQUO => {
            let Some(g) = psmall(a, args[1]) else { return V_WRONG };
            let Some(q) = pcanon(a, res) else { return V_WRONG };
            if !all_int(&q) {
                return V_WRONG;
            }
            identity_verdict(
                a,
                &[
                    ITerm { p: &f, q: None, scale: None, neg: false, deriv: false },
                    ITerm { p: &q, q: Some(&g), scale: None, neg: true, deriv: false },
                ],
            )
        }
        OP_POLY_CONTENT => {
            let Some(p) = pcanon(a, res) else { return V_WRONG };
            let c = aux[0];
            if c as usize >= a.kind.len() || !mcell_ok(a, c) || !ccanon(a, c) {
                return V_WRONG;
            }
            if f.cs.is_empty() {
                return if p.cs.is_empty() && !cell_nonzero(a, c) { V_PASS } else { V_WRONG };
            }
            if p.cs.is_empty() || !cell_nonzero(a, c) || !all_int(&p) || a.sign[p.cs[0] as usize] <= 0 {
                return V_WRONG;
            }
            if int_content(a, &p) != vec![1u32] {
                return V_WRONG;
            }
            // f − c·p = 0
            identity_verdict(
                a,
                &[
                    ITerm { p: &f, q: None, scale: None, neg: false, deriv: false },
                    ITerm { p: &p, q: None, scale: Some((c, 1)), neg: true, deriv: false },
                ],
            )
        }
        // the shape, the two identities, then "greatest" by the cofactors' coprimality
        OP_POLY_GCD => {
            let Some(g) = psmall(a, args[1]) else { return V_WRONG };
            let (Some(h), Some(u), Some(v)) = (pcanon(a, res), pcanon(a, aux[0]), pcanon(a, aux[1])) else { return V_WRONG };
            let both_zero = f.cs.is_empty() && g.cs.is_empty();
            if h.cs.is_empty() {
                return if both_zero && u.cs.is_empty() && v.cs.is_empty() { V_PASS } else { V_WRONG };
            }
            if both_zero {
                return V_WRONG;
            }
            let lead = h.cs[0];
            if !(is_int(a, lead) && a.sign[lead as usize] > 0 && ds(a, lead) == [1u8]) {
                return V_WRONG;
            }
            let ident = |p: &PView, c: &PView| {
                identity_verdict(
                    a,
                    &[
                        ITerm { p, q: None, scale: None, neg: false, deriv: false },
                        ITerm { p: &h, q: Some(c), scale: None, neg: true, deriv: false },
                    ],
                )
            };
            let (i1, i2) = (ident(&f, &u), ident(&g, &v));
            if i1 == V_WRONG || i2 == V_WRONG {
                return V_WRONG;
            }
            let id_verdict = weaker(i1, i2);
            // the exact cases: a zero cofactor only with a zero argument, and then the other cofactor a nonzero constant
            let constant = |p: &PView| p.es.first() == Some(&0);
            if u.cs.is_empty() || v.cs.is_empty() {
                let other = if u.cs.is_empty() { &v } else { &u };
                return if constant(other) { id_verdict } else { V_WRONG };
            }
            if constant(&u) || constant(&v) {
                return id_verdict;
            }
            match gcd_coprime_modp(a, aux[0], aux[1]).0 {
                Some(true) => id_verdict,
                Some(false) => V_WRONG,
                None => V_ERROR_UNCHECKED,
            }
        }
        OP_POLY_SQFREE => check_sqfree(a, &f, res, aux[0]),
        OP_POLY_RATROOTS => check_ratroots(a, &f, res, aux),
        OP_POLY_FACTOR => check_factor(a, &f, res, aux),
        OP_POLY_REALROOTS => realroots::check_realroots(a, &f, res, aux),
        OP_POLY_DERIV => {
            let Some(z) = pcanon(a, res) else { return V_WRONG };
            // z − f′ = 0
            identity_verdict(
                a,
                &[
                    ITerm { p: &z, q: None, scale: None, neg: false, deriv: false },
                    ITerm { p: &f, q: None, scale: None, neg: true, deriv: true },
                ],
            )
        }
        _ => V_WRONG,
    }
}

#[cfg(test)]
mod big_tests {
    //! The signed big integers, checked against i128.
    use super::Big;

    fn of(x: i128) -> Big {
        let mut b = Big::of_u64((x.unsigned_abs() >> 64) as u64);
        b = b.mul(&Big::of_u64(1 << 32)).mul(&Big::of_u64(1 << 32)).add(&Big::of_u64(x.unsigned_abs() as u64));
        if x < 0 {
            b.neg()
        } else {
            b
        }
    }

    #[test]
    fn add_and_mul_agree_with_i128() {
        let vals: [i128; 11] = [0, 1, -1, 7, -7, u32::MAX as i128, -(u32::MAX as i128) - 1, 1 << 40, -(1 << 40) + 3, i64::MAX as i128, i64::MIN as i128];
        for &x in &vals {
            for &y in &vals {
                assert_eq!(of(x).add(&of(y)), of(x + y), "{x} + {y}");
                assert_eq!(of(x).mul(&of(y)), of(x * y), "{x} * {y}");
            }
        }
        // zero is never negative
        assert_eq!(of(5).add(&of(-5)).neg(), Big::zero());
        assert_eq!(of(-3).mul(&of(0)), Big::zero());
        assert_eq!(Big::of_i64(-1).neg(), Big::of_u64(1));
    }
}
