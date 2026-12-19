//! The explanation renderer: a pure function from the trace to text, one fixed
//! template per step kind. It reads only the trace and the arena, so the text can never claim a
//! step that did not happen. `full` writes every step, indented by call depth; `summary` writes
//! one line per top-level call.

use crate::expr::op_symbol;
use crate::tools::{error_text, tool_name, OP_DIVMOD, OP_EVAL_EXPR, OP_MAT_EIGVALS, OP_MAT_SOLVE, OP_POLY_CONTENT, OP_POLY_DIVMOD, OP_POLY_FACTOR, OP_POLY_GCD, OP_POLY_PREM, OP_POLY_RATROOTS, OP_POLY_REALROOTS, OP_POLY_SQFREE, TOOLS};
use crate::trace::*;
use crate::value::{value_text, Arena, KIND_RAT};

fn val(a: &Arena, v: u32) -> String {
    if v == NO_VALUE {
        String::from("?")
    } else {
        value_text(a, v)
    }
}

/// An operand of an APPLY row. A rational is parenthesised, so a refused `(7/2) ^ 2` cannot be read as
/// `7/2 ^ 2`, which would parse as `7 / (2 ^ 2)`.
fn operand(a: &Arena, v: u32) -> String {
    if v != NO_VALUE && (v as usize) < a.kind.len() && a.kind[v as usize] == KIND_RAT {
        format!("({})", val(a, v))
    } else {
        val(a, v)
    }
}

/// The expression of a `PARSE` step as infix text, parenthesised so the precedence the parser
/// resolved is visible. Renders `?` rather than panicking if the index is out of range, because the
/// renderer must be a total function of the trace.
fn expr_text(a: &Arena, ei: u32) -> String {
    match a.exprs.get(ei as usize) {
        Some(e) if !e.is_empty() => e.to_text(e.root),
        _ => String::from("?"),
    }
}

/// Size (absolute value) of an integer row as text.
fn size(a: &Arena, v: u32) -> String {
    let t = val(a, v);
    t.strip_prefix('-').map(String::from).unwrap_or(t)
}

fn sign_word(code: u32) -> &'static str {
    match code {
        0 => "zero",
        1 => "positive",
        _ => "negative",
    }
}

/// The error code of a CALL step, from its ERROR child (the first one after it with it as parent).
fn call_error(t: &Trace, id: usize) -> u8 {
    for i in id + 1..t.kind.len() {
        if t.parent[i] == id as u32 && t.kind[i] == K_ERROR {
            return t.ins[i][0] as u8;
        }
    }
    0
}

fn call_line(a: &Arena, t: &Trace, i: usize) -> String {
    let [op, x, y] = t.ins[i];
    let op = op as u16;
    // `EVAL_EXPR`'s first argument is an index into `arena.exprs`, not into the value table, so it
    // is the one call whose arguments are not rendered with `val`
    let mut s = if op == OP_EVAL_EXPR {
        format!("{}({})", tool_name(op), expr_text(a, x))
    } else if TOOLS.get(op as usize).map_or(false, |t| t.arity == 1) {
        format!("{}({})", tool_name(op), val(a, x))
    } else {
        format!("{}({}, {})", tool_name(op), val(a, x), val(a, y))
    };
    let [res, aux0] = t.outs[i];
    if res == NO_VALUE && op == OP_MAT_SOLVE && call_error(t, i) == 0 {
        // an outcome, not an error: the system has no solution
        s.push_str(" = no solution");
    } else if res == NO_VALUE {
        s.push_str(&format!(": error, {}", error_text(call_error(t, i))));
    } else if op == OP_DIVMOD || op == OP_POLY_DIVMOD {
        s.push_str(&format!(" = quotient {}, remainder {}", val(a, res), val(a, aux0)));
    } else if op == OP_POLY_PREM {
        s.push_str(&format!(" = pseudo-remainder {}, pseudo-quotient {}", val(a, res), val(a, aux0)));
    } else if op == OP_POLY_CONTENT {
        s.push_str(&format!(" = content {}, primitive part {}", val(a, aux0), val(a, res)));
    } else if op == OP_POLY_GCD {
        // the trace row holds the first cofactor only; the call record holds both
        s.push_str(&format!(" = gcd {}, first cofactor {}", val(a, res), val(a, aux0)));
    } else if op == OP_POLY_SQFREE {
        s.push_str(&format!(" = square-free factors {}, content {}", val(a, res), val(a, aux0)));
    } else if op == OP_POLY_FACTOR {
        // the trace row holds the factors and their multiplicities; c is in the call record
        s.push_str(&format!(" = factors {}, multiplicities {}", val(a, res), val(a, aux0)));
    } else if op == OP_POLY_REALROOTS {
        // the trace row holds the ends; p is in the call record
        s.push_str(&format!(" = one real root in each interval, left ends {}, right ends {}", val(a, res), val(a, aux0)));
    } else if op == OP_MAT_EIGVALS {
        // the polynomial and its other factors are in the call record
        s.push_str(&format!(" = rational eigenvalues {}, multiplicities {}", val(a, res), val(a, aux0)));
    } else if op == OP_POLY_RATROOTS {
        // the trace row holds the roots and their multiplicities; h and c are in the call record
        s.push_str(&format!(" = rational roots {}, multiplicities {}", val(a, res), val(a, aux0)));
    } else {
        s.push_str(&format!(" = {}", val(a, res)));
    }
    s
}

fn sign_rule_line(ins: [u32; 3]) -> String {
    let [sa, sb, r] = ins;
    let mut s = String::new();
    if r & RULE_NEGATED_B != 0 {
        s.push_str("subtracting is adding the opposite; ");
    }
    let (wa, wb) = (sign_word(sa), sign_word(sb));
    s.push_str(&match r & 15 {
        RULE_B_ZERO => String::from("the second number is 0: the result is the first"),
        RULE_A_ZERO => String::from("the first number is 0: the result is the second"),
        RULE_SAME_SIGN => format!("signs {wa} and {wb}: add the sizes, keep the sign"),
        _ => format!("signs {wa} and {wb} differ: subtract the smaller size from the larger, keep the larger's sign"),
    });
    s
}

/// One step as one line of text (no indentation).
pub fn step_line(a: &Arena, t: &Trace, i: usize) -> String {
    let ins = t.ins[i];
    let outs = t.outs[i];
    let col = t.pos[i] + 1;
    match t.kind[i] {
        K_CALL => call_line(a, t, i),
        K_ERROR => format!("error: {}", error_text(ins[0] as u8)),
        K_CONST => format!("the number {}", ins[0]),
        K_ABS => format!("|{}| = {}", val(a, ins[0]), val(a, outs[0])),
        K_NEGATE => format!("negate {}: {}", val(a, ins[0]), val(a, outs[0])),
        K_APPLY_SIGN => format!("apply the sign: {}", val(a, outs[0])),
        K_COMPARE => {
            let w = ["smaller", "equal", "larger"][outs[0] as usize];
            format!("compare sizes {} and {}: {w}", size(a, ins[0]), size(a, ins[1]))
        }
        K_SIGN_RULE => sign_rule_line(ins),
        K_COL_ADD => format!(
            "column {col}: {} + {} + carry {} = {}, write {}, carry {}",
            ins[0], ins[1], ins[2], ins[0] + ins[1] + ins[2], outs[0], outs[1]
        ),
        K_FINAL_CARRY => format!("column {col}: write the final carry {}", ins[0]),
        K_COL_SUB => {
            let ten = if outs[1] == 1 { " + 10" } else { "" };
            format!("column {col}: {} - {} - borrow {}{ten} = {}, borrow {}", ins[0], ins[1], ins[2], outs[0], outs[1])
        }
        K_MUL_SIGN => format!("signs {} and {}: the product is {}", sign_word(ins[0]), sign_word(ins[1]), sign_word(outs[0])),
        K_ZERO_FACTOR => String::from("a factor is 0, so the product is 0"),
        K_DIGIT_MUL => format!(
            "column {col}: {} x {} + carry {} = {}, write {}, carry {}",
            ins[0], ins[1], ins[2], ins[0] * ins[1] + ins[2], outs[0], outs[1]
        ),
        K_SKIP_ROW => format!("digit {} of the second factor is 0: its row is 0, skip it", ins[0] + 1),
        K_SHIFT_ROW => format!("row for digit {} (place {}): {}", ins[1], ins[0] + 1, val(a, outs[0])),
        K_BRING_DOWN => format!("bring down {}: current {}", ins[0], val(a, outs[0])),
        K_TRIAL_QUOTIENT => format!("largest digit d with d x {} <= {}: {}", val(a, ins[2]), val(a, ins[0]), ins[1]),
        K_QUOT_REM => format!("dividing the sizes gives quotient {}, remainder {}", val(a, ins[0]), val(a, ins[1])),
        K_EUCLID_FIX => String::from(match ins[2] {
            FIX_KEEP => "the dividend is not negative and the divisor is positive: keep quotient and remainder",
            FIX_NEGATE_Q => "the dividend is not negative and the divisor is negative: negate the quotient, keep the remainder",
            FIX_EXACT_NEGATIVE => "the dividend is negative and the remainder is 0: the quotient takes the opposite of the divisor's sign",
            _ => "the dividend is negative and the remainder is not 0: quotient size + 1, remainder = |divisor| - remainder, so 0 <= r < |divisor|",
        }),
        K_DIVMOD_RESULT => format!("so {} = {} x {} + {}", val(a, ins[0]), val(a, ins[1]), val(a, ins[2]), val(a, outs[0])),
        K_EUCLID_STEP => format!("Euclid: {} = {} x {} + {}", val(a, ins[0]), val(a, outs[0]), val(a, ins[1]), val(a, outs[1])),
        K_BEZOUT => format!(
            "gcd {}: {} x a + {} x b = {}, and a = {} x {}, b = {} x {}",
            val(a, ins[2]), val(a, ins[0]), val(a, ins[1]), val(a, ins[2]), val(a, ins[2]), val(a, outs[0]), val(a, ins[2]), val(a, outs[1])
        ),
        K_GCD_ZERO => String::from("both numbers are 0: the gcd is 0 by convention"),
        K_PROMOTE => format!("treat the integer {} as the fraction {}", val(a, ins[0]), val(a, outs[0])),
        K_MAKE_RAT => format!("in lowest terms: {}", val(a, outs[0])),
        K_POW_TRIVIAL => String::from(match ins[0] {
            POW_EXP_ZERO => "the exponent is 0: the power is 1",
            POW_BASE_ZERO => "the base is 0 and the exponent is positive: the power is 0",
            _ => "the base is 1 or -1: the power is 1, or -1 for -1 to an odd exponent",
        }),
        K_POW_BIT => {
            if first_pow_bit(t, i) {
                format!("top exponent bit: start with the base {}", val(a, outs[0]))
            } else if ins[0] == 1 {
                format!("exponent bit {} is 1: square, then multiply by the base: {}", ins[1], val(a, outs[0]))
            } else {
                format!("exponent bit {} is 0: square: {}", ins[1], val(a, outs[0]))
            }
        }
        K_PARSE => format!(
            "read the expression as {}: {} nodes, applied innermost first",
            expr_text(a, ins[0]),
            ins[1]
        ),
        K_APPLY => {
            let sym = op_symbol(ins[0] as u16);
            let (l, r) = (operand(a, ins[1]), operand(a, ins[2]));
            if outs[0] == NO_VALUE {
                format!("{l} {sym} {r}: refused")
            } else {
                format!("{l} {sym} {r} = {}", val(a, outs[0]))
            }
        }
        // ins[0] is a raw degree, not an arena index
        K_PREM_STEP => format!(
            "pseudo-divide at degree {}: coefficient {}, scale by {}, quotient term {}",
            ins[0],
            if ins[1] == NO_VALUE { "0".to_string() } else { val(a, ins[1]) },
            val(a, ins[2]),
            if outs[0] == NO_VALUE { "0".to_string() } else { val(a, outs[0]) }
        ),
        // ins are raw degrees and δ; pos is the step index, 0 for the swap
        K_SUBRES_STEP if t.pos[i] == 0 => format!("swap the arguments: degree {} below degree {}", ins[0], ins[1]),
        K_SUBRES_STEP => format!(
            "subresultant step {}: degree {} by degree {}, δ = {}, divide the next remainder by {}, ψ = {}",
            t.pos[i],
            ins[0],
            ins[1],
            ins[2],
            if outs[0] == NO_VALUE { "-".to_string() } else { val(a, outs[0]) },
            if outs[1] == NO_VALUE { "-".to_string() } else { val(a, outs[1]) }
        ),
        // ins are raw numbers; deg d is NO_VALUE when d is the zero polynomial; pos is i
        K_YUN_STEP => format!(
            "Yun step {}: deg c {}, deg d {}, factor a_{} = {}",
            ins[0],
            ins[1],
            if ins[2] == NO_VALUE { "- (d = 0)".to_string() } else { ins[2].to_string() },
            ins[0],
            if outs[0] == NO_VALUE { "?".to_string() } else { val(a, outs[0]) }
        ),
        // ins are raw (p, r or the square-free result, n); pos 0 bad, 1 counted, 2 chosen, 3 early exit, 4 shortcut
        K_FACTOR_PRIME => {
            let (p, v, n) = (ins[0], ins[1], ins[2]);
            match t.pos[i] {
                0 => format!("prime {p}: bad for degree {n} (divides the leading coefficient, or not square-free mod {p})"),
                1 => format!("prime {p}: good, {v} factors mod {p}"),
                2 => format!("prime {p}: chosen, {v} factors mod {p}"),
                3 => format!("prime {p}: irreducible mod {p}, so the degree-{n} part is irreducible"),
                _ if v == 1 => format!("prime {p}: the degree-{n} part is square-free mod {p}"),
                _ => format!("prime {p}: the degree-{n} part is not square-free mod {p}"),
            }
        }
        // ins are raw (p, step kind, index)
        K_MODP_POLY => {
            let what = ["reduce", "derivative", "remainder", "gcd", "multiply and reduce", "x^p", "Berlekamp row", "elimination"];
            format!("mod {}: {} {}", ins[0], what.get(ins[1] as usize).copied().unwrap_or("step"), ins[2])
        }
        // ins (j or NO_VALUE, m raw, h); outs (coefficient, bound)
        K_COEFF_BOUND => match t.pos[i] {
            0 => format!("candidate of degree {}: coefficient {} is {}, past the bound {}, dropped", ins[1], ins[0], val(a, outs[0]), val(a, outs[1])),
            _ => format!("quotient coefficient {} is past the bound {} for a degree-{} factor: the division fails", val(a, outs[0]), val(a, outs[1]), ins[1]),
        },
        // raw numbers below p
        K_MODP_STEP => match t.pos[i] {
            0 => format!("{} + {}·{} = {}", ins[2], ins[0], ins[1], outs[0]),
            1 => format!("{} - {}·{} = {}", ins[2], ins[0], ins[1], outs[0]),
            _ => format!("inverse of {} is {}", ins[0], outs[0]),
        },
        // raw numbers are the index, d, σ's code, V, counts, exponents and decimals
        K_STURM_SEQ if t.pos[i] == 0 => format!("sign sequence: S_0 = {}, S_1 = {}", val(a, outs[0]), val(a, outs[1])),
        K_STURM_SEQ if ins[2] == 2 => format!("sign sequence: the remainder after S_{} is 0, so it ends", t.pos[i]),
        K_STURM_SEQ => format!("sign sequence: S_{} = {}, the remainder with its sign turned, divided by {}", t.pos[i] + 1, val(a, outs[0]), val(a, outs[1])),
        K_STURM_VAR if t.pos[i] == 1 => format!("at x = {}: a root", val(a, ins[0])),
        K_STURM_VAR => format!("at x = {}: {} sign changes", val(a, ins[0]), if outs[0] == NO_VALUE { "?".to_string() } else { outs[0].to_string() }),
        K_STURM_SIGN => format!("S_{} at x = {} is {}", ins[1], val(a, ins[0]), ["zero", "positive", "negative"].get(outs[0] as usize).copied().unwrap_or("?")),
        K_ROOT_INTERVAL => format!(
            "between {} and {}: {} real roots{}",
            val(a, ins[0]),
            val(a, ins[1]),
            ins[2],
            if t.pos[i] == 3 { format!(", split at {}", val(a, outs[0])) } else { String::new() }
        ),
        K_ROOT_BOUND => format!("every nonzero real root is between 10^-{} and 10^{} in size", outs[0], outs[1]),
        K_CHAR_STEP if t.pos[i] == 0 => format!("in whole numbers: {} times the matrix is {}", val(a, ins[1]), val(a, outs[0])),
        K_CHAR_STEP => format!("coefficient {}: minus the trace {}, over {}, is {}", t.pos[i], val(a, ins[1]), t.pos[i], val(a, outs[0])),
        K_EIGENVALUE => format!("{} is 0 at x = {}: an eigenvalue", val(a, ins[0]), val(a, outs[0])),
        K_SHIFT => format!("take {} off the diagonal: {}", val(a, ins[1]), val(a, outs[0])),
        K_DERIVED => format!("the derivative of {} is {}", val(a, ins[0]), val(a, outs[0])),
        K_NEWTON_POINT => format!("the two closest roots should be near a Newton step from {}", val(a, ins[0])),
        K_SPLIT_POINT => format!("try the split point {}{}", val(a, ins[0]), if outs[0] == 2 { ": a root, so not used" } else { "" }),
        // ins[0] is a raw k
        K_ZERO_ROOT => format!("x^{} divides the primitive part: root 0 of multiplicity {}", ins[0], ins[0]),
        // ins are the candidate p and q; outs[0] a raw multiplicity; pos 0 tried, 1 Cauchy drop, 2 pre-test drop
        K_ROOT_CANDIDATE => {
            let r = if val(a, ins[1]) == "1" { val(a, ins[0]) } else { format!("{}/{}", val(a, ins[0]), val(a, ins[1])) };
            match t.pos[i] {
                1 => format!("candidate {r}: outside the Cauchy bound, dropped"),
                2 => format!("candidate {r}: fails the g(1), g(-1) divisibility pre-test, dropped"),
                _ if outs[0] == 0 || outs[0] == NO_VALUE => format!("candidate {r}: not a root"),
                _ => format!("candidate {r}: a root of multiplicity {}", outs[0]),
            }
        }
        K_POLY_DIV_STEP => format!(
            "divide the leading term: degree {}, {} / {} = {}",
            ins[0],
            val(a, ins[1]),
            val(a, ins[2]),
            val(a, outs[0])
        ),
        K_ROW_SWAP => format!("swap rows {} and {}: row {} has a 0 where the pivot must be", ins[0] + 1, ins[1] + 1, ins[0] + 1),
        K_PIVOT => format!(
            "pivot: row {}, column {}, value {} (previous pivot {})",
            ins[0] + 1,
            ins[1] + 1,
            val(a, outs[0]),
            val(a, outs[1])
        ),
        K_BAREISS_UPDATE => format!(
            "row {}, column {}: (pivot {} x entry - factor x pivot-row entry) / {} = {} / {} = {}",
            (t.pos[i] >> 8) + 1,
            (t.pos[i] & 255) + 1,
            val(a, ins[2]),
            val(a, ins[1]),
            val(a, ins[0]),
            val(a, ins[1]),
            val(a, outs[0])
        ),
        K_RREF_SCALE => match ins[2] {
            0 => format!("row {}: multiply by {}, the lcm of its denominators, so every entry is an integer", ins[0] + 1, val(a, ins[1])),
            1 => format!("row {}: divide by the last pivot {} to read the rational entries", ins[0] + 1, val(a, ins[1])),
            _ => format!("null-space vector {}: divide by the last pivot {} to read the rational entries", ins[0] + 1, val(a, ins[1])),
        },
        k => format!("step kind {k}"),
    }
}

/// True for the first POW_BIT under its call: the top exponent bit, where the power starts.
fn first_pow_bit(t: &Trace, i: usize) -> bool {
    let p = t.parent[i];
    let start = if p == NO_PARENT { 0 } else { p as usize + 1 };
    (start..i).all(|j| !(t.parent[j] == p && t.kind[j] == K_POW_BIT))
}

/// Every step, two spaces of indentation per call depth.
pub fn render_full(a: &Arena, t: &Trace) -> String {
    let mut depth = vec![0u32; t.kind.len()];
    let mut out = String::new();
    for i in 0..t.kind.len() {
        let p = t.parent[i];
        let d = if p == NO_PARENT { 0 } else { depth[p as usize] + 1 };
        depth[i] = d;
        for _ in 0..d {
            out.push_str("  ");
        }
        out.push_str(&step_line(a, t, i));
        out.push('\n');
    }
    out
}

/// One line per top-level call.
pub fn render_summary(a: &Arena, t: &Trace) -> String {
    let mut out = String::new();
    for i in 0..t.kind.len() {
        if t.parent[i] == NO_PARENT && t.kind[i] == K_CALL {
            out.push_str(&call_line(a, t, i));
            out.push('\n');
        }
    }
    out
}
