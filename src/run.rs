//! End to end for: each generated problem is computed with a trace, checked by the
//! independent checker and hashed. The run ID is the SHA-256 of one line per problem
//! ("id verdict trace-id"), so two runs agree exactly when every trace agrees.

use crate::check::{check_call, check_expr};
use crate::engine::{call, Limits, DEFAULT_LIMITS};
use crate::expr::parse;
use crate::gen::{MatProblems, Problems};
use crate::sha256::{sha256, sha256_hex};
use crate::tools::*;
use crate::trace::*;
use crate::value::*;

/// The tables of one solved problem: one top-level call (call ID 0) on two operands (0 and 1).
/// `expr` is the expression text of an `EVAL_EXPR` problem (empty otherwise): the checker reads it,
/// never the engine's parse tree.
#[derive(Clone, Debug)]
pub struct Solved {
    pub arena: Arena,
    pub trace: Trace,
    pub calls: Calls,
    pub args: [u32; 3],
    pub expr: String,
}

/// The step cap of `family`. EVAL_EXPR needs up
/// to about 5.4M steps on the gate's problems, so it gets 8,000,000, about 1.5x that. Every other
/// family keeps `DEFAULT_LIMITS`, so their limits and run IDs do not move. `DEFAULT_LIMITS` itself is
/// unchanged.
pub const EVAL_EXPR_MAX_STEPS: u32 = 8_000_000;

pub fn limits_for(family: u16) -> Limits {
    if family == OP_EVAL_EXPR {
        Limits { max_steps: EVAL_EXPR_MAX_STEPS, ..DEFAULT_LIMITS }
    } else {
        DEFAULT_LIMITS
    }
}

/// Computes `family` on two operand texts. For `OP_EVAL_EXPR` the first text is the expression and the
/// second is unused. Panics only on malformed operand text (a generator bug).
pub fn solve(family: u16, a_text: &str, b_text: &str, limits: &Limits) -> Solved {
    let mut arena = arena_new();
    let mut trace = trace_new();
    let mut calls = calls_new();
    let (args, expr) = if family == OP_EVAL_EXPR {
        let ei = push_expr(&mut arena, parse(a_text).expect("expression a"));
        ([ei, NO_VALUE, NO_VALUE], a_text.to_string())
    } else if is_poly_op(family) {
        // the operands are expanded polynomials in the notation
        let x = crate::poly::parse_poly(&mut arena, a_text).expect("polynomial a");
        // a one-argument operation has no second operand
        let y = if crate::tools::is_unary_poly_op(family) {
            NO_VALUE
        } else {
            crate::poly::parse_poly(&mut arena, b_text).expect("polynomial b")
        };
        ([x, y, NO_VALUE], String::new())
    } else {
        let x = push_text(&mut arena, a_text).expect("operand a");
        let y = push_text(&mut arena, b_text).expect("operand b");
        ([x, y, NO_VALUE], String::new())
    };
    call(family, args, &mut arena, &mut trace, &mut calls, limits);
    Solved { arena, trace, calls, args, expr }
}

/// Computes problem `i` of a matrix problem set: the matrices go into the arena as operands 0 and
/// 1 (the second only for the binary families), the family's opcode is call 0. Panics only on malformed
/// matrix text (a generator bug). `args` is [A, B or `NO_VALUE`, `NO_VALUE`].
pub fn solve_matrix_problem(p: &MatProblems, i: usize, limits: &Limits) -> Solved {
    let mut arena = arena_new();
    let mut trace = trace_new();
    let mut calls = calls_new();
    let matrix = |ar: &mut Arena, rows: u32, cols: u32, cells: &[String]| -> u32 {
        let ids: Vec<u32> = cells.iter().map(|t| push_text(ar, t).expect("matrix cell")).collect();
        push_mat(ar, rows, cols, &ids)
    };
    let a = matrix(&mut arena, p.a_rows[i], p.a_cols[i], &p.a_cells[i]);
    let b = if p.b_rows[i] > 0 || !p.b_cells[i].is_empty() { matrix(&mut arena, p.b_rows[i], p.b_cols[i], &p.b_cells[i]) } else { NO_VALUE };
    let args = [a, b, NO_VALUE];
    call(p.family[i], args, &mut arena, &mut trace, &mut calls, limits);
    Solved { arena, trace, calls, args, expr: String::new() }
}

pub fn verdict(s: &Solved) -> u8 {
    let c = &s.calls;
    if c.opcode[0] == OP_EVAL_EXPR {
        return check_expr(&s.expr, c.result[0], c.status[0], &s.arena);
    }
    check_call(c.opcode[0], s.args, c.result[0], c.aux[0], c.status[0], &s.arena)
}

/// The answer as a reader would want it.
pub fn answer_text(s: &Solved) -> String {
    let c = &s.calls;
    if c.status[0] != ERR_NONE {
        return format!("error: {}", error_text(c.status[0]));
    }
    if c.result[0] == NO_VALUE {
        return String::from("no solution");
    }
    let r = value_text(&s.arena, c.result[0]);
    if c.opcode[0] == OP_MAT_SOLVE && c.aux[0][1] != NO_VALUE {
        format!("a family of solutions: particular {r}, null space {}", value_text(&s.arena, c.aux[0][1]))
    } else if c.opcode[0] == crate::tools::OP_MAT_EIGVALS {
        let [times, rest, rest_times, _] = c.aux[0].map(|v| value_text(&s.arena, v));
        format!("rational eigenvalues {r}, multiplicities {times}; other factors {rest}, multiplicities {rest_times}")
    } else if c.opcode[0] == OP_RREF {
        format!("{r}, rank {}", value_text(&s.arena, c.aux[0][0]))
    } else if c.opcode[0] == OP_DIVMOD || c.opcode[0] == OP_POLY_DIVMOD {
        format!("quotient {r}, remainder {}", value_text(&s.arena, c.aux[0][0]))
    } else if c.opcode[0] == crate::tools::OP_POLY_PREM {
        format!("pseudo-remainder {r}, pseudo-quotient {}", value_text(&s.arena, c.aux[0][0]))
    } else if c.opcode[0] == crate::tools::OP_POLY_CONTENT {
        format!("content {}, primitive part {r}", value_text(&s.arena, c.aux[0][0]))
    } else if c.opcode[0] == crate::tools::OP_POLY_GCD {
        format!("gcd {r}, cofactors {}, {}", value_text(&s.arena, c.aux[0][0]), value_text(&s.arena, c.aux[0][1]))
    } else if c.opcode[0] == crate::tools::OP_POLY_SQFREE {
        // "squarefree c · (a₁) · (a₂)^2 · …", factors equal to 1 left out
        let items = crate::value::list_items(&s.arena, c.result[0]);
        let mut t = format!("squarefree {}", value_text(&s.arena, c.aux[0][0]));
        for (i, &x) in items.iter().enumerate() {
            let p = value_text(&s.arena, x);
            if p == "1" {
                continue;
            }
            // a one-term factor (x) is not parenthesised
            if p.contains(' ') {
                t.push_str(&format!(" · ({p})"));
            } else {
                t.push_str(&format!(" · {p}"));
            }
            if i > 0 {
                t.push_str(&format!("^{}", i + 1));
            }
        }
        t
    } else if c.opcode[0] == crate::tools::OP_POLY_RATROOTS {
        // "roots r₁ (multiplicity m₁), …; no other rational root", with the remaining factor h when h ≠ 1
        let roots = crate::value::list_items(&s.arena, c.result[0]);
        let mults = crate::value::list_items(&s.arena, c.aux[0][0]);
        let h = value_text(&s.arena, c.aux[0][1]);
        let rest = if h == "1" { String::new() } else { format!("; remaining factor {h}") };
        if roots.is_empty() {
            return format!("no rational root{rest}");
        }
        let parts: Vec<String> = roots
            .iter()
            .zip(mults.iter())
            .map(|(&x, &m)| format!("{} (multiplicity {})", value_text(&s.arena, x), value_text(&s.arena, m)))
            .collect();
        format!("roots {}; no other rational root{rest}", parts.join(", "))
    } else if c.opcode[0] == crate::tools::OP_POLY_REALROOTS {
        // one open interval per distinct real root
        let lo = crate::value::list_items(&s.arena, c.result[0]);
        let hi = crate::value::list_items(&s.arena, c.aux[0][0]);
        if lo.is_empty() {
            return String::from("no real root");
        }
        let parts: Vec<String> =
            lo.iter().zip(hi.iter()).map(|(&x, &y)| format!("({}, {})", value_text(&s.arena, x), value_text(&s.arena, y))).collect();
        format!("real roots, one in each of {}", parts.join(", "))
    } else if c.opcode[0] == crate::tools::OP_POLY_FACTOR {
        // "factors c · F₁ · (F₂)^m₂ · …"; a one-term factor is not parenthesised, an exponent shown only when m > 1
        let items = crate::value::list_items(&s.arena, c.result[0]);
        let mults = crate::value::list_items(&s.arena, c.aux[0][0]);
        let mut t = format!("factors {}", value_text(&s.arena, c.aux[0][1]));
        for (&x, &m) in items.iter().zip(mults.iter()) {
            let p = value_text(&s.arena, x);
            if p.contains(' ') {
                t.push_str(&format!(" · ({p})"));
            } else {
                t.push_str(&format!(" · {p}"));
            }
            let m = value_text(&s.arena, m);
            if m != "1" {
                t.push_str(&format!("^{m}"));
            }
        }
        t
    } else {
        r
    }
}

/// Per-problem results of one run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    pub trace_id: Vec<[u8; 32]>,
    pub verdict: Vec<u8>,
    pub answer: Vec<String>,
    pub steps: Vec<u32>,
}

/// Solves and checks every problem with the one `limits` given. Callers must pass
/// `limits_for(family)`: an expression run under `DEFAULT_LIMITS` turns the seed-1 problems that need
/// over 4M steps into TooLarge.
pub fn run_problems(p: &Problems, limits: &Limits) -> Report {
    run_problems_with(p, limits, |_| {})
}

/// `run_problems`, also handing each solved problem to `each` in id order, so a caller can render
/// every problem without solving it a second time. Callers must pass `limits_for(family)`: an
/// expression run under `DEFAULT_LIMITS` turns the seed-1 problems that need over 4M steps into
/// TooLarge.
pub fn run_problems_with(p: &Problems, limits: &Limits, mut each: impl FnMut(&Solved)) -> Report {
    let mut r = Report::default();
    for i in 0..p.id.len() {
        let s = solve(p.family[i], &p.a_text[i], &p.b_text[i], limits);
        each(&s);
        r.trace_id.push(trace_id(&s.arena, &s.trace, &s.calls));
        r.verdict.push(verdict(&s));
        r.answer.push(answer_text(&s));
        r.steps.push(s.trace.kind.len() as u32);
    }
    r
}

fn hex(b: &[u8; 32]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// One line per problem: "id verdict trace-id-hex".
pub fn id_lines(r: &Report) -> String {
    let mut s = String::new();
    for i in 0..r.trace_id.len() {
        s.push_str(&format!("{i} {} {}\n", r.verdict[i], hex(&r.trace_id[i])));
    }
    s
}

pub fn run_id(r: &Report) -> [u8; 32] {
    sha256(id_lines(r).as_bytes())
}

pub fn run_id_hex(r: &Report) -> String {
    sha256_hex(id_lines(r).as_bytes())
}
