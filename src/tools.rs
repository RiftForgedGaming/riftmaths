//! The tool contract: a tool is a row in a static table, an error is a value.
//! Opcodes are fixed numbers; they appear in traces and trace IDs, so they never change meaning.

use crate::value::{KIND_EXPR, KIND_INT, KIND_LIST, KIND_MAT, KIND_POLY, KIND_RAT};

pub const OP_NONE: u16 = 0;
pub const OP_ADD: u16 = 1;
pub const OP_SUB: u16 = 2;
pub const OP_MUL: u16 = 3;
pub const OP_DIVMOD: u16 = 4;
pub const OP_GCD: u16 = 5;
pub const OP_RAT_ADD: u16 = 6;
pub const OP_RAT_SUB: u16 = 7;
pub const OP_RAT_MUL: u16 = 8;
pub const OP_RAT_DIV: u16 = 9;
pub const OP_RAT_REDUCE: u16 = 10;
pub const OP_POW: u16 = 11;
pub const OP_EVAL_EXPR: u16 = 12;
/// A matrix is a `KIND_MAT` arena value; `args` are
/// matrix indices and the result is a matrix, a scalar, or (for `MAT_SOLVE` with no solution) no value.
pub const OP_MAT_ADD: u16 = 13;
pub const OP_MAT_MUL: u16 = 14;
pub const OP_MAT_TRANSPOSE: u16 = 15;
pub const OP_RREF: u16 = 16;
pub const OP_RANK: u16 = 17;
pub const OP_DET: u16 = 18;
pub const OP_INV: u16 = 19;
pub const OP_MAT_SOLVE: u16 = 20;
/// Compare two rationals: -1, 0 or 1 by exact cross-multiplication.
pub const OP_RAT_CMP: u16 = 21;
/// Univariate polynomials over Q. `POLY_DIVMOD` returns the quotient as the result and the
/// remainder in `aux[0]`.
pub const OP_POLY_ADD: u16 = 22;
pub const OP_POLY_SUB: u16 = 23;
pub const OP_POLY_MUL: u16 = 24;
pub const OP_POLY_DIVMOD: u16 = 25;
/// The integer building blocks. `POLY_PREM(f, g)` over Z[x]: the pseudo-remainder r
/// as the result, the pseudo-quotient q in `aux[0]`, lc(g)^δ·f = q·g + r with δ = max(deg f − deg g + 1, 0).
/// `POLY_CONTENT(f)` over Q: the primitive part as the result (integer, gcd 1, leading coefficient > 0), the content c
/// in `aux[0]`, f = c·p. `POLY_EXQUO(f, g)` over Z[x]: q with f = q·g exactly, else `BadArg`. `POLY_DERIV(f)`: f′.
pub const OP_POLY_PREM: u16 = 26;
pub const OP_POLY_CONTENT: u16 = 27;
pub const OP_POLY_EXQUO: u16 = 28;
pub const OP_POLY_DERIV: u16 = 29;
/// `POLY_GCD(f, g)` over Q: the monic gcd h; `aux[0]` u and `aux[1]` v with
/// f = h·u and g = h·v (gcd(0, 0) = 0).
pub const OP_POLY_GCD: u16 = 30;
/// `POLY_SQFREE(f)` over Q, f ≠ 0: the list [a₁, …, a_k] of primitive integer
/// polynomials (lc > 0, square-free, pairwise coprime; a_i = 1 where no factor has multiplicity i; a_k ≠ 1) as the result,
/// the content c in `aux[0]`, f = c·∏ a_iⁱ. A nonzero constant gives the empty list.
pub const OP_POLY_SQFREE: u16 = 31;
/// `POLY_RATROOTS(f)` over Q, f ≠ 0: the list of distinct rational
/// roots, increasing, as the result; `aux[0]` the list of their multiplicities; `aux[1]` the cofactor h (primitive, lc > 0,
/// no rational root); `aux[2]` the content c; f = c·∏ (q_i x − p_i)^{m_i}·h.
pub const OP_POLY_RATROOTS: u16 = 32;
/// `POLY_FACTOR(f)` over Q, f ≠ 0: the list of distinct irreducible factors
/// (primitive, lc > 0, in the canonical order: degree, then coefficients from the leading term down) as the result; `aux[0]`
/// the list of multiplicities; `aux[1]` the content c; f = c·∏ F_i^{m_i}.
pub const OP_POLY_FACTOR: u16 = 33;
/// `POLY_REALROOTS(f)` over Q, f ≠ 0: one open rational interval per distinct real
/// root. The list of left ends, increasing, as the result; `aux[0]` the right ends; `aux[1]` p, the square-free part of f
/// (primitive, lc > 0). No end is a root.
pub const OP_POLY_REALROOTS: u16 = 34;

/// An argument that is an **expression index**, not a value index. Distinct from every
/// `KIND_*` so a mis-typed call cannot be mistaken for a value.
pub const ARG_EXPR: u8 = 200;

/// `status` column values. 0 is success; the rest mirror `ToolError`.
pub const ERR_NONE: u8 = 0;
pub const ERR_DIV_BY_ZERO: u8 = 1;
pub const ERR_TOO_LARGE: u8 = 2;
pub const ERR_BAD_ARG: u8 = 3;
/// A call of any opcode stopped by `Limits::max_steps` is reported as `ERR_STEP_CAP`.
/// `ERR_TOO_LARGE` means a refusal by a cap or an over-long value. The checker cannot recompute a
/// stopped call, so it is always unchecked.
pub const ERR_STEP_CAP: u8 = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ToolError {
    DivByZero,
    TooLarge,
    BadArg,
    StepCap,
}

pub fn error_code(e: ToolError) -> u8 {
    match e {
        ToolError::DivByZero => ERR_DIV_BY_ZERO,
        ToolError::TooLarge => ERR_TOO_LARGE,
        ToolError::BadArg => ERR_BAD_ARG,
        ToolError::StepCap => ERR_STEP_CAP,
    }
}

pub fn error_text(code: u8) -> &'static str {
    match code {
        ERR_NONE => "none",
        ERR_DIV_BY_ZERO => "division by zero",
        ERR_TOO_LARGE => "too large",
        ERR_STEP_CAP => "step cap reached",
        _ => "bad argument",
    }
}

/// `MAT_CHARPOLY(A)` is det(xI − A). `MAT_EIGVALS(A)`: the distinct rational eigenvalues,
/// increasing; `aux` their multiplicities, the other factors of the characteristic polynomial (as `POLY_FACTOR` gives them), those
/// factors' multiplicities, and the polynomial. `MAT_EIGVECS(A, λ)`: a basis of the solutions of A·v = λ·v, one column each, in
/// `MAT_SOLVE`'s form; `BadArg` if λ is not an eigenvalue.
pub const OP_MAT_CHARPOLY: u16 = 35;
pub const OP_MAT_EIGVALS: u16 = 36;
pub const OP_MAT_EIGVECS: u16 = 37;
/// `EXPR_FORM(f)` is f in its fixed form.
pub const OP_EXPR_FORM: u16 = 38;
/// `DERIV(f, z)` is the derivative of f for the letter z. Every other letter is a constant.
pub const OP_DERIV: u16 = 39;
/// Argument kind slot that is not used.
pub const ARG_NONE: u8 = 255;

#[derive(Clone, Copy, Debug)]
pub struct Tool {
    pub opcode: u16,
    pub name: &'static str,
    pub arity: u8,
    pub arg_kinds: [u8; 3],
    pub result_kind: u8,
}

const fn tool(opcode: u16, name: &'static str, arity: u8, a: u8, b: u8, result_kind: u8) -> Tool {
    Tool { opcode, name, arity, arg_kinds: [a, b, ARG_NONE], result_kind }
}

/// Indexed by opcode. A rational argument slot also takes an integer (promoted to n/1).
pub const TOOLS: [Tool; 40] = [
    tool(OP_NONE, "NONE", 0, ARG_NONE, ARG_NONE, ARG_NONE),
    tool(OP_ADD, "ADD", 2, KIND_INT, KIND_INT, KIND_INT),
    tool(OP_SUB, "SUB", 2, KIND_INT, KIND_INT, KIND_INT),
    tool(OP_MUL, "MUL", 2, KIND_INT, KIND_INT, KIND_INT),
    tool(OP_DIVMOD, "DIVMOD", 2, KIND_INT, KIND_INT, KIND_INT),
    tool(OP_GCD, "GCD", 2, KIND_INT, KIND_INT, KIND_INT),
    tool(OP_RAT_ADD, "RAT_ADD", 2, KIND_RAT, KIND_RAT, KIND_RAT),
    tool(OP_RAT_SUB, "RAT_SUB", 2, KIND_RAT, KIND_RAT, KIND_RAT),
    tool(OP_RAT_MUL, "RAT_MUL", 2, KIND_RAT, KIND_RAT, KIND_RAT),
    tool(OP_RAT_DIV, "RAT_DIV", 2, KIND_RAT, KIND_RAT, KIND_RAT),
    tool(OP_RAT_REDUCE, "RAT_REDUCE", 2, KIND_INT, KIND_INT, KIND_RAT),
    tool(OP_POW, "POW", 2, KIND_INT, KIND_INT, KIND_INT),
    tool(OP_EVAL_EXPR, "EVAL_EXPR", 1, ARG_EXPR, ARG_NONE, KIND_INT),
    tool(OP_MAT_ADD, "MAT_ADD", 2, KIND_MAT, KIND_MAT, KIND_MAT),
    tool(OP_MAT_MUL, "MAT_MUL", 2, KIND_MAT, KIND_MAT, KIND_MAT),
    tool(OP_MAT_TRANSPOSE, "MAT_TRANSPOSE", 1, KIND_MAT, ARG_NONE, KIND_MAT),
    tool(OP_RREF, "RREF", 1, KIND_MAT, ARG_NONE, KIND_MAT),
    tool(OP_RANK, "RANK", 1, KIND_MAT, ARG_NONE, KIND_INT),
    tool(OP_DET, "DET", 1, KIND_MAT, ARG_NONE, KIND_RAT),
    tool(OP_INV, "INV", 1, KIND_MAT, ARG_NONE, KIND_MAT),
    tool(OP_MAT_SOLVE, "MAT_SOLVE", 2, KIND_MAT, KIND_MAT, KIND_MAT),
    tool(OP_RAT_CMP, "RAT_CMP", 2, KIND_RAT, KIND_RAT, KIND_INT),
    tool(OP_POLY_ADD, "POLY_ADD", 2, KIND_POLY, KIND_POLY, KIND_POLY),
    tool(OP_POLY_SUB, "POLY_SUB", 2, KIND_POLY, KIND_POLY, KIND_POLY),
    tool(OP_POLY_MUL, "POLY_MUL", 2, KIND_POLY, KIND_POLY, KIND_POLY),
    tool(OP_POLY_DIVMOD, "POLY_DIVMOD", 2, KIND_POLY, KIND_POLY, KIND_POLY),
    tool(OP_POLY_PREM, "POLY_PREM", 2, KIND_POLY, KIND_POLY, KIND_POLY),
    tool(OP_POLY_CONTENT, "POLY_CONTENT", 1, KIND_POLY, ARG_NONE, KIND_POLY),
    tool(OP_POLY_EXQUO, "POLY_EXQUO", 2, KIND_POLY, KIND_POLY, KIND_POLY),
    tool(OP_POLY_DERIV, "POLY_DERIV", 1, KIND_POLY, ARG_NONE, KIND_POLY),
    tool(OP_POLY_GCD, "POLY_GCD", 2, KIND_POLY, KIND_POLY, KIND_POLY),
    tool(OP_POLY_SQFREE, "POLY_SQFREE", 1, KIND_POLY, ARG_NONE, KIND_LIST),
    tool(OP_POLY_RATROOTS, "POLY_RATROOTS", 1, KIND_POLY, ARG_NONE, KIND_LIST),
    tool(OP_POLY_FACTOR, "POLY_FACTOR", 1, KIND_POLY, ARG_NONE, KIND_LIST),
    tool(OP_POLY_REALROOTS, "POLY_REALROOTS", 1, KIND_POLY, ARG_NONE, KIND_LIST),
    tool(OP_MAT_CHARPOLY, "MAT_CHARPOLY", 1, KIND_MAT, ARG_NONE, KIND_POLY),
    tool(OP_MAT_EIGVALS, "MAT_EIGVALS", 1, KIND_MAT, ARG_NONE, KIND_LIST),
    tool(OP_MAT_EIGVECS, "MAT_EIGVECS", 2, KIND_MAT, KIND_RAT, KIND_MAT),
    tool(OP_EXPR_FORM, "EXPR_FORM", 1, KIND_EXPR, ARG_NONE, KIND_EXPR),
    tool(OP_DERIV, "DERIV", 2, KIND_EXPR, KIND_EXPR, KIND_EXPR),
];

/// True for the matrix operations (`MAT_ADD` to `MAT_SOLVE`, `MAT_CHARPOLY` to `MAT_EIGVECS`): one place for the engine, the checker
/// and the renderer.
pub fn is_matrix_op(op: u16) -> bool {
    (OP_MAT_ADD..=OP_MAT_SOLVE).contains(&op) || (OP_MAT_CHARPOLY..=OP_MAT_EIGVECS).contains(&op)
}

/// True for the polynomial operations: one place for the engine, the checker and
/// the renderer.
pub fn is_poly_op(op: u16) -> bool {
    (OP_POLY_ADD..=OP_POLY_REALROOTS).contains(&op)
}

/// True for the operations on expressions with letters.
pub fn is_calc_op(op: u16) -> bool {
    op == OP_EXPR_FORM || op == OP_DERIV
}

/// The polynomial operations with one argument (`POLY_CONTENT`, `POLY_DERIV`, and `POLY_SQFREE` to `POLY_REALROOTS`); their `args[1]`
/// is not read.
pub fn is_unary_poly_op(op: u16) -> bool {
    op == OP_POLY_CONTENT || op == OP_POLY_DERIV || (OP_POLY_SQFREE..=OP_POLY_REALROOTS).contains(&op)
}

pub fn tool_name(op: u16) -> &'static str {
    match TOOLS.get(op as usize) {
        Some(t) => t.name,
        None => "UNKNOWN",
    }
}
