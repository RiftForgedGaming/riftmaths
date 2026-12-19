//! The engine: one function per opcode, one `match` in `exec`, every micro-op a
//! trace row. Nested calls (MUL's partial-row sums, DIVMOD's trial products, GCD's Euclid steps)
//! go through `exec` again, so they appear as CALL steps with their own children. Errors are
//! values: they end the call, are recorded as an ERROR step and in the calls table, never panic.

use std::cmp::Ordering;

use crate::tools::*;
use crate::trace::*;
use crate::value::*;

/// Size caps. `max_digits` bounds every operand and every value made;
/// `max_steps` bounds the trace (a 10,000 x 10,000 digit MUL would be 10^8 rows).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub max_digits: u32,
    pub max_steps: u32,
}

pub const DEFAULT_LIMITS: Limits = Limits { max_digits: 10_000, max_steps: 4_000_000 };

pub(crate) type R<T> = Result<T, ToolError>;
/// (result, aux) as arena indices.
pub(crate) type Out = (u32, [u32; 4]);

pub(crate) const NA: u32 = NO_VALUE;
pub(crate) const NA4: [u32; 4] = [NO_VALUE; 4];

/// The tables one call writes into.
pub(crate) struct Cx<'a> {
    pub(crate) a: &'a mut Arena,
    pub(crate) t: &'a mut Trace,
    pub(crate) lim: Limits,
}

/// Runs one top-level call and appends a row to the calls table; returns the call ID.
pub fn call(op: u16, args: [u32; 3], arena: &mut Arena, trace: &mut Trace, calls: &mut Calls, limits: &Limits) -> u32 {
    let first = trace.kind.len() as u32;
    let r = execute(op, args, arena, trace, limits);
    let (result, aux, status) = match r {
        Ok((res, aux)) => (res, aux, ERR_NONE),
        Err(e) => (NO_VALUE, NA4, error_code(e)),
    };
    let id = calls.opcode.len() as u32;
    calls.opcode.push(op);
    calls.args.push(args);
    calls.result.push(result);
    calls.aux.push(aux);
    calls.status.push(status);
    calls.first_step.push(first);
    calls.step_count.push(trace.kind.len() as u32 - first);
    id
}

/// `execute(opcode, args, &mut Arena, &mut Trace)`: the pure tool function.
pub fn execute(op: u16, args: [u32; 3], arena: &mut Arena, trace: &mut Trace, limits: &Limits) -> R<Out> {
    let mut cx = Cx { a: arena, t: trace, lim: *limits };
    exec(&mut cx, op, args, NO_PARENT)
}

// ------------------------------------------------------------------ table helpers

/// Appends a step without the step cap (CALL and ERROR rows, so a refused call is still recorded).
fn push_step(t: &mut Trace, parent: u32, kind: u16, ins: [u32; 3], outs: [u32; 2], pos: u32) -> u32 {
    let id = t.kind.len() as u32;
    t.parent.push(parent);
    t.kind.push(kind);
    t.ins.push(ins);
    t.outs.push(outs);
    t.pos.push(pos);
    id
}

/// Appends a micro-op step; `StepCap` once the trace holds `max_steps` rows (a status of its own, passed
/// unchanged through every nested call).
pub(crate) fn step(cx: &mut Cx, parent: u32, kind: u16, ins: [u32; 3], outs: [u32; 2], pos: u32) -> R<u32> {
    if cx.t.kind.len() as u32 >= cx.lim.max_steps {
        return Err(ToolError::StepCap);
    }
    Ok(push_step(cx.t, parent, kind, ins, outs, pos))
}

/// The most digits one run's values may take up: 256 MB. A division keeps every partial remainder, so the step cap alone would let
/// 10,000-digit numbers fill the memory.
const MAX_ARENA_DIGITS: usize = 1 << 28;

/// Pushes an integer value; `TooLarge` over the digit cap, `StepCap` once the run's values fill their space.
fn new_int(cx: &mut Cx, sign: i8, mag: &[u8]) -> R<u32> {
    let mut n = mag.len();
    while n > 0 && mag[n - 1] == 0 {
        n -= 1;
    }
    if n as u32 > cx.lim.max_digits {
        return Err(ToolError::TooLarge);
    }
    if cx.a.digits.len() + n > MAX_ARENA_DIGITS {
        return Err(ToolError::StepCap);
    }
    Ok(push_int(cx.a, sign, &mag[..n]))
}

fn mag(cx: &Cx, v: u32) -> Vec<u8> {
    digits_of(cx.a, v).to_vec()
}

fn sgn(cx: &Cx, v: u32) -> i8 {
    sign_of(cx.a, v)
}

/// Sign code used in step rows: 0 zero, 1 positive, 2 negative.
pub(crate) fn sc(s: i8) -> u32 {
    match s {
        0 => 0,
        1 => 1,
        _ => 2,
    }
}

fn ord_code(o: Ordering) -> u32 {
    match o {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// Compares two normalised digit strings (least significant first) by size.
fn cmp_mag(x: &[u8], y: &[u8]) -> Ordering {
    if x.len() != y.len() {
        return x.len().cmp(&y.len());
    }
    for i in (0..x.len()).rev() {
        if x[i] != y[i] {
            return x[i].cmp(&y[i]);
        }
    }
    Ordering::Equal
}

/// x times one digit, untraced: used only to pick DIVMOD's trial quotient, which the trace then
/// proves with a traced MUL, SUB and COMPARE.
fn mul_digit(x: &[u8], q: u8) -> Vec<u8> {
    let mut out = Vec::with_capacity(x.len() + 1);
    let mut c = 0u8;
    for &d in x {
        let p = d * q + c;
        out.push(p % 10);
        c = p / 10;
    }
    if c > 0 {
        out.push(c);
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    out
}

fn small_digits(mut x: u32) -> Vec<u8> {
    let mut d = Vec::new();
    while x > 0 {
        d.push((x % 10) as u8);
        x /= 10;
    }
    d
}

/// A small non-negative constant as a value, with its CONST step.
pub(crate) fn constant(cx: &mut Cx, parent: u32, x: u32) -> R<u32> {
    let v = new_int(cx, 1, &small_digits(x))?;
    step(cx, parent, K_CONST, [x, NA, NA], [v, NA], 0)?;
    Ok(v)
}

pub(crate) fn negate(cx: &mut Cx, parent: u32, v: u32) -> R<u32> {
    let m = mag(cx, v);
    let w = new_int(cx, -sgn(cx, v), &m)?;
    step(cx, parent, K_NEGATE, [v, NA, NA], [w, NA], 0)?;
    Ok(w)
}

fn abs_value(cx: &mut Cx, parent: u32, v: u32) -> R<u32> {
    let m = mag(cx, v);
    let w = new_int(cx, 1, &m)?;
    step(cx, parent, K_ABS, [v, NA, NA], [w, NA], 0)?;
    Ok(w)
}

// ------------------------------------------------------------------ dispatch

/// One call: a CALL step, the opcode's micro-ops under it, then its result or an ERROR step.
pub(crate) fn exec(cx: &mut Cx, op: u16, args: [u32; 3], parent: u32) -> R<Out> {
    record(cx, op, args, parent, |cx, id| validate(cx, op, args).and_then(|_| run_op(cx, op, args, id)))
}

fn record(cx: &mut Cx, op: u16, args: [u32; 3], parent: u32, run: impl FnOnce(&mut Cx, u32) -> R<Out>) -> R<Out> {
    let id = push_step(cx.t, parent, K_CALL, [op as u32, args[0], args[1]], [NA, NA], 0);
    let r = run(cx, id);
    match r {
        Ok((res, aux)) => cx.t.outs[id as usize] = [res, aux[0]],
        Err(e) => {
            push_step(cx.t, id, K_ERROR, [error_code(e) as u32, NA, NA], [NA, NA], 0);
        }
    }
    r
}

/// `POLY_FACTOR` inside `MAT_EIGVALS`, without its degree caps, the one for repeated factors included.
pub(crate) fn exec_factor(cx: &mut Cx, x: u32, parent: u32) -> R<Out> {
    let args = [x, NA, NA];
    record(cx, OP_POLY_FACTOR, args, parent, |cx, id| {
        crate::poly::validate_shape(cx.a, &cx.lim, OP_POLY_FACTOR, args)?;
        crate::poly::poly_factor_with(cx, x, id, Some(crate::poly::POLY_MAX_DEGREE), crate::poly::FACTOR_MAX_R)
    })
}

/// A nested polynomial call inside another polynomial operation: its arguments are checked for shape
/// (`BadArg`, `DivByZero`, `max_digits`) but not against the per-opcode degree caps, which bound only the outer call. The
/// outer cap and the step cap bound the work.
///
/// Guard: only `POLY_*` opcodes skip the caps. Any other opcode is sent to `exec`, so it is
/// validated in full; scalar nested calls (`POW`, `DIVMOD`, `RAT_*`) keep their own checks.
///
/// The promise behind skipping the caps: inside an outer call that is within its cap, no nested intermediate
/// reaches `max_digits` (10,000 digits). The in-cap maximum is recorded per cell: `POLY_GCD` at most 452 digits at its caps,
/// `POLY_SQFREE` at most 386, both far below 10,000. If one ever did overflow, the outer call would end `TooLarge`, which the rule
/// judges `V_WRONG` for an in-cap call. Any cap increase re-checks this promise; the route to larger caps is a coarser
/// trace for nested calls, not a looser cap.
pub(crate) fn exec_nested(cx: &mut Cx, op: u16, args: [u32; 3], parent: u32) -> R<Out> {
    if !(OP_POLY_ADD..=OP_POLY_REALROOTS).contains(&op) {
        return exec(cx, op, args, parent);
    }
    record(cx, op, args, parent, |cx, id| crate::poly::validate_shape(cx.a, &cx.lim, op, args).and_then(|_| run_op(cx, op, args, id)))
}

fn run_op(cx: &mut Cx, op: u16, args: [u32; 3], id: u32) -> R<Out> {
    let (x, y) = (args[0], args[1]);
    match op {
        OP_ADD => Ok((add_signed(cx, x, y, false, id)?, NA4)),
        OP_SUB => Ok((add_signed(cx, x, y, true, id)?, NA4)),
        OP_MUL => Ok((mul(cx, x, y, id)?, NA4)),
        OP_DIVMOD => divmod(cx, x, y, id),
        OP_EVAL_EXPR => eval_expr(cx, x, id),
        OP_GCD => gcd(cx, x, y, id),
        OP_RAT_ADD | OP_RAT_SUB | OP_RAT_MUL | OP_RAT_DIV => Ok((rat_arith(cx, op, x, y, id)?, NA4)),
        OP_RAT_REDUCE => Ok((rat_reduce(cx, x, y, id)?, NA4)),
        OP_POW => Ok((pow(cx, x, y, id)?, NA4)),
        OP_RAT_CMP => Ok((rat_cmp(cx, x, y, id)?, NA4)),
        OP_MAT_ADD..=OP_MAT_SOLVE | OP_MAT_CHARPOLY..=OP_MAT_EIGVECS => crate::matrix::run(cx, op, args, id),
        OP_POLY_ADD..=OP_POLY_REALROOTS => crate::poly::run(cx, op, args, id),
        OP_EXPR_FORM | OP_DERIV => crate::calc::run(cx, op, args, id),
        _ => Err(ToolError::BadArg),
    }
}

/// Argument checks in a fixed order: BadArg (unknown opcode, index, kind, denominator <= 0,
/// negative exponent), then DivByZero, then TooLarge (operand over the digit cap).
/// `EVAL_EXPR`: record the expression in postfix order, then apply one operator at a time,
/// each `APPLY` row **parenting its own traced call** so the sub-calls nest under the operator that
/// asked for them.
///
/// **Division is exact.** `/` parses to `OP_DIVMOD`, which on `7 / 2` gives quotient 3 and remainder
/// 1, and returning 3 for `7 / 2` inside an expression would be a wrong answer. So an inexact
/// integer division promotes: the DIVMOD call runs as before, then a traced RAT_DIV on the same
/// operands, both children of the APPLY.
/// A rational whose denominator is 1 is demoted to its integer at the APPLY, so
/// the answer is an integer whenever the value is one; the sub-call keeps its own rational result.
fn eval_expr(cx: &mut Cx, ei: u32, id: u32) -> R<Out> {
    let e = cx.a.exprs[ei as usize].clone();
    let order = e.postfix();
    // the order is recoverable from the table, so the row stays fixed-width: index and node count
    step(cx, id, K_PARSE, [ei, order.len() as u32, NA], [NA, NA], 0)?;
    let mut val: Vec<u32> = vec![NA; e.len()];
    for &node in &order {
        let i = node as usize;
        if e.kind[i] == crate::expr::N_LIT {
            let lit = &e.lits[e.a[i] as usize];
            // `MAX_LITERAL_DIGITS` is the parser's cap; the engine's own cap is `max_digits`, and a
            // literal entering the arena has to pass it like any other operand
            if lit.trim_start_matches('-').len() as u32 > cx.lim.max_digits {
                return Err(ToolError::TooLarge);
            }
            val[i] = push_text(cx.a, lit).ok_or(ToolError::BadArg)?;
            continue;
        }
        let (lhs, rhs, op) = (val[e.a[i] as usize], val[e.b[i] as usize], e.op[i]);
        let ap = step(cx, id, K_APPLY, [op as u32, lhs, rhs], [NA, NA], 0)?;
        let r = apply_op(cx, op, lhs, rhs, ap)?;
        cx.t.outs[ap as usize] = [r, NA];
        val[i] = r;
    }
    Ok((val[e.root as usize], NA4))
}

/// One operator of an expression, under its APPLY row `ap`. Integer operands take the integer
/// opcode, except an inexact `/` (see `eval_expr`). A rational operand sends `+ - * /` to the rational
/// opcodes, which promote the integer side themselves. `^` goes to POW unchanged: its argument check
/// refuses a rational base or exponent with `BadArg`.
pub(crate) fn apply_op(cx: &mut Cx, op: u16, lhs: u32, rhs: u32, ap: u32) -> R<u32> {
    let rat = cx.a.kind[lhs as usize] == KIND_RAT || cx.a.kind[rhs as usize] == KIND_RAT;
    let args = [lhs, rhs, NA];
    let r = match op {
        OP_DIVMOD if rat => exec(cx, OP_RAT_DIV, args, ap)?.0,
        OP_DIVMOD => {
            let (q, aux) = exec(cx, OP_DIVMOD, args, ap)?;
            if sign_of(cx.a, aux[0]) == 0 {
                q
            } else {
                exec(cx, OP_RAT_DIV, args, ap)?.0
            }
        }
        OP_ADD if rat => exec(cx, OP_RAT_ADD, args, ap)?.0,
        OP_SUB if rat => exec(cx, OP_RAT_SUB, args, ap)?.0,
        OP_MUL if rat => exec(cx, OP_RAT_MUL, args, ap)?.0,
        _ => exec(cx, op, args, ap)?.0,
    };
    Ok(demote(cx.a, r))
}

/// A rational whose denominator is 1 becomes its integer numerator; any other value is returned as is.
pub(crate) fn demote(a: &Arena, v: u32) -> u32 {
    if a.kind[v as usize] == KIND_RAT && to_i128(a, a.den[v as usize]) == Some(1) {
        a.num[v as usize]
    } else {
        v
    }
}

fn validate(cx: &Cx, op: u16, args: [u32; 3]) -> R<()> {
    if op == OP_NONE || op as usize >= TOOLS.len() {
        return Err(ToolError::BadArg);
    }
    let tool = &TOOLS[op as usize];
    // a matrix operation checks its own arguments (shapes, cells, caps) in the same order: BadArg, then TooLarge
    if is_matrix_op(op) {
        return crate::matrix::validate(cx.a, &cx.lim, op, args);
    }
    // a polynomial operation checks its own arguments (kind, canonical form, divisor, caps): BadArg, DivByZero, TooLarge
    if is_poly_op(op) {
        return crate::poly::validate(cx.a, &cx.lim, op, args);
    }
    if is_calc_op(op) {
        return crate::calc::validate(cx.a, &cx.lim, op, args);
    }
    let n = cx.a.kind.len() as u32;
    let int_rows = |v: u32| -> Vec<u32> {
        if cx.a.kind[v as usize] == KIND_RAT {
            vec![cx.a.num[v as usize], cx.a.den[v as usize]]
        } else {
            vec![v]
        }
    };
    for i in 0..tool.arity as usize {
        let v = args[i];
        // an ARG_EXPR argument indexes `arena.exprs`, not the value table; check it there and skip
        // the value-kind rules below, which do not apply to a tree
        if tool.arg_kinds[i] == ARG_EXPR {
            if v as usize >= cx.a.exprs.len() || cx.a.exprs[v as usize].is_empty() {
                return Err(ToolError::BadArg);
            }
            continue;
        }
        if v >= n {
            return Err(ToolError::BadArg);
        }
        let kind = cx.a.kind[v as usize];
        match tool.arg_kinds[i] {
            KIND_INT if kind != KIND_INT => return Err(ToolError::BadArg),
            // a rational slot takes an integer (promoted) or a rational, never a matrix or a polynomial
            KIND_RAT if kind != KIND_INT && kind != KIND_RAT => return Err(ToolError::BadArg),
            KIND_RAT if kind == KIND_RAT => {
                let (nu, de) = rat_parts(cx.a, v);
                if nu >= n || de >= n || cx.a.kind[nu as usize] != KIND_INT || cx.a.kind[de as usize] != KIND_INT {
                    return Err(ToolError::BadArg);
                }
                if sign_of(cx.a, de) <= 0 {
                    return Err(ToolError::BadArg);
                }
            }
            _ => {}
        }
    }
    if op == OP_POW && sign_of(cx.a, args[1]) < 0 {
        return Err(ToolError::BadArg);
    }
    let divisor_zero = match op {
        OP_DIVMOD | OP_RAT_REDUCE => sign_of(cx.a, args[1]) == 0,
        OP_RAT_DIV => sign_of(cx.a, int_rows(args[1])[0]) == 0,
        _ => false,
    };
    if divisor_zero {
        return Err(ToolError::DivByZero);
    }
    for i in 0..tool.arity as usize {
        // an expression index is not a value row, so it has no digit length to cap here; the cap is
        // applied to its literals in `eval_expr` as each one enters the arena
        if tool.arg_kinds[i] == ARG_EXPR {
            continue;
        }
        for r in int_rows(args[i]) {
            if cx.a.len[r as usize] > cx.lim.max_digits {
                return Err(ToolError::TooLarge);
            }
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ digit columns

/// Column addition of two sizes; COL_ADD per column, FINAL_CARRY if one is left.
fn mag_add(cx: &mut Cx, x: &[u8], y: &[u8], parent: u32) -> R<Vec<u8>> {
    let n = x.len().max(y.len());
    let mut out = Vec::with_capacity(n + 1);
    let mut c = 0u8;
    for i in 0..n {
        let (dx, dy) = (*x.get(i).unwrap_or(&0), *y.get(i).unwrap_or(&0));
        let s = dx + dy + c;
        step(cx, parent, K_COL_ADD, [dx as u32, dy as u32, c as u32], [(s % 10) as u32, (s / 10) as u32], i as u32)?;
        out.push(s % 10);
        c = s / 10;
    }
    if c > 0 {
        step(cx, parent, K_FINAL_CARRY, [c as u32, NA, NA], [c as u32, NA], n as u32)?;
        out.push(c);
    }
    Ok(out)
}

/// Column subtraction of sizes, x >= y; COL_SUB per column of x.
fn mag_sub(cx: &mut Cx, x: &[u8], y: &[u8], parent: u32) -> R<Vec<u8>> {
    let mut out = Vec::with_capacity(x.len());
    let mut b = 0i8;
    for i in 0..x.len() {
        let (dx, dy) = (x[i] as i8, *y.get(i).unwrap_or(&0) as i8);
        let mut v = dx - dy - b;
        let bo = if v < 0 {
            v += 10;
            1
        } else {
            0
        };
        step(cx, parent, K_COL_SUB, [dx as u32, dy as u32, b as u32], [v as u32, bo as u32], i as u32)?;
        out.push(v as u8);
        b = bo;
    }
    Ok(out)
}

// ------------------------------------------------------------------ integer opcodes

/// ADD, and SUB as adding the opposite: the sign rule, then a column add or a compare and a
/// column subtract of the larger size minus the smaller.
fn add_signed(cx: &mut Cx, x: u32, y: u32, negate_y: bool, parent: u32) -> R<u32> {
    let sa = sgn(cx, x);
    let sb = if negate_y { -sgn(cx, y) } else { sgn(cx, y) };
    let flag = if negate_y { RULE_NEGATED_B } else { 0 };
    let (ma, mb) = (mag(cx, x), mag(cx, y));
    let rule = |r: u32| [sc(sa), sc(sb), r | flag];
    if sb == 0 {
        step(cx, parent, K_SIGN_RULE, rule(RULE_B_ZERO), [NA, NA], 0)?;
        return new_int(cx, sa, &ma);
    }
    if sa == 0 {
        step(cx, parent, K_SIGN_RULE, rule(RULE_A_ZERO), [NA, NA], 0)?;
        return new_int(cx, sb, &mb);
    }
    if sa == sb {
        step(cx, parent, K_SIGN_RULE, rule(RULE_SAME_SIGN), [NA, NA], 0)?;
        let m = mag_add(cx, &ma, &mb, parent)?;
        return new_int(cx, sa, &m);
    }
    step(cx, parent, K_SIGN_RULE, rule(RULE_DIFFERENT_SIGN), [NA, NA], 0)?;
    let o = cmp_mag(&ma, &mb);
    step(cx, parent, K_COMPARE, [x, y, NA], [ord_code(o), NA], 0)?;
    match o {
        Ordering::Equal => new_int(cx, 0, &[]),
        Ordering::Greater => {
            let m = mag_sub(cx, &ma, &mb, parent)?;
            new_int(cx, sa, &m)
        }
        Ordering::Less => {
            let m = mag_sub(cx, &mb, &ma, parent)?;
            new_int(cx, sb, &m)
        }
    }
}

/// Long multiplication: one row per non-zero digit of y (DIGIT_MUL per digit pair), each row
/// shifted to its place, the rows summed by traced ADD calls, then the sign applied.
fn mul(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<u32> {
    let (sa, sb) = (sgn(cx, x), sgn(cx, y));
    let s = sa * sb;
    step(cx, parent, K_MUL_SIGN, [sc(sa), sc(sb), NA], [sc(s), NA], 0)?;
    if s == 0 {
        let z = new_int(cx, 0, &[])?;
        step(cx, parent, K_ZERO_FACTOR, [NA, NA, NA], [z, NA], 0)?;
        return Ok(z);
    }
    let (ma, mb) = (mag(cx, x), mag(cx, y));
    if (ma.len() + mb.len() - 1) as u64 > cx.lim.max_digits as u64 {
        return Err(ToolError::TooLarge);
    }
    let mut acc = NA;
    for j in 0..mb.len() {
        let bj = mb[j];
        if bj == 0 {
            step(cx, parent, K_SKIP_ROW, [j as u32, NA, NA], [NA, NA], 0)?;
            continue;
        }
        let mut row = vec![0u8; j];
        let mut c = 0u8;
        for i in 0..ma.len() {
            let p = ma[i] * bj + c;
            step(cx, parent, K_DIGIT_MUL, [ma[i] as u32, bj as u32, c as u32], [(p % 10) as u32, (p / 10) as u32], (i + j) as u32)?;
            row.push(p % 10);
            c = p / 10;
        }
        if c > 0 {
            step(cx, parent, K_FINAL_CARRY, [c as u32, NA, NA], [c as u32, NA], (ma.len() + j) as u32)?;
            row.push(c);
        }
        let rv = new_int(cx, 1, &row)?;
        step(cx, parent, K_SHIFT_ROW, [j as u32, bj as u32, NA], [rv, NA], 0)?;
        acc = if acc == NA { rv } else { exec(cx, OP_ADD, [acc, rv, NA], parent)?.0 };
    }
    let m = mag(cx, acc);
    let res = new_int(cx, s, &m)?;
    step(cx, parent, K_APPLY_SIGN, [acc, sc(s), NA], [res, NA], 0)?;
    Ok(res)
}

/// Euclidean division, a = q b + r with 0 <= r < |b|: long division of the sizes (BRING_DOWN,
/// TRIAL_QUOTIENT, traced MUL and SUB, COMPARE proving the remainder is below the divisor), then
/// EUCLID_FIX turns the sizes' quotient and remainder into the signed Euclidean pair.
fn divmod(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<Out> {
    let (sa, sb) = (sgn(cx, x), sgn(cx, y));
    let (ma, mb) = (mag(cx, x), mag(cx, y));
    let babs = abs_value(cx, parent, y)?;
    let o = cmp_mag(&ma, &mb);
    step(cx, parent, K_COMPARE, [x, babs, NA], [ord_code(o), NA], 0)?;
    let (q0, r0) = if o == Ordering::Less {
        (new_int(cx, 0, &[])?, new_int(cx, 1, &ma)?)
    } else {
        let mut cur = NA;
        let mut cur_m: Vec<u8> = Vec::new();
        let mut qd: Vec<u8> = Vec::with_capacity(ma.len());
        let times: Vec<Vec<u8>> = (0..10).map(|q| mul_digit(&mb, q)).collect();
        for i in (0..ma.len()).rev() {
            let mut m = Vec::with_capacity(cur_m.len() + 1);
            m.push(ma[i]);
            m.extend_from_slice(&cur_m);
            cur = new_int(cx, 1, &m)?;
            step(cx, parent, K_BRING_DOWN, [ma[i] as u32, NA, NA], [cur, NA], i as u32)?;
            cur_m = mag(cx, cur);
            let mut q = 9u8;
            while q > 0 && cmp_mag(&times[q as usize], &cur_m) == Ordering::Greater {
                q -= 1;
            }
            step(cx, parent, K_TRIAL_QUOTIENT, [cur, q as u32, babs], [NA, NA], i as u32)?;
            if q > 0 {
                let qv = constant(cx, parent, q as u32)?;
                let prod = exec(cx, OP_MUL, [babs, qv, NA], parent)?.0;
                cur = exec(cx, OP_SUB, [cur, prod, NA], parent)?.0;
                cur_m = mag(cx, cur);
            }
            step(cx, parent, K_COMPARE, [cur, babs, NA], [ord_code(cmp_mag(&cur_m, &mb)), NA], 0)?;
            qd.push(q);
        }
        qd.reverse();
        (new_int(cx, 1, &qd)?, cur)
    };
    step(cx, parent, K_QUOT_REM, [q0, r0, NA], [NA, NA], 0)?;
    let r0_zero = sgn(cx, r0) == 0;
    let rule = if sa >= 0 {
        if sb > 0 { FIX_KEEP } else { FIX_NEGATE_Q }
    } else if r0_zero {
        FIX_EXACT_NEGATIVE
    } else {
        FIX_STEP_UP
    };
    step(cx, parent, K_EUCLID_FIX, [sc(sa), sc(sb), rule], [NA, NA], 0)?;
    let (qm, r) = if rule == FIX_STEP_UP {
        let one = constant(cx, parent, 1)?;
        let qm = exec(cx, OP_ADD, [q0, one, NA], parent)?.0;
        let r = exec(cx, OP_SUB, [babs, r0, NA], parent)?.0;
        (qm, r)
    } else {
        (q0, r0)
    };
    let qs: i8 = match rule {
        FIX_KEEP => 1,
        FIX_NEGATE_Q => -1,
        _ => -sb,
    };
    let m = mag(cx, qm);
    let q = new_int(cx, qs, &m)?;
    step(cx, parent, K_APPLY_SIGN, [qm, sc(qs), NA], [q, NA], 0)?;
    step(cx, parent, K_DIVMOD_RESULT, [x, q, y], [r, NA], 0)?;
    Ok((q, [r, NA, NA, NA]))
}

/// Extended Euclid on the sizes: EUCLID_STEP per traced DIVMOD, Bezout coefficients updated by
/// traced MUL and SUB, signs fixed by NEGATE, cofactors a/g and b/g by two traced DIVMODs.
/// Returns g >= 0 and aux [a/g, b/g, s, t] with s a + t b = g. gcd(0, 0) = 0, aux all 0.
fn gcd(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<Out> {
    let (sa, sb) = (sgn(cx, x), sgn(cx, y));
    if sa == 0 && sb == 0 {
        let z = new_int(cx, 0, &[])?;
        step(cx, parent, K_GCD_ZERO, [NA, NA, NA], [z, NA], 0)?;
        return Ok((z, [z, z, z, z]));
    }
    let mut r0 = abs_value(cx, parent, x)?;
    let mut r1 = abs_value(cx, parent, y)?;
    let mut s0 = constant(cx, parent, 1)?;
    let mut s1 = constant(cx, parent, 0)?;
    let mut t0 = constant(cx, parent, 0)?;
    let mut t1 = constant(cx, parent, 1)?;
    while sgn(cx, r1) != 0 {
        let (q, aux) = exec(cx, OP_DIVMOD, [r0, r1, NA], parent)?;
        let r2 = aux[0];
        step(cx, parent, K_EUCLID_STEP, [r0, r1, NA], [q, r2], 0)?;
        let qs = exec(cx, OP_MUL, [q, s1, NA], parent)?.0;
        let s2 = exec(cx, OP_SUB, [s0, qs, NA], parent)?.0;
        let qt = exec(cx, OP_MUL, [q, t1, NA], parent)?.0;
        let t2 = exec(cx, OP_SUB, [t0, qt, NA], parent)?.0;
        (r0, r1, s0, s1, t0, t1) = (r1, r2, s1, s2, t1, t2);
    }
    let g = r0;
    let s = if sa < 0 { negate(cx, parent, s0)? } else { s0 };
    let t = if sb < 0 { negate(cx, parent, t0)? } else { t0 };
    let xg = exec(cx, OP_DIVMOD, [x, g, NA], parent)?.0;
    let yg = exec(cx, OP_DIVMOD, [y, g, NA], parent)?.0;
    step(cx, parent, K_BEZOUT, [s, t, g], [xg, yg], 0)?;
    Ok((g, [xg, yg, s, t]))
}

/// Non-negative integer power by square-and-multiply over the exponent's bits, high bit first;
/// trivial bases and exponents are named rules. Refuses early when even a lower bound on the
/// result's digit count is over the cap.
fn pow(cx: &mut Cx, x: u32, e: u32, parent: u32) -> R<u32> {
    let (sa, me, ma) = (sgn(cx, x), mag(cx, e), mag(cx, x));
    if me.is_empty() {
        let one = new_int(cx, 1, &[1])?;
        step(cx, parent, K_POW_TRIVIAL, [POW_EXP_ZERO, NA, NA], [one, NA], 0)?;
        return Ok(one);
    }
    if sa == 0 {
        let z = new_int(cx, 0, &[])?;
        step(cx, parent, K_POW_TRIVIAL, [POW_BASE_ZERO, NA, NA], [z, NA], 0)?;
        return Ok(z);
    }
    if ma == [1] {
        let s = if sa < 0 && me[0] % 2 == 1 { -1 } else { 1 };
        let v = new_int(cx, s, &[1])?;
        step(cx, parent, K_POW_TRIVIAL, [POW_BASE_ONE, NA, NA], [v, NA], 0)?;
        return Ok(v);
    }
    if me.len() > 19 {
        return Err(ToolError::TooLarge);
    }
    let ev = me.iter().rev().fold(0u64, |acc, &d| acc * 10 + d as u64);
    let la = ma.len() as u64;
    // |x| >= 10^(la-1), and |x| >= 2 > 10^(3/10), so the result has at least this many digits
    let lower = if la >= 2 { (la - 1).saturating_mul(ev).saturating_add(1) } else { ev.saturating_mul(3) / 10 + 1 };
    if lower > cx.lim.max_digits as u64 {
        return Err(ToolError::TooLarge);
    }
    let nbits = 64 - ev.leading_zeros();
    let mut acc = x;
    step(cx, parent, K_POW_BIT, [1, nbits - 1, NA], [acc, NA], 0)?;
    for k in (0..nbits - 1).rev() {
        acc = exec(cx, OP_MUL, [acc, acc, NA], parent)?.0;
        let bit = ((ev >> k) & 1) as u32;
        if bit == 1 {
            acc = exec(cx, OP_MUL, [acc, x, NA], parent)?.0;
        }
        step(cx, parent, K_POW_BIT, [bit, k, NA], [acc, NA], 0)?;
    }
    Ok(acc)
}

// ------------------------------------------------------------------ rational opcodes

/// (numerator, denominator) of a rational argument; an integer is promoted to n/1 (PROMOTE).
fn rat_operand(cx: &mut Cx, v: u32, parent: u32) -> R<(u32, u32)> {
    if cx.a.kind[v as usize] == KIND_RAT {
        return Ok(rat_parts(cx.a, v));
    }
    let one = constant(cx, parent, 1)?;
    let r = push_rat(cx.a, v, one);
    step(cx, parent, K_PROMOTE, [v, NA, NA], [r, NA], 0)?;
    Ok((v, one))
}

/// a/b op c/d by cross-multiplication with traced MULs and ADD/SUB, then a traced RAT_REDUCE.
fn rat_arith(cx: &mut Cx, op: u16, p: u32, q: u32, parent: u32) -> R<u32> {
    let (a, b) = rat_operand(cx, p, parent)?;
    let (c, d) = rat_operand(cx, q, parent)?;
    let (n, m) = match op {
        OP_RAT_ADD | OP_RAT_SUB => {
            let ad = exec(cx, OP_MUL, [a, d, NA], parent)?.0;
            let cb = exec(cx, OP_MUL, [c, b, NA], parent)?.0;
            let sum_op = if op == OP_RAT_ADD { OP_ADD } else { OP_SUB };
            let n = exec(cx, sum_op, [ad, cb, NA], parent)?.0;
            (n, exec(cx, OP_MUL, [b, d, NA], parent)?.0)
        }
        OP_RAT_MUL => {
            let n = exec(cx, OP_MUL, [a, c, NA], parent)?.0;
            (n, exec(cx, OP_MUL, [b, d, NA], parent)?.0)
        }
        _ => {
            let n = exec(cx, OP_MUL, [a, d, NA], parent)?.0;
            (n, exec(cx, OP_MUL, [b, c, NA], parent)?.0)
        }
    };
    Ok(exec(cx, OP_RAT_REDUCE, [n, m, NA], parent)?.0)
}

/// Compares a/b with c/d (both denominators positive): a d against c b, two traced MULs and a traced
/// SUB, and the sign of the difference is the answer, -1, 0 or 1, written as an integer (0 and 1 by CONST,
/// -1 by CONST and NEGATE). Exact, so no rounding can decide a close call.
fn rat_cmp(cx: &mut Cx, p: u32, q: u32, parent: u32) -> R<u32> {
    let (a, b) = rat_operand(cx, p, parent)?;
    let (c, d) = rat_operand(cx, q, parent)?;
    let ad = exec(cx, OP_MUL, [a, d, NA], parent)?.0;
    let cb = exec(cx, OP_MUL, [c, b, NA], parent)?.0;
    let diff = exec(cx, OP_SUB, [ad, cb, NA], parent)?.0;
    match sgn(cx, diff) {
        0 => constant(cx, parent, 0),
        1 => constant(cx, parent, 1),
        _ => {
            let one = constant(cx, parent, 1)?;
            negate(cx, parent, one)
        }
    }
}

/// n/m in lowest terms with a positive denominator: traced GCD (its cofactors are n/g and m/g),
/// then NEGATE both if m/g < 0, then MAKE_RAT.
fn rat_reduce(cx: &mut Cx, n: u32, m: u32, parent: u32) -> R<u32> {
    let (_, aux) = exec(cx, OP_GCD, [n, m, NA], parent)?;
    let (mut x, mut y) = (aux[0], aux[1]);
    if sgn(cx, y) < 0 {
        x = negate(cx, parent, x)?;
        y = negate(cx, parent, y)?;
    }
    let r = push_rat(cx.a, x, y);
    step(cx, parent, K_MAKE_RAT, [x, y, NA], [r, NA], 0)?;
    Ok(r)
}
