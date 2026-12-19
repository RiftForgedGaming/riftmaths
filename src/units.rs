//! Exact unit factors and the two traced conversions: LEN_TO_MM
//! (one RAT_MUL by the factor) and MM_TO_UNIT (one RAT_DIV, for display and QUERY answers). Each
//! conversion writes one K_UNIT row, so the explanation can say "5 ft x 1524/5 mm/ft = 1524 mm" and the
//! trace ID covers the factor used. The arithmetic is the engine's, never this module's.

use crate::engine::{call, Limits};
use crate::q128::{self, Q};
use crate::tools::{ToolError, ERR_DIV_BY_ZERO, ERR_NONE, ERR_STEP_CAP, ERR_TOO_LARGE, OP_RAT_DIV, OP_RAT_MUL};
use crate::trace::{Calls, Trace, K_UNIT, NO_PARENT, NO_VALUE};
use crate::value::{push_i128, push_rat, rat_parts, to_i128, Arena, KIND_RAT};

pub const U_MM: u8 = 0;
pub const U_CM: u8 = 1;
pub const U_M: u8 = 2;
pub const U_IN: u8 = 3;
pub const U_FT: u8 = 4;

pub const UNIT_NAMES: [&str; 5] = ["mm", "cm", "m", "in", "ft"];

/// Exact factor to millimetres, (num, den) in lowest terms: mm 1/1, cm 10/1, m 1000/1, in 127/5
/// (25.4 mm exactly), ft 1524/5 (304.8 mm exactly). None for an unknown unit code.
pub fn unit_factor(unit: u8) -> Option<(i128, i128)> {
    match unit {
        U_MM => Some((1, 1)),
        U_CM => Some((10, 1)),
        U_M => Some((1000, 1)),
        U_IN => Some((127, 5)),
        U_FT => Some((1524, 5)),
        _ => None,
    }
}

/// Pushes the factor for `unit` as a rational row. Refuses an unknown unit with BadArg, before any row is written.
fn factor_value(a: &mut Arena, unit: u8) -> Result<u32, ToolError> {
    let (n, d) = unit_factor(unit).ok_or(ToolError::BadArg)?;
    let nv = push_i128(a, n);
    let dv = push_i128(a, d);
    Ok(push_rat(a, nv, dv))
}

/// Appends one top-level row (parent NO_PARENT, as the engine's CALL rows are), capped like the engine's
/// own steps so a long plan cannot grow the trace past `max_steps`.
pub(crate) fn note(t: &mut Trace, lim: &Limits, kind: u16, ins: [u32; 3], outs: [u32; 2]) -> Result<u32, ToolError> {
    if t.kind.len() as u32 >= lim.max_steps {
        return Err(ToolError::StepCap);
    }
    let id = t.kind.len() as u32;
    t.parent.push(NO_PARENT);
    t.kind.push(kind);
    t.ins.push(ins);
    t.outs.push(outs);
    t.pos.push(0);
    Ok(id)
}

/// One traced engine call on two arguments. The call's status comes back as the ToolError it names.
pub(crate) fn call_tool(
    a: &mut Arena,
    t: &mut Trace,
    c: &mut Calls,
    op: u16,
    x: u32,
    y: u32,
    lim: &Limits,
) -> Result<u32, ToolError> {
    let id = call(op, [x, y, NO_VALUE], a, t, c, lim) as usize;
    match c.status[id] {
        ERR_NONE => Ok(c.result[id]),
        ERR_DIV_BY_ZERO => Err(ToolError::DivByZero),
        ERR_TOO_LARGE => Err(ToolError::TooLarge),
        ERR_STEP_CAP => Err(ToolError::StepCap),
        _ => Err(ToolError::BadArg),
    }
}

/// A typed length in `unit` as exact mm: `value x factor` through RAT_MUL. Returns the arena index of the mm value.
pub fn len_to_mm(a: &mut Arena, t: &mut Trace, c: &mut Calls, value: u32, unit: u8, lim: &Limits) -> Result<u32, ToolError> {
    let factor = factor_value(a, unit)?;
    let row = note(t, lim, K_UNIT, [value, factor, unit as u32], [NO_VALUE, NO_VALUE])?;
    let r = call_tool(a, t, c, OP_RAT_MUL, value, factor, lim)?;
    t.outs[row as usize] = [r, NO_VALUE];
    Ok(r)
}

/// `value_mm / factor` through RAT_DIV: an mm value read in `unit`. For display and QUERY conversions.
pub fn mm_to_unit(a: &mut Arena, t: &mut Trace, c: &mut Calls, value_mm: u32, unit: u8, lim: &Limits) -> Result<u32, ToolError> {
    let factor = factor_value(a, unit)?;
    let row = note(t, lim, K_UNIT, [value_mm, factor, unit as u32], [NO_VALUE, NO_VALUE])?;
    let r = call_tool(a, t, c, OP_RAT_DIV, value_mm, factor, lim)?;
    t.outs[row as usize] = [r, NO_VALUE];
    Ok(r)
}

/// An arena value (integer or rational) as a Q; None when a part does not fit i128.
pub fn to_q(a: &Arena, v: u32) -> Option<Q> {
    if a.kind[v as usize] == KIND_RAT {
        let (n, d) = rat_parts(a, v);
        let (n, d) = (to_i128(a, n)?, to_i128(a, d)?);
        if d <= 0 {
            return None;
        }
        Some(q128::q(n, d))
    } else {
        Some(q128::qi(to_i128(a, v)?))
    }
}

#[cfg(test)]
mod status_mapping {
    //! Each engine status comes back as the ToolError it names. A regression test covers an unimported
    //! `ERR_STEP_CAP`, which would make a match arm a catch-all binding, so a BadArg would come back as StepCap.
    use super::*;
    use crate::engine::DEFAULT_LIMITS;
    use crate::tools::OP_POW;
    use crate::trace::{calls_new, trace_new};
    use crate::value::{arena_new, push_text};

    #[test]
    fn a_bad_argument_comes_back_as_bad_arg() {
        let (mut a, mut t, mut c) = (arena_new(), trace_new(), calls_new());
        let (x, y) = (push_text(&mut a, "2").unwrap(), push_text(&mut a, "-1").unwrap());
        assert_eq!(call_tool(&mut a, &mut t, &mut c, OP_POW, x, y, &DEFAULT_LIMITS), Err(ToolError::BadArg));
    }

    #[test]
    fn a_step_stop_comes_back_as_step_cap() {
        let (mut a, mut t, mut c) = (arena_new(), trace_new(), calls_new());
        let (x, y) = (push_text(&mut a, &"7".repeat(20)).unwrap(), push_text(&mut a, &"3".repeat(20)).unwrap());
        let tight = Limits { max_digits: 10_000, max_steps: 50 };
        assert_eq!(call_tool(&mut a, &mut t, &mut c, crate::tools::OP_MUL, x, y, &tight), Err(ToolError::StepCap));
    }
}
