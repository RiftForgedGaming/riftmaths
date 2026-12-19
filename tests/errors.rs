//! Errors are values, never panics: DivByZero, TooLarge (digit cap and step cap),
//! BadArg; each recorded in the calls table and as an ERROR step in the trace.

use riftmaths::engine::{call, Limits, DEFAULT_LIMITS};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_new, Trace, K_ERROR, NO_VALUE};
use riftmaths::value::*;

fn run_with(op: u16, a: &str, b: &str, limits: &Limits) -> (u8, u32, Trace) {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_text(&mut ar, a).unwrap();
    let y = push_text(&mut ar, b).unwrap();
    let c = call(op, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, limits) as usize;
    (cl.status[c], cl.result[c], tr)
}

fn assert_error(op: u16, a: &str, b: &str, limits: &Limits, code: u8) {
    let (st, res, tr) = run_with(op, a, b, limits);
    assert_eq!(st, code, "{} {a} {b}", tool_name(op));
    assert_eq!(res, NO_VALUE);
    assert!(tr.kind.iter().any(|&k| k == K_ERROR), "error step recorded");
}

#[test]
fn division_by_zero() {
    assert_error(OP_DIVMOD, "5", "0", &DEFAULT_LIMITS, ERR_DIV_BY_ZERO);
    assert_error(OP_DIVMOD, "0", "0", &DEFAULT_LIMITS, ERR_DIV_BY_ZERO);
    assert_error(OP_RAT_DIV, "1/2", "0/3", &DEFAULT_LIMITS, ERR_DIV_BY_ZERO);
    assert_error(OP_RAT_DIV, "1/2", "0", &DEFAULT_LIMITS, ERR_DIV_BY_ZERO);
    assert_error(OP_RAT_REDUCE, "3", "0", &DEFAULT_LIMITS, ERR_DIV_BY_ZERO);
}

#[test]
fn too_large_operand_over_the_digit_cap() {
    let big = "9".repeat(10_001);
    assert_error(OP_ADD, &big, "1", &DEFAULT_LIMITS, ERR_TOO_LARGE);
    let ok = "9".repeat(10_000);
    let (st, _, _) = run_with(OP_ADD, &ok, "0", &DEFAULT_LIMITS);
    assert_eq!(st, ERR_NONE, "10,000 digits is allowed");
}

#[test]
fn too_large_result_over_the_digit_cap() {
    let small = Limits { max_digits: 30, max_steps: 4_000_000 };
    assert_error(OP_MUL, &"9".repeat(20), &"9".repeat(20), &small, ERR_TOO_LARGE);
    assert_error(OP_POW, "2", "100000", &DEFAULT_LIMITS, ERR_TOO_LARGE);
    assert_error(OP_POW, "2", "99999999999999999999", &DEFAULT_LIMITS, ERR_TOO_LARGE);
}

#[test]
fn the_step_cap_has_its_own_status() {
    // Regression: a step-cap stop was once reported as ERR_TOO_LARGE
    let tight = Limits { max_digits: 10_000, max_steps: 100 };
    assert_error(OP_MUL, &"7".repeat(20), &"3".repeat(20), &tight, ERR_STEP_CAP);
}

#[test]
fn bad_arguments() {
    assert_error(OP_POW, "2", "-1", &DEFAULT_LIMITS, ERR_BAD_ARG);
    assert_error(OP_ADD, "1/2", "1", &DEFAULT_LIMITS, ERR_BAD_ARG);
    assert_error(OP_DIVMOD, "7", "1/2", &DEFAULT_LIMITS, ERR_BAD_ARG);
    assert_error(OP_POW, "1/2", "2", &DEFAULT_LIMITS, ERR_BAD_ARG);
    assert_error(OP_RAT_REDUCE, "1/2", "3", &DEFAULT_LIMITS, ERR_BAD_ARG);
    assert_error(OP_NONE, "1", "2", &DEFAULT_LIMITS, ERR_BAD_ARG);
    assert_error(999, "1", "2", &DEFAULT_LIMITS, ERR_BAD_ARG);
}

#[test]
fn argument_index_out_of_range_is_bad_arg() {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_i128(&mut ar, 3);
    let c = call(OP_ADD, [x, 77, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    assert_eq!(cl.status[c], ERR_BAD_ARG);
}

#[test]
fn rational_with_non_positive_denominator_is_bad_arg() {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let n = push_i128(&mut ar, 1);
    let d = push_i128(&mut ar, -2);
    let r = push_rat(&mut ar, n, d);
    let c = call(OP_RAT_ADD, [r, r, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    assert_eq!(cl.status[c], ERR_BAD_ARG);
}
