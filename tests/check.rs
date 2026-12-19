//! The independent checker passes correct results, catches a planted wrong result for
//! every opcode, and confirms or rejects error outcomes.

use riftmaths::check::*;
use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_new, NO_VALUE};
use riftmaths::value::*;

/// Runs `op` on two texts, then checks the engine's own outcome.
fn engine_verdict(op: u16, a: &str, b: &str) -> u8 {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_text(&mut ar, a).unwrap();
    let y = push_text(&mut ar, b).unwrap();
    let c = call(op, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    check_call(op, [x, y, NO_VALUE], cl.result[c], cl.aux[c], cl.status[c], &ar)
}

/// Runs `op`, then replaces aux slot `slot` (or the result when `slot` is None) by `planted`.
fn planted_verdict(op: u16, a: &str, b: &str, slot: Option<usize>, planted: &str) -> u8 {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_text(&mut ar, a).unwrap();
    let y = push_text(&mut ar, b).unwrap();
    let c = call(op, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    assert_eq!(cl.status[c], ERR_NONE);
    let p = push_text(&mut ar, planted).unwrap();
    let (mut result, mut aux) = (cl.result[c], cl.aux[c]);
    match slot {
        None => result = p,
        Some(i) => aux[i] = p,
    }
    check_call(op, [x, y, NO_VALUE], result, aux, ERR_NONE, &ar)
}

#[test]
fn correct_results_pass() {
    let big = "123456789012345678901234567890123456789";
    for (op, a, b) in [
        (OP_ADD, "457", "68"),
        (OP_SUB, "12", "45"),
        (OP_MUL, "-12", "45"),
        (OP_MUL, big, big),
        (OP_DIVMOD, "-7", "2"),
        (OP_DIVMOD, big, "-97"),
        (OP_GCD, "1071", "-462"),
        (OP_GCD, "0", "0"),
        (OP_GCD, big, "3"),
        (OP_POW, "-7", "33"),
        (OP_RAT_ADD, "1/2", "1/3"),
        (OP_RAT_SUB, "-5/6", "7"),
        (OP_RAT_MUL, "-2/3", "3/4"),
        (OP_RAT_DIV, "1/2", "-1/4"),
        (OP_RAT_REDUCE, "6", "-8"),
        (OP_RAT_REDUCE, big, "9"),
    ] {
        assert_eq!(engine_verdict(op, a, b), V_PASS, "{} {a} {b}", tool_name(op));
    }
}

#[test]
fn planted_wrong_results_are_caught() {
    let big = "123456789012345678901234567890123456789";
    let cases: [(u16, &str, &str, Option<usize>, &str); 18] = [
        (OP_ADD, "457", "68", None, "524"),
        (OP_ADD, big, big, None, "246913578024691357802469135780246913579"),
        (OP_SUB, "12", "45", None, "33"),
        (OP_MUL, "-12", "45", None, "-541"),
        (OP_MUL, big, "10", None, "1234567890123456789012345678901234567891"),
        (OP_DIVMOD, "-7", "2", None, "-3"),
        (OP_DIVMOD, "-7", "2", Some(0), "-1"),
        (OP_DIVMOD, "7", "2", Some(0), "3"),
        (OP_GCD, "12", "18", None, "3"),
        (OP_GCD, "12", "18", None, "-6"),
        (OP_GCD, "12", "18", Some(2), "5"),
        (OP_POW, "3", "40", None, "12157665459056928802"),
        (OP_RAT_ADD, "1/2", "1/3", None, "5/7"),
        (OP_RAT_SUB, "1/2", "1/3", None, "-1/6"),
        (OP_RAT_MUL, "-2/3", "3/4", None, "-2/4"),
        (OP_RAT_DIV, "1/2", "-1/4", None, "2/1"),
        (OP_RAT_REDUCE, "6", "-8", None, "3/4"),
        (OP_RAT_REDUCE, "6", "8", None, "6/8"),
    ];
    for (op, a, b, slot, planted) in cases {
        assert_eq!(planted_verdict(op, a, b, slot, planted), V_WRONG, "{} {a} {b} planted {planted}", tool_name(op));
    }
}

#[test]
fn wrong_kind_of_result_is_caught() {
    assert_eq!(planted_verdict(OP_ADD, "1", "2", None, "3/1"), V_WRONG);
    assert_eq!(planted_verdict(OP_RAT_ADD, "1/2", "1/2", None, "1"), V_WRONG);
}

#[test]
fn error_outcomes() {
    assert_eq!(engine_verdict(OP_DIVMOD, "5", "0"), V_ERROR_CONFIRMED);
    assert_eq!(engine_verdict(OP_RAT_DIV, "1/2", "0"), V_ERROR_CONFIRMED);
    assert_eq!(engine_verdict(OP_POW, "2", "-1"), V_ERROR_CONFIRMED);
    assert_eq!(engine_verdict(OP_ADD, "1/2", "1"), V_ERROR_CONFIRMED);
    assert_eq!(engine_verdict(OP_POW, "2", "100000"), V_ERROR_UNCHECKED);
    // an error claimed where none applies is wrong
    let mut ar = arena_new();
    let x = push_i128(&mut ar, 5);
    let y = push_i128(&mut ar, 2);
    assert_eq!(check_call(OP_DIVMOD, [x, y, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_DIV_BY_ZERO, &ar), V_WRONG);
    assert_eq!(check_call(OP_ADD, [x, y, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &ar), V_WRONG);
    // and success claimed on a zero divisor is wrong
    let z = push_i128(&mut ar, 0);
    assert_eq!(check_call(OP_DIVMOD, [x, z, NO_VALUE], x, [x, NO_VALUE, NO_VALUE, NO_VALUE], ERR_NONE, &ar), V_WRONG);
}

#[test]
fn residues_of_an_int_are_horner_over_decimal_digits() {
    let mut ar = arena_new();
    let v = push_i128(&mut ar, -1_000_000_008);
    assert_eq!(residue(&ar, v, 1_000_000_007), 1_000_000_006);
    let w = push_text(&mut ar, "2305843009213693951").unwrap(); // 2^61 - 1
    assert_eq!(residue(&ar, w, PRIMES[0]), 0);
}
