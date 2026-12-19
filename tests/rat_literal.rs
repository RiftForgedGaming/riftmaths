//! Regression pin for negative rational literals (a caller's request, reduced by the caller's
//! own finding: `push_text` already reads `-3/7`). It uses only the existing API and is expected to
//! pass today; it exists so that the change cannot break the literal path the matrix tests use.

use riftmaths::check::*;
use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_new, NO_VALUE};
use riftmaths::value::*;

#[test]
fn negative_numerator_rational_literal_round_trips_and_subtracts() {
    let mut ar = arena_new();
    let v = push_text(&mut ar, "-3/7").expect("-3/7 parses");
    assert_eq!(ar.kind[v as usize], KIND_RAT);
    assert_eq!(value_text(&ar, v), "-3/7");
    let (n, d) = rat_parts(&ar, v);
    assert_eq!(sign_of(&ar, n), -1);
    assert_eq!(value_text(&ar, d), "7");

    let x = push_text(&mut ar, "-3/7").expect("a");
    let y = push_text(&mut ar, "-1/7").expect("b");
    let mut tr = trace_new();
    let mut cl = calls_new();
    let c = call(OP_RAT_SUB, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    assert_eq!(cl.status[c], 0);
    assert_eq!(value_text(&ar, cl.result[c]), "-2/7");
    assert_eq!(check_call(OP_RAT_SUB, [x, y, NO_VALUE], cl.result[c], cl.aux[c], cl.status[c], &ar), V_PASS);
}
