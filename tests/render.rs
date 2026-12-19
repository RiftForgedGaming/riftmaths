//! Renderer golden texts: the explanation is a pure function of the trace, one line per
//! micro-op at the `full` level, one line per top-level call at the `summary` level.

use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::render::{render_full, render_summary};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_new, NO_VALUE};
use riftmaths::value::*;

fn full(op: u16, a: &str, b: &str) -> (String, String) {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_text(&mut ar, a).unwrap();
    let y = push_text(&mut ar, b).unwrap();
    call(op, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS);
    (render_full(&ar, &tr), render_summary(&ar, &tr))
}

#[test]
fn add_with_carries() {
    let want = "\
ADD(457, 68) = 525
  signs positive and positive: add the sizes, keep the sign
  column 1: 7 + 8 + carry 0 = 15, write 5, carry 1
  column 2: 5 + 6 + carry 1 = 12, write 2, carry 1
  column 3: 4 + 0 + carry 1 = 5, write 5, carry 0
";
    let (f, s) = full(OP_ADD, "457", "68");
    assert_eq!(f, want);
    assert_eq!(s, "ADD(457, 68) = 525\n");
}

#[test]
fn add_with_final_carry() {
    let want = "\
ADD(95, 7) = 102
  signs positive and positive: add the sizes, keep the sign
  column 1: 5 + 7 + carry 0 = 12, write 2, carry 1
  column 2: 9 + 0 + carry 1 = 10, write 0, carry 1
  column 3: write the final carry 1
";
    assert_eq!(full(OP_ADD, "95", "7").0, want);
}

#[test]
fn sub_with_sign_change_and_borrow() {
    let want = "\
SUB(12, 45) = -33
  subtracting is adding the opposite; signs positive and negative differ: subtract the smaller size from the larger, keep the larger's sign
  compare sizes 12 and 45: smaller
  column 1: 5 - 2 - borrow 0 = 3, borrow 0
  column 2: 4 - 1 - borrow 0 = 3, borrow 0
";
    assert_eq!(full(OP_SUB, "12", "45").0, want);
    let want2 = "\
SUB(52, 17) = 35
  subtracting is adding the opposite; signs positive and negative differ: subtract the smaller size from the larger, keep the larger's sign
  compare sizes 52 and 17: larger
  column 1: 2 - 7 - borrow 0 + 10 = 5, borrow 1
  column 2: 5 - 1 - borrow 1 = 3, borrow 0
";
    assert_eq!(full(OP_SUB, "52", "17").0, want2);
}

#[test]
fn mul_rows_then_traced_add() {
    let want = "\
MUL(-12, 45) = -540
  signs negative and positive: the product is negative
  column 1: 2 x 5 + carry 0 = 10, write 0, carry 1
  column 2: 1 x 5 + carry 1 = 6, write 6, carry 0
  row for digit 5 (place 1): 60
  column 2: 2 x 4 + carry 0 = 8, write 8, carry 0
  column 3: 1 x 4 + carry 0 = 4, write 4, carry 0
  row for digit 4 (place 2): 480
  ADD(60, 480) = 540
    signs positive and positive: add the sizes, keep the sign
    column 1: 0 + 0 + carry 0 = 0, write 0, carry 0
    column 2: 6 + 8 + carry 0 = 14, write 4, carry 1
    column 3: 0 + 4 + carry 1 = 5, write 5, carry 0
  apply the sign: -540
";
    assert_eq!(full(OP_MUL, "-12", "45").0, want);
}

#[test]
fn euclidean_divmod_of_a_negative_dividend() {
    let want = "\
DIVMOD(-7, 2) = quotient -4, remainder 1
  |2| = 2
  compare sizes 7 and 2: larger
  bring down 7: current 7
  largest digit d with d x 2 <= 7: 3
  the number 3
  MUL(2, 3) = 6
    signs positive and positive: the product is positive
    column 1: 2 x 3 + carry 0 = 6, write 6, carry 0
    row for digit 3 (place 1): 6
    apply the sign: 6
  SUB(7, 6) = 1
    subtracting is adding the opposite; signs positive and negative differ: subtract the smaller size from the larger, keep the larger's sign
    compare sizes 7 and 6: larger
    column 1: 7 - 6 - borrow 0 = 1, borrow 0
  compare sizes 1 and 2: smaller
  dividing the sizes gives quotient 3, remainder 1
  the dividend is negative and the remainder is not 0: quotient size + 1, remainder = |divisor| - remainder, so 0 <= r < |divisor|
  the number 1
  ADD(3, 1) = 4
    signs positive and positive: add the sizes, keep the sign
    column 1: 3 + 1 + carry 0 = 4, write 4, carry 0
  SUB(2, 1) = 1
    subtracting is adding the opposite; signs positive and negative differ: subtract the smaller size from the larger, keep the larger's sign
    compare sizes 2 and 1: larger
    column 1: 2 - 1 - borrow 0 = 1, borrow 0
  apply the sign: -4
  so -7 = -4 x 2 + 1
";
    let (f, s) = full(OP_DIVMOD, "-7", "2");
    assert_eq!(f, want);
    assert_eq!(s, "DIVMOD(-7, 2) = quotient -4, remainder 1\n");
}

#[test]
fn error_is_rendered_like_any_other_outcome() {
    let want = "\
DIVMOD(5, 0): error, division by zero
  error: division by zero
";
    assert_eq!(full(OP_DIVMOD, "5", "0").0, want);
}

#[test]
fn rendering_is_byte_identical_on_two_runs() {
    for (op, a, b) in [(OP_GCD, "1071", "-462"), (OP_RAT_ADD, "1/6", "-3/4"), (OP_POW, "-3", "13")] {
        assert_eq!(full(op, a, b), full(op, a, b));
        assert!(full(op, a, b).0.lines().count() > 5);
    }
}
