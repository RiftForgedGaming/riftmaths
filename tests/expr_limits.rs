//! A problem that reached the earlier 4,000,000-step cap (EVAL_EXPR gets
//! 8,000,000; the other families keep DEFAULT_LIMITS). The limit is passed in. Routing of the family cap is pinned in tests/eval_expr_cap.rs.

use riftmaths::check::{V_ERROR_UNCHECKED, V_PASS};
use riftmaths::engine::{Limits, DEFAULT_LIMITS};
use riftmaths::run::{solve, verdict};
use riftmaths::tools::*;

/// The seed-1 EVAL_EXPR problem that needs 4,108,184 steps.
const SEED1_NEEDS_MORE_THAN_FOUR_MILLION: &str = "934821 + (899092224217767 / 903622855 ^ 20 - 22191256156 ^ 0 / -3027178972)";

#[test]
fn seed_one_problem_passes_inside_an_eight_million_step_cap() {
    let limits = Limits { max_digits: DEFAULT_LIMITS.max_digits, max_steps: 8_000_000 };
    let s = solve(OP_EVAL_EXPR, SEED1_NEEDS_MORE_THAN_FOUR_MILLION, "", &limits);
    assert_eq!(s.calls.status[0], ERR_NONE);
    assert_eq!(s.trace.kind.len(), 4_108_184, "measured need");
    assert_eq!(verdict(&s), V_PASS);
}

#[test]
fn seed_one_problem_stops_at_the_default_four_million_cap() {
    let s = solve(OP_EVAL_EXPR, SEED1_NEEDS_MORE_THAN_FOUR_MILLION, "", &DEFAULT_LIMITS);
    // A step-cap stop has its own status (ERR_STEP_CAP; it was once reported as ERR_TOO_LARGE)
    assert_eq!(s.calls.status[0], ERR_STEP_CAP);
    // the cap is checked before each row, so the trace stops a few rows past it
    assert!((4_000_000..=4_000_010).contains(&s.trace.kind.len()), "got {}", s.trace.kind.len());
    assert_eq!(verdict(&s), V_ERROR_UNCHECKED);
}

#[test]
fn an_injected_step_cap_is_honoured_without_a_long_run() {
    let limits = Limits { max_digits: DEFAULT_LIMITS.max_digits, max_steps: 1_000 };
    let s = solve(OP_EVAL_EXPR, SEED1_NEEDS_MORE_THAN_FOUR_MILLION, "", &limits);
    assert_eq!(s.calls.status[0], ERR_STEP_CAP);
    assert!((1_000..=1_010).contains(&s.trace.kind.len()), "got {}", s.trace.kind.len());
    assert_eq!(verdict(&s), V_ERROR_UNCHECKED);
}
