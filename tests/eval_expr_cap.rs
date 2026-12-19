//! Routing of the step cap: EVAL_EXPR gets max_steps 8,000,000 and every
//! other family keeps DEFAULT_LIMITS.max_steps (4,000,000), so limits and run IDs are unchanged.

use riftmaths::engine::DEFAULT_LIMITS;
use riftmaths::gen::FAMILIES;
use riftmaths::run::{limits_for, solve, verdict};
use riftmaths::tools::*;

const SEED1: &str = "934821 + (899092224217767 / 903622855 ^ 20 - 22191256156 ^ 0 / -3027178972)";

#[test]
fn eval_expr_has_an_eight_million_step_cap_and_every_other_family_keeps_the_default() {
    let eval = limits_for(OP_EVAL_EXPR);
    assert_eq!(eval.max_steps, 8_000_000);
    assert_eq!(eval.max_digits, DEFAULT_LIMITS.max_digits);
    for &f in FAMILIES.iter() {
        assert_eq!(limits_for(f), DEFAULT_LIMITS, "{}", tool_name(f));
    }
}

#[test]
fn seed_one_problem_passes_through_solve_under_the_family_cap() {
    let s = solve(OP_EVAL_EXPR, SEED1, "", &limits_for(OP_EVAL_EXPR));
    assert_eq!(s.calls.status[0], ERR_NONE);
    assert_eq!(verdict(&s), riftmaths::check::V_PASS);
}
