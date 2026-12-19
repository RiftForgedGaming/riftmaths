//! End to end: generate, compute with a trace, check
//! independently, hash. Every generated problem passes; the run ID repeats per seed.
//! The full 10,000-problem gate is the `math_engine` bin (release build).

use riftmaths::check::V_PASS;
use riftmaths::engine::DEFAULT_LIMITS;
use riftmaths::gen::*;
use riftmaths::run::*;
use riftmaths::tools::OP_EVAL_EXPR;

#[test]
fn every_generated_problem_passes_the_checker() {
    let p = generate(1, 1000, SPLIT_ALL);
    let r = run_problems(&p, &DEFAULT_LIMITS);
    assert_eq!(r.verdict.len(), 1000);
    for i in 0..1000 {
        assert_eq!(r.verdict[i], V_PASS, "problem {i}: {} -> {}", p.text[i], r.answer[i]);
        assert!(!r.answer[i].is_empty());
        assert!(r.steps[i] > 0);
    }
}

#[test]
fn run_id_is_reproducible_per_seed() {
    let r1 = run_problems(&generate(1, 300, SPLIT_ALL), &DEFAULT_LIMITS);
    let r2 = run_problems(&generate(1, 300, SPLIT_ALL), &DEFAULT_LIMITS);
    let r3 = run_problems(&generate(2, 300, SPLIT_ALL), &DEFAULT_LIMITS);
    assert_eq!(r1.trace_id, r2.trace_id);
    assert_eq!(run_id(&r1), run_id(&r2));
    assert_ne!(run_id(&r1), run_id(&r3));
}

#[test]
fn answers_read_like_answers() {
    let s = solve(riftmaths::tools::OP_DIVMOD, "-7", "2", &DEFAULT_LIMITS);
    assert_eq!(answer_text(&s), "quotient -4, remainder 1");
    let s = solve(riftmaths::tools::OP_RAT_ADD, "1/2", "1/3", &DEFAULT_LIMITS);
    assert_eq!(answer_text(&s), "5/6");
    let s = solve(riftmaths::tools::OP_GCD, "12", "-18", &DEFAULT_LIMITS);
    assert_eq!(answer_text(&s), "6");
    let s = solve(riftmaths::tools::OP_DIVMOD, "1", "0", &DEFAULT_LIMITS);
    assert_eq!(answer_text(&s), "error: division by zero");
}

/// `run_id_hex` of `run_problems(generate(1, 500, SPLIT_ALL))` on the engine, taken when this release was first built. Changing it means a changed trace or verdict for an existing family.
const RUN_ID_500_SEED_1: &str = "2006bb8533c1fcecf96a074fa1d5a5b93c491a1fcc2e8edad678ef1488f76c89";

#[test]
fn run_id_is_pinned_before_the_expression_gate() {
    let r = run_problems(&generate(1, 500, SPLIT_ALL), &DEFAULT_LIMITS);
    assert_eq!(run_id_hex(&r), RUN_ID_500_SEED_1);
}

#[test]
fn no_pinned_run_problem_reaches_the_step_cap() {
    // ERR_STEP_CAP changed a status code, so the pinned run above must not contain a step stop
    // (it would have been re-pinned silently otherwise)
    let p = generate(1, 500, SPLIT_ALL);
    for i in 0..p.id.len() {
        let s = solve(p.family[i], &p.a_text[i], &p.b_text[i], &DEFAULT_LIMITS);
        assert_ne!(s.calls.status[0], riftmaths::tools::ERR_STEP_CAP, "problem {i}: {}", p.text[i]);
    }
}

// ------------------------------------------------------------------ EVAL_EXPR

#[test]
fn eval_expr_problem_passes_the_checker_through_solve() {
    // the expression text is the operand a; operand b is empty for this family
    let p = generate_expr(1, 200, SPLIT_ALL);
    for i in 0..p.id.len() {
        let s = solve(OP_EVAL_EXPR, &p.a_text[i], &p.b_text[i], &DEFAULT_LIMITS);
        assert_eq!(verdict(&s), V_PASS, "{} -> {}", p.text[i], answer_text(&s));
    }
}

#[test]
fn every_generated_expr_problem_passes_run_problems() {
    let p = generate_expr(1, 1000, SPLIT_ALL);
    // Expression runs must use the family cap (limits_for), not DEFAULT_LIMITS.
    let r = run_problems(&p, &limits_for(OP_EVAL_EXPR));
    assert_eq!(r.verdict.len(), 1000);
    for i in 0..1000 {
        assert_eq!(r.verdict[i], V_PASS, "problem {i}: {} -> {}", p.text[i], r.answer[i]);
        assert!(!r.answer[i].is_empty());
    }
}
