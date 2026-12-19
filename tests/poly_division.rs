//! POLY_PREM, POLY_CONTENT, POLY_EXQUO, POLY_DERIV. Hand-worked cases,
//! refusals, the checker's verdicts on corrupted answers, and EXQUO's refusal judged by Gauss's lemma.

use riftmaths::check::{check_call, check_trace, V_ERROR_CONFIRMED, V_PASS, V_WRONG};
use riftmaths::poly::parse_poly;
use riftmaths::run::{answer_text, limits_for, solve, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::NO_VALUE;
use riftmaths::value::*;

fn run(op: u16, a: &str, b: &str) -> Solved {
    solve(op, a, b, &limits_for(op))
}

/// The call's answer, after asserting it passes the checker (call and whole trace).
fn ok(op: u16, a: &str, b: &str) -> String {
    let s = run(op, a, b);
    assert_eq!(s.calls.status[0], ERR_NONE, "{a} / {b}: {}", answer_text(&s));
    assert_eq!(verdict(&s), V_PASS, "{a} / {b}: {}", answer_text(&s));
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS, "{a} / {b}");
    answer_text(&s)
}

fn status(op: u16, a: &str, b: &str) -> u8 {
    run(op, a, b).calls.status[0]
}

/// The checker's verdict on a hand-written answer for the call's real arguments.
fn judge(op: u16, a: &str, b: &str, res: &str, aux0: Option<&str>) -> u8 {
    let s = run(op, a, b);
    let mut ar = s.arena.clone();
    let r = parse_poly(&mut ar, res).unwrap();
    let x = match aux0 {
        Some(t) if op == OP_POLY_CONTENT => push_text(&mut ar, t).unwrap(),
        Some(t) => parse_poly(&mut ar, t).unwrap(),
        None => NO_VALUE,
    };
    check_call(op, s.args, r, [x, NO_VALUE, NO_VALUE, NO_VALUE], ERR_NONE, &ar)
}

#[test]
fn prem_by_hand() {
    // 2^2 (x^2 + 1) = (2x - 1)(2x + 1) + 5
    assert_eq!(ok(OP_POLY_PREM, "x^2 + 1", "2x + 1"), "pseudo-remainder 5, pseudo-quotient 2x - 1");
    // deg f < deg g: δ = 0, r = f, q = 0
    assert_eq!(ok(OP_POLY_PREM, "x + 1", "x^2"), "pseudo-remainder x + 1, pseudo-quotient 0");
    // the zero polynomial
    assert_eq!(ok(OP_POLY_PREM, "0", "3x"), "pseudo-remainder 0, pseudo-quotient 0");
    // a constant divisor: 3^3 (x^2 + x + 1) = q·3, r = 0
    assert_eq!(ok(OP_POLY_PREM, "x^2 + x + 1", "3"), "pseudo-remainder 0, pseudo-quotient 9x^2 + 9x + 9");
    // a gap in the dividend still scales every position (the full δ)
    ok(OP_POLY_PREM, "x^5 - 7", "4x^2 + 3");
}

#[test]
fn prem_on_knuths_pair() {
    // TAOCP 4.6.1's example; the identity is checked by the checker
    ok(OP_POLY_PREM, "x^8 + x^6 - 3x^4 - 3x^3 + 8x^2 + 2x - 5", "3x^6 + 5x^4 - 4x^2 - 9x + 21");
}

#[test]
fn prem_and_exquo_take_integers_only() {
    assert_eq!(status(OP_POLY_PREM, "(1/2)x + 1", "x"), ERR_BAD_ARG);
    assert_eq!(status(OP_POLY_EXQUO, "x^2", "(1/2)x"), ERR_BAD_ARG);
    assert_eq!(status(OP_POLY_PREM, "x + 1", "0"), ERR_DIV_BY_ZERO);
    assert_eq!(status(OP_POLY_EXQUO, "x + 1", "0"), ERR_DIV_BY_ZERO);
}

#[test]
fn content_by_hand() {
    assert_eq!(ok(OP_POLY_CONTENT, "6x^2 - 4", ""), "content 2, primitive part 3x^2 - 2");
    assert_eq!(ok(OP_POLY_CONTENT, "(1/2)x - 3/4", ""), "content 1/4, primitive part 2x - 3");
    assert_eq!(ok(OP_POLY_CONTENT, "-2x + 4", ""), "content -2, primitive part x - 2");
    assert_eq!(ok(OP_POLY_CONTENT, "-(2/3)x^2 - (4/9)x", ""), "content -2/9, primitive part 3x^2 + 2x");
    // constants and zero
    assert_eq!(ok(OP_POLY_CONTENT, "5", ""), "content 5, primitive part 1");
    assert_eq!(ok(OP_POLY_CONTENT, "-3/7", ""), "content -3/7, primitive part 1");
    assert_eq!(ok(OP_POLY_CONTENT, "0", ""), "content 0, primitive part 0");
}

#[test]
fn exquo_by_hand() {
    assert_eq!(ok(OP_POLY_EXQUO, "x^2 - 1", "x - 1"), "x + 1");
    assert_eq!(ok(OP_POLY_EXQUO, "6x^2 - 6", "2x + 2"), "3x - 3");
    assert_eq!(ok(OP_POLY_EXQUO, "4x + 6", "2"), "2x + 3");
    assert_eq!(ok(OP_POLY_EXQUO, "0", "x"), "0");
}

#[test]
fn an_inexact_division_is_refused_and_the_refusal_is_confirmed() {
    // x / 2x: divides over Q but not in Z[x]; cont(2x) = 2 does not divide cont(x) = 1
    let s = run(OP_POLY_EXQUO, "x", "2x");
    assert_eq!(s.calls.status[0], ERR_BAD_ARG);
    assert_eq!(verdict(&s), V_ERROR_CONFIRMED);
    // x^2 + 1 / x + 1: a nonzero remainder (2) at a good prime
    let s = run(OP_POLY_EXQUO, "x^2 + 1", "x + 1");
    assert_eq!(s.calls.status[0], ERR_BAD_ARG);
    assert_eq!(verdict(&s), V_ERROR_CONFIRMED);
    // a refused division by a constant is decided exactly: 4x + 6 by 2 divides, so the refusal is wrong
    let s = run(OP_POLY_EXQUO, "4x + 6", "2");
    assert_eq!(check_call(OP_POLY_EXQUO, s.args, NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &s.arena), V_WRONG);
    // a refusal of an exact division is never confirmed
    let s = run(OP_POLY_EXQUO, "x^2 - 1", "x - 1");
    let v = check_call(OP_POLY_EXQUO, s.args, NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &s.arena);
    assert_ne!(v, V_ERROR_CONFIRMED);
    assert_ne!(v, V_PASS);
}

#[test]
fn deriv_by_hand() {
    assert_eq!(ok(OP_POLY_DERIV, "3x^3 - (1/2)x^2 + 5", ""), "9x^2 - x");
    assert_eq!(ok(OP_POLY_DERIV, "x", ""), "1");
    assert_eq!(ok(OP_POLY_DERIV, "7", ""), "0");
    assert_eq!(ok(OP_POLY_DERIV, "0", ""), "0");
}

#[test]
fn the_checker_fails_corrupted_answers() {
    assert_eq!(judge(OP_POLY_PREM, "x^2 + 1", "2x + 1", "6", Some("2x - 1")), V_WRONG);
    assert_eq!(judge(OP_POLY_PREM, "x^2 + 1", "2x + 1", "5", Some("2x + 1")), V_WRONG);
    // a pseudo-remainder of too high a degree
    assert_eq!(judge(OP_POLY_PREM, "x^2 + 1", "2x + 1", "x + 5", Some("2x - 1")), V_WRONG);
    // content: a primitive part with a negative lead, with a common factor, or a wrong content
    assert_eq!(judge(OP_POLY_CONTENT, "6x^2 - 4", "", "-3x^2 + 2", Some("-2")), V_WRONG);
    assert_eq!(judge(OP_POLY_CONTENT, "6x^2 - 4", "", "6x^2 - 4", Some("1")), V_WRONG);
    assert_eq!(judge(OP_POLY_CONTENT, "6x^2 - 4", "", "3x^2 - 2", Some("3")), V_WRONG);
    // exact quotient off by one coefficient; a rational quotient
    assert_eq!(judge(OP_POLY_EXQUO, "x^2 - 1", "x - 1", "x + 2", None), V_WRONG);
    assert_eq!(judge(OP_POLY_EXQUO, "x", "2x", "1/2", None), V_WRONG);
    assert_eq!(judge(OP_POLY_DERIV, "3x^3 + 5", "", "9x^2 + 1", None), V_WRONG);
}

#[test]
fn a_one_argument_operation_ignores_the_second_slot() {
    // solve passes NO_VALUE; render and answer text do not read it
    let s = run(OP_POLY_DERIV, "x^2", "");
    assert_eq!(s.args[1], NO_VALUE);
    assert_eq!(answer_text(&s), "2x");
}

#[test]
fn the_engine_and_the_checker_agree_at_every_cap_boundary() {
    // At the cap the engine computes and the checker calls a TooLarge wrong; one degree over, the
    // engine refuses and the checker does not call it wrong. Sparse arguments keep the calls cheap.
    use riftmaths::engine::DEFAULT_LIMITS;
    use riftmaths::poly::{content_cap, exquo_cap, prem_cap};
    use riftmaths::trace::{calls_new, trace_new};
    for d in [5u32, 10, 20] {
        let c = format!("1{}", "0".repeat(d as usize - 1));
        let mut cases: Vec<(u16, u32, String, String)> = Vec::new();
        for n in [prem_cap(d), prem_cap(d) + 1] {
            cases.push((OP_POLY_PREM, n, format!("x^{n} + {c}"), "2x + 1".into()));
        }
        for n in [exquo_cap(d), exquo_cap(d) + 1] {
            cases.push((OP_POLY_EXQUO, n, format!("{c}x^{n} - {c}"), "x - 1".into()));
        }
        for n in [content_cap(d, true), content_cap(d, true) + 1] {
            cases.push((OP_POLY_CONTENT, n, format!("x^{n} + {c}/7"), String::new()));
        }
        for (op, n, f_text, g_text) in cases {
            let cap = match op {
                OP_POLY_PREM => prem_cap(d),
                OP_POLY_EXQUO => exquo_cap(d),
                _ => content_cap(d, true),
            };
            let over = n > cap;
            let text = if n == 1 { f_text.replace("x^1 ", "x ") } else { f_text };
            let mut a = arena_new();
            let f = parse_poly(&mut a, &text).unwrap_or_else(|e| panic!("{text}: {e}"));
            let g = if g_text.is_empty() { NO_VALUE } else { parse_poly(&mut a, &g_text).unwrap() };
            let fabricated = check_call(op, [f, g, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a);
            let (mut t, mut calls) = (trace_new(), calls_new());
            riftmaths::engine::call(op, [f, g, NO_VALUE], &mut a, &mut t, &mut calls, &DEFAULT_LIMITS);
            let status = *calls.status.last().unwrap();
            let at = format!("op {op} {d} digits ({text}) and ({g_text})");
            if over {
                assert_eq!(status, ERR_TOO_LARGE, "the engine should refuse: {at}");
                assert_ne!(fabricated, V_WRONG, "the checker should accept the refusal: {at}");
            } else {
                assert_ne!(status, ERR_TOO_LARGE, "the engine should compute: {at}");
                assert_eq!(fabricated, V_WRONG, "the checker should reject the refusal: {at}");
            }
        }
    }
}

#[test]
fn replay_is_identical() {
    for (op, a, b) in [(OP_POLY_PREM, "x^5 - 7", "4x^2 + 3"), (OP_POLY_CONTENT, "(1/2)x - 3/4", ""), (OP_POLY_EXQUO, "6x^2 - 6", "2x + 2")] {
        let (s1, s2) = (run(op, a, b), run(op, a, b));
        assert_eq!(riftmaths::trace::serialise(&s1.arena, &s1.trace, &s1.calls), riftmaths::trace::serialise(&s2.arena, &s2.trace, &s2.calls));
    }
}
