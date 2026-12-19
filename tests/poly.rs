//! polynomial values, the four operations, the parser and renderer, and the checker.

use riftmaths::check::{check_call, check_trace, V_ERROR_CONFIRMED, V_ERROR_UNCHECKED, V_PASS, V_RESIDUE_CHECKED, V_WRONG};
use riftmaths::engine::call;
use riftmaths::poly::parse_poly;
use riftmaths::run::{answer_text, limits_for, solve, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, serialise, trace_new, NO_VALUE};
use riftmaths::value::*;

fn run(op: u16, f: &str, g: &str) -> Solved {
    solve(op, f, g, &limits_for(op))
}

fn result_text(s: &Solved) -> String {
    value_text(&s.arena, s.calls.result[0])
}

fn round_trip(t: &str) -> String {
    let mut a = arena_new();
    let v = parse_poly(&mut a, t).unwrap_or_else(|e| panic!("{t}: {e}"));
    value_text(&a, v)
}

#[test]
fn parse_then_render_round_trips() {
    for t in ["x^4 - 1", "-3x^2 - (1/2)x + 5/3", "x", "-x + 2", "0", "(1/2)x^3 - x + 5/3", "7", "-5/3", "x^10 + x"] {
        assert_eq!(round_trip(t), t);
    }
    // an optional '*' and free spaces read the same polynomial
    assert_eq!(round_trip("3*x^2+ 2 x -1"), "3x^2 + 2x - 1");
    assert_eq!(round_trip("x + x^3"), "x^3 + x", "terms in any order are sorted, which is not arithmetic");
}

#[test]
fn the_parser_refuses_what_would_need_arithmetic_or_is_ambiguous() {
    for t in ["1/2x", "x + x", "x^1", "x^0", "(2/4)x", "(4/2)x", "0x", "3*", "", "x +", "2x^2 3x"] {
        let mut a = arena_new();
        assert!(parse_poly(&mut a, t).is_err(), "{t:?} should be refused");
    }
}

#[test]
fn add_sub_and_cancellation_to_zero() {
    let s = run(OP_POLY_ADD, "x^2 + 1", "x^2 - 1");
    assert_eq!(result_text(&s), "2x^2");
    assert_eq!(verdict(&s), V_PASS);
    let s = run(OP_POLY_SUB, "x + 1", "x + 1");
    assert_eq!(result_text(&s), "0");
    assert_eq!(verdict(&s), V_PASS);
    let s = run(OP_POLY_SUB, "x^3", "(1/2)x - 2");
    assert_eq!(result_text(&s), "x^3 - (1/2)x + 2");
    assert_eq!(verdict(&s), V_PASS);
}

#[test]
fn multiply_with_integers_and_rationals() {
    let s = run(OP_POLY_MUL, "x - 1", "x + 1");
    assert_eq!(result_text(&s), "x^2 - 1");
    assert_eq!(verdict(&s), V_PASS);
    let s = run(OP_POLY_MUL, "(1/2)x + 1", "2x - 2");
    assert_eq!(result_text(&s), "x^2 + x - 2");
    assert_eq!(verdict(&s), V_PASS);
    let s = run(OP_POLY_MUL, "0", "x + 1");
    assert_eq!(result_text(&s), "0");
    assert_eq!(verdict(&s), V_PASS);
}

#[test]
fn divide_with_remainder() {
    let s = run(OP_POLY_DIVMOD, "x^3 - 1", "x - 1");
    assert_eq!(answer_text(&s), "quotient x^2 + x + 1, remainder 0");
    assert_eq!(verdict(&s), V_PASS);
    let s = run(OP_POLY_DIVMOD, "x^2 + 1", "2x");
    assert_eq!(answer_text(&s), "quotient (1/2)x, remainder 1");
    assert_eq!(verdict(&s), V_PASS);
    let s = run(OP_POLY_DIVMOD, "4x^2 + 2", "2");
    assert_eq!(answer_text(&s), "quotient 2x^2 + 1, remainder 0");
    assert_eq!(verdict(&s), V_PASS);
    let s = run(OP_POLY_DIVMOD, "x + 1", "x^2");
    assert_eq!(answer_text(&s), "quotient 0, remainder x + 1");
    assert_eq!(verdict(&s), V_PASS);
    let s = run(OP_POLY_DIVMOD, "3x^4 - 2x^2 + x - 5", "2x^2 + 1");
    assert_eq!(verdict(&s), V_PASS, "{}", answer_text(&s));
}

#[test]
fn refusals_follow_the_contract_order() {
    let s = run(OP_POLY_DIVMOD, "x + 1", "0");
    assert_eq!(s.calls.status[0], ERR_DIV_BY_ZERO);
    assert_eq!(verdict(&s), V_ERROR_CONFIRMED);
    // a product of degree 80 is over POLY_MUL's cap of 64 for small coefficients
    let s = run(OP_POLY_MUL, "x^40 + 1", "x^40 - 1");
    assert_eq!(s.calls.status[0], ERR_TOO_LARGE);
    // A dividend of degree 9 is over the non-monic integer cap of 8 (d <= 5), but not over the monic cap of 32
    let s = run(OP_POLY_DIVMOD, "x^9 + 1", "2x - 1");
    assert_eq!(s.calls.status[0], ERR_TOO_LARGE);
    let s = run(OP_POLY_DIVMOD, "x^20 + 1", "x - 1");
    assert_eq!(s.calls.status[0], ERR_NONE);
    assert_eq!(verdict(&s), V_PASS);
    // a rational coefficient lowers MUL's cap to 8 (d <= 5)
    let s = run(OP_POLY_MUL, "(1/2)x^5", "(1/3)x^5");
    assert_eq!(s.calls.status[0], ERR_TOO_LARGE);
    // a divisor of higher degree does no work and is never capped
    let s = run(OP_POLY_DIVMOD, "(1/2)x^3", "x^40");
    assert_eq!(answer_text(&s), "quotient 0, remainder (1/2)x^3");
    // an argument that is not a polynomial is a bad argument
    let mut a = arena_new();
    let f = parse_poly(&mut a, "x + 1").unwrap();
    let three = push_i128(&mut a, 3);
    assert_eq!(check_call(OP_POLY_ADD, [f, three, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &a), V_ERROR_CONFIRMED);
}

#[test]
fn a_polynomial_is_refused_by_every_number_slot() {
    // It must not be read as 0
    for op in [OP_ADD, OP_SUB, OP_MUL, OP_DIVMOD, OP_RAT_ADD, OP_RAT_SUB, OP_RAT_MUL, OP_RAT_DIV, OP_RAT_CMP, OP_POW] {
        let mut a = arena_new();
        let three = push_i128(&mut a, 3);
        let p = parse_poly(&mut a, "x^2 + 1").unwrap();
        let (mut t, mut c) = (trace_new(), calls_new());
        call(op, [three, p, NO_VALUE], &mut a, &mut t, &mut c, &limits_for(op));
        assert_eq!(c.status[0], ERR_BAD_ARG, "{}", tool_name(op));
        assert_eq!(check_call(op, c.args[0], c.result[0], c.aux[0], c.status[0], &a), V_ERROR_CONFIRMED, "{}", tool_name(op));
    }
}

#[test]
fn a_non_canonical_coefficient_is_a_bad_argument() {
    // 2/4 is not reduced, 4/2 is an integer written as a fraction
    for (n, d) in [(2, 4), (4, 2)] {
        let mut a = arena_new();
        let (nv, dv) = (push_i128(&mut a, n), push_i128(&mut a, d));
        let q = push_rat(&mut a, nv, dv);
        let f = push_poly(&mut a, 1, &[q], &[1]);
        let g = parse_poly(&mut a, "x").unwrap();
        let (mut t, mut c) = (trace_new(), calls_new());
        call(OP_POLY_ADD, [f, g, NO_VALUE], &mut a, &mut t, &mut c, &limits_for(OP_POLY_ADD));
        assert_eq!(c.status[0], ERR_BAD_ARG);
        assert_eq!(check_call(OP_POLY_ADD, c.args[0], c.result[0], c.aux[0], c.status[0], &a), V_ERROR_CONFIRMED);
    }
}

#[test]
fn a_too_large_refusal_under_every_cap_is_wrong() {
    // The checker restates the caps
    let mut a = arena_new();
    let f = parse_poly(&mut a, "x + 1").unwrap();
    let g = parse_poly(&mut a, "x - 1").unwrap();
    assert_eq!(check_call(OP_POLY_MUL, [f, g, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a), V_WRONG);
    let big = parse_poly(&mut a, "x^40 + 1").unwrap();
    assert_eq!(check_call(OP_POLY_MUL, [big, big, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a), V_ERROR_UNCHECKED);
}

#[test]
fn the_engine_and_the_checker_agree_at_every_cap_boundary() {
    // The two copies of the caps cannot drift. At the cap the engine computes and the checker
    // calls a TooLarge wrong; one degree over, the engine refuses and the checker does not call it wrong. Sparse
    // arguments keep the at-cap calls cheap.
    use riftmaths::engine::DEFAULT_LIMITS;
    use riftmaths::poly::{div_cap, mul_cap};
    for d in [5u32, 10, 20] {
        let c = format!("1{}", "0".repeat(d as usize - 1));
        for rat in [false, true] {
            let k = if rat { format!("{c}/7") } else { c.clone() };
            // (op, cap, first argument at degree n, second argument)
            let cases = [
                (OP_POLY_MUL, mul_cap(d, rat), true, "x + 1"),
                (OP_POLY_DIVMOD, div_cap(d, rat, true), false, "x + 1"),
                (OP_POLY_DIVMOD, div_cap(d, rat, false), false, "2x + 1"),
            ];
            for (op, cap, product, second) in cases {
                for (n, over) in [(cap, false), (cap + 1, true)] {
                    // a product's result degree is n, so its first factor has degree n - 1
                    let e = if product { n - 1 } else { n };
                    // every cap is at least 1 (MUL at least 2), so e >= 1
                    let text = if e == 1 { format!("x + {k}") } else { format!("x^{e} + {k}") };
                    let mut a = arena_new();
                    let f = parse_poly(&mut a, &text).unwrap_or_else(|err| panic!("{text}: {err}"));
                    let g = parse_poly(&mut a, second).unwrap();
                    let fabricated = check_call(op, [f, g, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a);
                    let (mut t, mut calls) = (trace_new(), calls_new());
                    call(op, [f, g, NO_VALUE], &mut a, &mut t, &mut calls, &DEFAULT_LIMITS);
                    let status = *calls.status.last().unwrap();
                    let at = format!("op {op} rat={rat} {d} digits ({text}) and ({second})");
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
    }
}

#[test]
fn a_pass_past_the_prime_budget_is_residue_checked_not_proved() {
    // A 2,000-digit coefficient (about 6,640 bits) needs a height bound beyond the 64-prime budget
    let big = format!("{}x + 1", "7".repeat(2000));
    let s = run(OP_POLY_ADD, &big, "x");
    assert_eq!(s.calls.status[0], ERR_NONE);
    assert_eq!(verdict(&s), V_RESIDUE_CHECKED);
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_RESIDUE_CHECKED);
}

#[test]
fn the_parser_refuses_leading_zeros() {
    // The text round trip is exact
    for t in ["007x", "x^02", "(01/2)x", "(1/02)x", "1/02"] {
        let mut a = arena_new();
        assert!(parse_poly(&mut a, t).is_err(), "{t:?} should be refused");
    }
}

/// A wrong answer pushed into the solved arena, judged by the checker against the call's real arguments.
fn judge(s: &Solved, wrong_q: &str, wrong_r: Option<&str>) -> u8 {
    let mut a = s.arena.clone();
    let q = parse_poly(&mut a, wrong_q).unwrap();
    let r = match wrong_r {
        Some(t) => parse_poly(&mut a, t).unwrap(),
        None => NO_VALUE,
    };
    check_call(s.calls.opcode[0], s.args, q, [r, NO_VALUE, NO_VALUE, NO_VALUE], ERR_NONE, &a)
}

#[test]
fn the_checker_fails_corrupted_answers() {
    let s = run(OP_POLY_MUL, "x - 1", "x + 1");
    assert_eq!(judge(&s, "x^2 - 2", None), V_WRONG, "a coefficient off by one");
    assert_eq!(judge(&s, "x^2", None), V_WRONG, "a dropped term");
    assert_eq!(judge(&s, "x^3 - 1", None), V_WRONG, "a wrong degree");
    let s = run(OP_POLY_DIVMOD, "x^3 - 1", "x - 1");
    assert_eq!(judge(&s, "x^2 + x", Some("1")), V_WRONG, "quotient and remainder that do not recombine");
    assert_eq!(judge(&s, "x", Some("x^2 + x - 1")), V_WRONG, "a remainder of too high a degree");
}

#[test]
fn the_checker_catches_an_error_at_the_fixed_primes_blind_spot() {
    // 5x is right; 5 + P, with P the product of the three fixed primes, has the same residue mod each of them
    let p: i128 = ((1i128 << 61) - 1) * 1_000_000_007 * 998_244_353;
    let s = run(OP_POLY_MUL, "x", "5");
    assert_eq!(result_text(&s), "5x");
    let mut a = s.arena.clone();
    let c = push_i128(&mut a, 5 + p);
    let wrong = push_poly(&mut a, 1, &[c], &[1]);
    assert_eq!(check_call(OP_POLY_MUL, s.args, wrong, [NO_VALUE; 4], ERR_NONE, &a), V_WRONG);
}

#[test]
fn two_polynomials_differing_only_in_an_exponent_hash_differently() {
    let mut a = arena_new();
    let c = push_i128(&mut a, 3);
    let mut b = a.clone();
    push_poly(&mut a, 1, &[c], &[2]);
    push_poly(&mut b, 1, &[c], &[3]);
    let (t, k) = (trace_new(), calls_new());
    assert_ne!(serialise(&a, &t, &k), serialise(&b, &t, &k));
}

#[test]
fn replay_is_identical() {
    for (op, f, g) in [(OP_POLY_MUL, "(1/2)x^2 - 3x + 1", "x^3 - (2/3)"), (OP_POLY_DIVMOD, "x^5 - 2x + 7", "3x^2 - 1")] {
        let (s1, s2) = (run(op, f, g), run(op, f, g));
        assert_eq!(serialise(&s1.arena, &s1.trace, &s1.calls), serialise(&s2.arena, &s2.trace, &s2.calls));
        assert_eq!(verdict(&s1), V_PASS);
    }
}
