//! `POLY_RATROOTS`. Hand-worked cases, the degenerate table, the
//! candidate rows, refusals at the size, count and degree caps, replay, and the checker on hand-corrupted answers.

use riftmaths::check::{check_call, check_trace, V_ERROR_CONFIRMED, V_ERROR_UNCHECKED, V_PASS, V_WRONG};
use riftmaths::engine::{Limits, DEFAULT_LIMITS};
use riftmaths::poly::{parse_poly, ratroots_cap, RATROOTS_END_DIGITS};
use riftmaths::run::{answer_text, limits_for, solve, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_id, trace_new, K_ERROR, K_ROOT_CANDIDATE, K_ZERO_ROOT, NO_VALUE};
use riftmaths::value::*;

fn run(f: &str) -> Solved {
    solve(OP_POLY_RATROOTS, f, "", &limits_for(OP_POLY_RATROOTS))
}

/// (roots, multiplicities, h, c) as text, after asserting the call and the whole trace pass the checker and that a
/// correct trace has no error rows (a non-root is data).
fn rr(f: &str) -> [String; 4] {
    let s = run(f);
    assert_eq!(s.calls.status[0], ERR_NONE, "{f}: {}", answer_text(&s));
    assert_eq!(verdict(&s), V_PASS, "{f}: {}", answer_text(&s));
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS, "{f}");
    assert!(!s.trace.kind.contains(&K_ERROR), "{f}: an error row in a correct trace");
    let t = |v: u32| value_text(&s.arena, v);
    [t(s.calls.result[0]), t(s.calls.aux[0][0]), t(s.calls.aux[0][1]), t(s.calls.aux[0][2])]
}

fn four(r: &str, m: &str, h: &str, c: &str) -> [String; 4] {
    [r.to_string(), m.to_string(), h.to_string(), c.to_string()]
}

/// The checker's verdict on a hand-written answer for the real f.
fn judge(f: &str, roots: &[&str], mults: &[&str], h: &str, c: &str) -> u8 {
    let mut a = arena_new();
    let fx = parse_poly(&mut a, f).unwrap();
    let r: Vec<u32> = roots.iter().map(|t| push_text(&mut a, t).unwrap()).collect();
    let m: Vec<u32> = mults.iter().map(|t| push_text(&mut a, t).unwrap()).collect();
    let rl = push_list(&mut a, &r);
    let ml = push_list(&mut a, &m);
    let hx = parse_poly(&mut a, h).unwrap();
    let cx = push_text(&mut a, c).unwrap();
    check_call(OP_POLY_RATROOTS, [fx, NO_VALUE, NO_VALUE], rl, [ml, hx, cx, NO_VALUE], ERR_NONE, &a)
}

/// The engine's status on f and the checker's verdict on a fabricated `TooLarge` for it.
fn engine_and_fabricated(f_text: &str) -> (u8, u8) {
    let mut a = arena_new();
    let f = parse_poly(&mut a, f_text).unwrap_or_else(|e| panic!("{f_text}: {e}"));
    let fabricated = check_call(OP_POLY_RATROOTS, [f, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a);
    let (mut t, mut calls) = (trace_new(), calls_new());
    riftmaths::engine::call(OP_POLY_RATROOTS, [f, NO_VALUE, NO_VALUE], &mut a, &mut t, &mut calls, &DEFAULT_LIMITS);
    (*calls.status.last().unwrap(), fabricated)
}

/// Engine computes and the checker rejects a fabricated refusal (under the caps), or the engine refuses and the checker
/// accepts the refusal (over them).
fn agree_at(f_text: &str, over: bool) {
    let (status, fabricated) = engine_and_fabricated(f_text);
    if over {
        assert_eq!(status, ERR_TOO_LARGE, "the engine should refuse: {f_text}");
        assert_ne!(fabricated, V_WRONG, "the checker should accept the refusal: {f_text}");
    } else {
        assert_ne!(status, ERR_TOO_LARGE, "the engine should compute: {f_text}");
        assert_eq!(fabricated, V_WRONG, "the checker should reject the refusal: {f_text}");
    }
}

#[test]
fn the_degenerate_table() {
    let s = run("0");
    assert_eq!(s.calls.status[0], ERR_BAD_ARG);
    assert_eq!(verdict(&s), V_ERROR_CONFIRMED);
    assert_eq!(rr("5"), four("[]", "[]", "1", "5"));
    assert_eq!(rr("-3/4"), four("[]", "[]", "1", "-3/4"));
    assert_eq!(rr("5x^3"), four("[0]", "[3]", "1", "5"));
    assert_eq!(rr("3x + 6"), four("[-2]", "[1]", "1", "3"));
    assert_eq!(rr("x^2 + x + 1"), four("[]", "[]", "x^2 + x + 1", "1")); // every candidate fails: h = g
}

#[test]
fn hand_worked_cases() {
    assert_eq!(rr("x^2 - 2"), four("[]", "[]", "x^2 - 2", "1"));
    assert_eq!(rr("4x^2 - 12x + 9"), four("[3/2]", "[2]", "1", "1")); // (2x − 3)²
    assert_eq!(rr("x^3 - x"), four("[-1, 0, 1]", "[1, 1, 1]", "1", "1"));
    assert_eq!(rr("x^5 + x^4 - 5x^3 - x^2 + 8x - 4"), four("[-2, 1]", "[2, 3]", "1", "1")); // (x − 1)³(x + 2)²
    assert_eq!(rr("(1/2)x^2 - 1/8"), four("[-1/2, 1/2]", "[1, 1]", "1", "1/8"));
    assert_eq!(rr("-x^3 + x^2 - x + 1"), four("[1]", "[1]", "x^2 + 1", "-1")); // −(x − 1)(x² + 1)
    assert_eq!(answer_text(&run("x^2 - 2")), "no rational root; remaining factor x^2 - 2");
    assert_eq!(answer_text(&run("x^3 - x")), "roots -1 (multiplicity 1), 0 (multiplicity 1), 1 (multiplicity 1); no other rational root");
    assert_eq!(
        answer_text(&run("-x^3 + x^2 - x + 1")),
        "roots 1 (multiplicity 1); no other rational root; remaining factor x^2 + 1"
    );
}

#[test]
fn the_candidate_rows() {
    // root 0 is structural (K_ZERO_ROOT, raw k); candidates are q ascending, |p| ascending, the negative first
    let s = run("x^4 - x^2");
    let zero: Vec<u32> = (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == K_ZERO_ROOT).map(|i| s.trace.ins[i][0]).collect();
    assert_eq!(zero, vec![2]);
    let cand: Vec<(String, u32)> = (0..s.trace.kind.len())
        .filter(|&i| s.trace.kind[i] == K_ROOT_CANDIDATE)
        .map(|i| (value_text(&s.arena, s.trace.ins[i][0]), s.trace.outs[i][0]))
        .collect();
    assert_eq!(cand, vec![("-1".to_string(), 1), ("1".to_string(), 1)]);
    // the Cauchy filter: on 2x² + x + 3, |3|·2 > 1·(2 + 3), so the candidates ±3 are dropped (pos 1)
    let s = run("2x^2 + x + 3");
    let dropped: Vec<String> = (0..s.trace.kind.len())
        .filter(|&i| s.trace.kind[i] == K_ROOT_CANDIDATE && s.trace.pos[i] == 1)
        .map(|i| value_text(&s.arena, s.trace.ins[i][0]))
        .collect();
    assert_eq!(dropped, vec!["-3", "3"]);
    assert_eq!(rr("2x^2 + x + 3"), four("[]", "[]", "2x^2 + x + 3", "1"));
}

#[test]
fn a_near_root_fails_at_the_last_step_and_the_next_candidate_succeeds() {
    // on: on x² − 5x + 6 the candidates −1 and 1 divide all the way down and fail only at the remainder; 2 then
    // succeeds and 3 finishes it
    let s = run("x^2 - 5x + 6");
    let cand: Vec<(String, u32)> = (0..s.trace.kind.len())
        .filter(|&i| s.trace.kind[i] == K_ROOT_CANDIDATE)
        .map(|i| (value_text(&s.arena, s.trace.ins[i][0]), s.trace.outs[i][0]))
        .collect();
    assert_eq!(&cand[..3], &[("-1".to_string(), 0), ("1".to_string(), 0), ("-2".to_string(), 0)]);
    assert!(cand.contains(&("2".to_string(), 1)) && cand.contains(&("3".to_string(), 1)), "{cand:?}");
    assert_eq!(rr("x^2 - 5x + 6"), four("[2, 3]", "[1, 1]", "1", "1"));
    // on: after a success the next try on the quotient ends on a nonzero final remainder (q = 1)
    assert_eq!(rr("x^3 - 3x^2 + 2x"), four("[0, 1, 2]", "[1, 1, 1]", "1", "1"));
    // a q > 1 candidate that fails early (a coefficient not divisible) beside one that succeeds
    assert_eq!(rr("6x^2 - x - 2"), four("[-1/2, 2/3]", "[1, 1]", "1", "1"));
}

#[test]
fn replay_is_identical() {
    for f in ["x^5 + x^4 - 5x^3 - x^2 + 8x - 4", "(1/2)x^2 - 1/8", "6x^2 - x - 2", "x^2 - 2"] {
        let (s1, s2) = (run(f), run(f));
        assert_eq!(trace_id(&s1.arena, &s1.trace, &s1.calls), trace_id(&s2.arena, &s2.trace, &s2.calls), "{f}");
    }
}

#[test]
fn refusals() {
    // a 10-digit constant term: refused TooLarge by the size cap before any division (not by the step cap), and the
    // checker accepts the refusal
    let s = run("x^2 + x + 1000000007");
    assert_eq!(s.calls.status[0], ERR_TOO_LARGE);
    assert_ne!(verdict(&s), V_WRONG);
    assert!(s.trace.kind.len() < 40, "refused before the divisors: {} rows", s.trace.kind.len());
    // on: only the leading coefficient over the size cap
    let s = run("1000003x^2 + x + 1");
    assert_eq!(s.calls.status[0], ERR_TOO_LARGE);
    assert_ne!(verdict(&s), V_WRONG);
    // a step stop is unchecked
    let s = solve(OP_POLY_RATROOTS, "x^5 + x^4 - 5x^3 - x^2 + 8x - 4", "", &Limits { max_steps: 40, ..limits_for(OP_POLY_RATROOTS) });
    assert_eq!(s.calls.status[0], ERR_STEP_CAP);
    assert_eq!(verdict(&s), V_ERROR_UNCHECKED);
    // an outer BadArg on a nonzero, well-formed f is wrong (a non-root is data, never an error); on f = 0 it is confirmed
    let mut a = arena_new();
    let f = parse_poly(&mut a, "x^2 - 1").unwrap();
    let z = parse_poly(&mut a, "0").unwrap();
    assert_eq!(check_call(OP_POLY_RATROOTS, [f, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &a), V_WRONG);
    assert_eq!(check_call(OP_POLY_RATROOTS, [z, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &a), V_ERROR_CONFIRMED);
}

#[test]
fn the_engine_and_the_checker_agree_at_the_size_cap() {
    let d = RATROOTS_END_DIGITS as usize;
    let at = "9".repeat(d); // the largest end within the cap
    let over = format!("1{}3", "0".repeat(d - 1)); // d + 1 digits
    agree_at(&format!("x^2 + x + {at}"), false);
    agree_at(&format!("x^2 + x + {over}"), true);
    agree_at(&format!("{at}x^2 + x + 1"), false);
    agree_at(&format!("{over}x^2 + x + 1"), true);
    // the ends are g's, after the content and x^k: 10^d·(x^3 + 2x) has small ends
    agree_at(&format!("1{}x^3 + 2{}x", "0".repeat(d), "0".repeat(d)), false);
}

#[test]
fn the_engine_and_the_checker_agree_at_the_count_cap() {
    // d(100800) = 126: N = 2·126·1 = 252 is within 256; d(55440) = 120: with a leading 2, N = 2·120·2 = 480 is over
    agree_at("x^2 + x + 100800", false);
    agree_at("x^2 + x + 55440", false);
    agree_at("2x^2 + x + 55440", true);
    agree_at("x^2 + x + 720720", true);
}

#[test]
fn the_engine_and_the_checker_agree_at_the_degree_cap() {
    for d in [5u32, 10, 20] {
        let c = format!("1{}", "0".repeat(d as usize - 1));
        for rat in [false, true] {
            let cap = ratroots_cap(d, rat);
            for n in [cap, cap + 1] {
                // the size cap would refuse a long constant term first, so the tier is set by a middle coefficient
                let f_text = if rat { format!("x^{n} + ({c}/7)x + 1") } else { format!("x^{n} + {c}x + 1") };
                agree_at(&f_text, n > cap);
            }
        }
    }
}

#[test]
fn the_checker_against_hand_corrupted_answers() {
    let f = "x^5 + x^4 - 5x^3 - x^2 + 8x - 4"; // (x − 1)³(x + 2)²
    assert_eq!(judge(f, &["-2", "1"], &["2", "3"], "1", "1"), V_PASS);
    // a dropped root: the identity holds with h carrying it, but h has a rational root
    assert_eq!(judge(f, &["1"], &["3"], "x^2 + 4x + 4", "1"), V_WRONG);
    // a multiplicity off (the degree sum fails), and off with h making up the degree (the identity fails)
    assert_eq!(judge(f, &["-2", "1"], &["2", "2"], "1", "1"), V_WRONG);
    assert_eq!(judge(f, &["-2", "1"], &["1", "3"], "x + 2", "1"), V_WRONG);
    // unsorted, and a duplicate
    assert_eq!(judge(f, &["1", "-2"], &["3", "2"], "1", "1"), V_WRONG);
    assert_eq!(judge("x^2 - 2x + 1", &["1", "1"], &["1", "1"], "1", "1"), V_WRONG);
    // h off, and h not primitive (c compensating), and h with lc < 0
    assert_eq!(judge("-x^3 + x^2 - x + 1", &["1"], &["1"], "x^2 + 2", "-1"), V_WRONG);
    assert_eq!(judge("-x^3 + x^2 - x + 1", &["1"], &["1"], "2x^2 + 2", "-1/2"), V_WRONG);
    assert_eq!(judge("-x^3 + x^2 - x + 1", &["1"], &["1"], "-x^2 - 1", "1"), V_WRONG);
    assert_eq!(judge("-x^3 + x^2 - x + 1", &["1"], &["1"], "x^2 + 1", "-1"), V_PASS);
    // a zero multiplicity, a forged multiplicity 10^30, lists of unequal length
    assert_eq!(judge("x^2 - 1", &["-1", "1", "2"], &["1", "1", "0"], "1", "1"), V_WRONG);
    let big = format!("1{}", "0".repeat(30));
    assert_eq!(judge("x - 1", &["1"], &[big.as_str()], "1", "1"), V_WRONG);
    assert_eq!(judge("x^2 - 1", &["-1", "1"], &["1"], "x - 1", "1"), V_WRONG);
    // a rational root: (2x − 3)², and the same root given as an unreduced or demoted value
    assert_eq!(judge("4x^2 - 12x + 9", &["3/2"], &["2"], "1", "1"), V_PASS);
    assert_eq!(judge("4x^2 - 12x + 9", &["3/2"], &["2"], "1", "4"), V_WRONG);
    // the content: (1/2)x² − 1/8 = (1/8)(2x + 1)(2x − 1)
    assert_eq!(judge("(1/2)x^2 - 1/8", &["-1/2", "1/2"], &["1", "1"], "1", "1/8"), V_PASS);
    assert_eq!(judge("(1/2)x^2 - 1/8", &["-1/2", "1/2"], &["1", "1"], "1", "1/2"), V_WRONG);
    // the result is not a list
    let mut a = arena_new();
    let fx = parse_poly(&mut a, f).unwrap();
    let c = push_text(&mut a, "1").unwrap();
    let one = parse_poly(&mut a, "1").unwrap();
    assert_eq!(check_call(OP_POLY_RATROOTS, [fx, NO_VALUE, NO_VALUE], fx, [fx, one, c, NO_VALUE], ERR_NONE, &a), V_WRONG);
}

#[test]
fn a_missed_root_is_found_past_the_residue_test() {
    // a hand-written h with a rational root whose E is 0 at every prime: E is then computed exactly and the answer is
    // wrong; h = 6x² − x − 2 = (2x + 1)(3x − 2) on f = h
    assert_eq!(judge("6x^2 - x - 2", &[], &[], "6x^2 - x - 2", "1"), V_WRONG);
    assert_eq!(judge("6x^2 - x - 2", &["-1/2", "2/3"], &["1", "1"], "1", "1"), V_PASS);
}

#[test]
fn the_count_caps_worst_case_is_in_and_the_rational_caps_are_not_above_the_integer_ones() {
    // A monic g whose a₀ has 128 divisors (N = 256, the count cap) is computed, at 5 and 6 digits
    agree_at("x^2 + x + 83160", false);
    agree_at("x^2 + x + 999000", false);
    agree_at("x^2 + x + 973896", false);
    // A rational f whose content leaves the tier's integer worst case is held to the integer cap
    for d in [5u32, 10, 20] {
        assert!(ratroots_cap(d, true) <= ratroots_cap(d, false), "{d} digits");
    }
}

#[test]
fn the_completeness_step_is_bounded_at_the_size_cap() {
    // A forged answer whose h has an end past 10^D is unchecked, never trial-divided past the cap
    let big = format!("1{}3", "0".repeat(RATROOTS_END_DIGITS as usize - 1));
    let h = format!("x^2 + {big}");
    assert_eq!(judge(&h, &[], &[], &h, "1"), V_ERROR_UNCHECKED);
    let h = format!("{big}x^2 + 1");
    assert_eq!(judge(&h, &[], &[], &h, "1"), V_ERROR_UNCHECKED);
    // within the cap it is still decided
    assert_eq!(judge("x^2 + 999999", &[], &[], "x^2 + 999999", "1"), V_PASS);
}
