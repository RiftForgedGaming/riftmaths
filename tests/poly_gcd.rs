//! POLY_GCD. Hand-worked cases, the degenerate table, the trace, refusals, the
//! checker on hand-corrupted answers, and the cofactors' coprimality judged mod p.

use riftmaths::check::{check_call, check_trace, gcd_coprime_modp, V_ERROR_UNCHECKED, V_PASS, V_WRONG};
use riftmaths::engine::Limits;
use riftmaths::poly::parse_poly;
use riftmaths::run::{answer_text, limits_for, solve, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::{K_SUBRES_STEP, NO_VALUE};

// Knuth's non-normal pair (degree 8) is over the 5-digit tier's measured cap (7), so its PRS test runs past `validate`
// in `poly::gcd_tests` (crate-internal, as `measure` does); the checker judges its result there.
use riftmaths::value::*;

fn run(a: &str, b: &str) -> Solved {
    solve(OP_POLY_GCD, a, b, &limits_for(OP_POLY_GCD))
}

/// The call's answer, after asserting it passes the checker (call and whole trace).
fn ok(a: &str, b: &str) -> String {
    let s = run(a, b);
    assert_eq!(s.calls.status[0], ERR_NONE, "{a} / {b}: {}", answer_text(&s));
    assert_eq!(verdict(&s), V_PASS, "{a} / {b}: {}", answer_text(&s));
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS, "{a} / {b}");
    answer_text(&s)
}

/// The checker's verdict on a hand-written (h, u, v) for the real arguments f, g.
fn judge(f: &str, g: &str, h: &str, u: &str, v: &str) -> u8 {
    let mut a = arena_new();
    let (fx, gx) = (parse_poly(&mut a, f).unwrap(), parse_poly(&mut a, g).unwrap());
    let (hx, ux, vx) = (parse_poly(&mut a, h).unwrap(), parse_poly(&mut a, u).unwrap(), parse_poly(&mut a, v).unwrap());
    check_call(OP_POLY_GCD, [fx, gx, NO_VALUE], hx, [ux, vx, NO_VALUE, NO_VALUE], ERR_NONE, &a)
}

#[test]
fn the_degenerate_table() {
    // No PRS in any of these
    assert_eq!(ok("0", "0"), "gcd 0, cofactors 0, 0");
    assert_eq!(ok("2x + 4", "0"), "gcd x + 2, cofactors 2, 0");
    assert_eq!(ok("0", "-3x^2 + 6"), "gcd x^2 - 2, cofactors 0, -3");
    assert_eq!(ok("3", "x^2 + 1"), "gcd 1, cofactors 3, x^2 + 1");
    assert_eq!(ok("x^2 + 1", "-5"), "gcd 1, cofactors x^2 + 1, -5");
    // two constants
    assert_eq!(ok("3", "5"), "gcd 1, cofactors 3, 5");
}

#[test]
fn hand_worked() {
    // x^4 - 1 = (x^2 - 1)(x^2 + 1), x^3 + x^2 - x - 1 = (x^2 - 1)(x + 1)
    assert_eq!(ok("x^4 - 1", "x^3 + x^2 - x - 1"), "gcd x^2 - 1, cofactors x^2 + 1, x + 1");
    // the sign of the content and the cofactors
    assert_eq!(ok("-x + 1", "x - 1"), "gcd x - 1, cofactors -1, 1");
    // equal degrees: δ = 0 at the first step
    assert_eq!(ok("x^2 + 3x + 2", "x^2 + 4x + 3"), "gcd x + 1, cofactors x + 2, x + 3");
    // g | f, and the swap (deg g > deg f)
    assert_eq!(ok("x^3 - x", "x + 1"), "gcd x + 1, cofactors x^2 - x, 1");
    assert_eq!(ok("x + 1", "x^3 - x"), "gcd x + 1, cofactors 1, x^2 - x");
    // gcd(f, f) is f made monic
    assert_eq!(ok("2x^2 + 4", "2x^2 + 4"), "gcd x^2 + 2, cofactors 2, 2");
    // coprime
    assert_eq!(ok("x^2 + 1", "x - 3"), "gcd 1, cofactors x^2 + 1, x - 3");
}

#[test]
fn rational_arguments() {
    // gcd(x^2/2 - 1/2, x/3 + 1/3) = x + 1
    let t = ok("(1/2)x^2 - 1/2", "(1/3)x + 1/3");
    assert!(t.starts_with("gcd x + 1, cofactors "), "{t}");
}

#[test]
fn a_large_common_factor() {
    // f = c·p1, g = c·p2 with c of 20 digits; the products come from the engine's own POLY_MUL
    let c = "12345678901234567890x + 98765432109876543211";
    let f = answer_text(&solve(OP_POLY_MUL, c, "x^2 + 3", &limits_for(OP_POLY_MUL)));
    let g = answer_text(&solve(OP_POLY_MUL, c, "x - 7", &limits_for(OP_POLY_MUL)));
    let t = ok(&f, &g);
    assert!(t.starts_with("gcd x + "), "{t}");
}

#[test]
fn the_swap_is_a_step_of_its_own() {
    let s = run("x + 1", "x^3 - x");
    let swaps = (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == K_SUBRES_STEP && s.trace.pos[i] == 0).count();
    assert_eq!(swaps, 1);
}

#[test]
fn replay_is_identical() {
    for (a, b) in [("x^4 - 1", "x^3 + x^2 - x - 1"), ("(1/2)x^2 - 1/2", "(1/3)x + 1/3"), ("x^7 + 3x^5 - 2x^2 + 5", "2x^5 - x^3 + 4x - 1")] {
        let (s1, s2) = (run(a, b), run(a, b));
        assert_eq!(riftmaths::trace::serialise(&s1.arena, &s1.trace, &s1.calls), riftmaths::trace::serialise(&s2.arena, &s2.trace, &s2.calls));
    }
}

#[test]
fn the_checker_rejects_corrupted_answers() {
    let (f, g) = ("x^4 - 1", "x^3 + x^2 - x - 1");
    assert_eq!(judge(f, g, "x^2 - 1", "x^2 + 1", "x + 1"), V_PASS);
    // h missing a factor: the identities hold, but u and v share x + 1, so Res(u, v) = 0 is proved
    assert_eq!(judge(f, g, "x - 1", "x^3 + x^2 + x + 1", "x^2 + 2x + 1"), V_WRONG);
    // h with an extra factor: an identity fails
    assert_eq!(judge(f, g, "x^3 + x^2 - x - 1", "x^2 + 1", "x + 1"), V_WRONG);
    // h not monic
    assert_eq!(judge(f, g, "2x^2 - 2", "(1/2)x^2 + 1/2", "(1/2)x + 1/2"), V_WRONG);
    // u off by one coefficient
    assert_eq!(judge(f, g, "x^2 - 1", "x^2 + 2", "x + 1"), V_WRONG);
    // u and v swapped
    assert_eq!(judge(f, g, "x^2 - 1", "x + 1", "x^2 + 1"), V_WRONG);
    // a zero cofactor where none can be
    assert_eq!(judge(f, g, "x^2 - 1", "0", "x + 1"), V_WRONG);
    // the degenerate cases: gcd(f, 0) must make h f's associate (v = 0, u a nonzero constant)
    assert_eq!(judge("2x + 4", "0", "x + 2", "2", "0"), V_PASS);
    assert_eq!(judge("2x^2 + 4x", "0", "x", "2x + 4", "0"), V_WRONG);
    assert_eq!(judge("0", "0", "0", "0", "0"), V_PASS);
    assert_eq!(judge("0", "0", "1", "0", "0"), V_WRONG);
}

#[test]
fn a_missing_factor_past_the_budget_is_unchecked() {
    // u = (x + 1)·A, v = (x + 1)·B of degree 21 with 38-digit coefficients; with h = 1 the
    // identities hold and Res(u, v) = 0, but its bound passes the 64-prime budget, so the verdict is unchecked
    let big = "12345678901234567890123456789012345678";
    let a_text: String = (0..=20).map(|e| if e == 0 { format!("{big}") } else { format!("{big}x^{e}") }).rev().collect::<Vec<_>>().join(" + ");
    let a_text = a_text.replace("x^1 ", "x ");
    let b_text = a_text.replacen(big, "98765432109876543210987654321098765432", 1);
    let u = answer_text(&solve(OP_POLY_MUL, "x + 1", &a_text, &limits_for(OP_POLY_MUL)));
    let v = answer_text(&solve(OP_POLY_MUL, "x + 1", &b_text, &limits_for(OP_POLY_MUL)));
    assert_eq!(judge(&u, &v, "1", &u, &v), V_ERROR_UNCHECKED);
}

#[test]
fn refusals() {
    // a step stop is unchecked
    let s = solve(OP_POLY_GCD, "x^4 - 1", "x^3 + x^2 - x - 1", &Limits { max_steps: 40, ..limits_for(OP_POLY_GCD) });
    assert_eq!(s.calls.status[0], ERR_STEP_CAP);
    assert_eq!(verdict(&s), V_ERROR_UNCHECKED);
    // POLY_GCD has no BadArg of its own: one on well-formed arguments is an engine fault, so the checker calls it wrong
    let mut a = arena_new();
    let (f, g) = (parse_poly(&mut a, "x^2 - 1").unwrap(), parse_poly(&mut a, "x - 1").unwrap());
    assert_eq!(check_call(OP_POLY_GCD, [f, g, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &a), V_WRONG);
}

#[test]
fn coprimality_mod_p() {
    let pair = |u: &str, v: &str| {
        let mut a = arena_new();
        let (x, y) = (parse_poly(&mut a, u).unwrap(), parse_poly(&mut a, v).unwrap());
        gcd_coprime_modp(&a, x, y)
    };
    let p61 = (1u64 << 61) - 1;
    // coprime at the first prime
    assert_eq!(pair("x - 1", "x - 2"), (Some(true), Some(p61)));
    // not coprime, proved
    assert_eq!(pair("x^2 - 3x + 2", "x^2 + 2x - 3").0, Some(false));
    // one zero residue proves nothing: Res(x, x + c) = c = 2^61 - 1, so the first prime sees a common
    // factor and a later prime proves the pair coprime
    let (r, p) = pair("x", "x + 2305843009213693951");
    assert_eq!(r, Some(true));
    assert_ne!(p, Some(p61));
    // a prime skipped for a denominator, and one skipped for a leading coefficient
    assert_ne!(pair("(1/2305843009213693951)x + 1", "x + 2").1, Some(p61));
    assert_ne!(pair("2305843009213693951x + 1", "x + 2").1, Some(p61));
}

#[test]
fn the_engine_and_the_checker_agree_at_the_gcd_cap_boundary() {
    // At the cap the engine computes and the checker calls a TooLarge wrong; one degree over, the
    // engine refuses and the checker does not call it wrong. Sparse arguments keep the calls cheap.
    use riftmaths::engine::DEFAULT_LIMITS;
    use riftmaths::poly::gcd_cap;
    use riftmaths::trace::{calls_new, trace_new};
    for d in [5u32, 10, 20] {
        let c = format!("1{}", "0".repeat(d as usize - 1));
        for rat in [false, true] {
            let cap = gcd_cap(d, rat);
            for n in [cap, cap + 1] {
                let f_text = if rat { format!("x^{n} + {c}/7") } else { format!("x^{n} + {c}") };
                let f_text = if n == 1 { f_text.replace("x^1 ", "x ") } else { f_text };
                let mut a = arena_new();
                let f = parse_poly(&mut a, &f_text).unwrap_or_else(|e| panic!("{f_text}: {e}"));
                let g = parse_poly(&mut a, "x + 1").unwrap();
                let fabricated = check_call(OP_POLY_GCD, [f, g, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a);
                let (mut t, mut calls) = (trace_new(), calls_new());
                riftmaths::engine::call(OP_POLY_GCD, [f, g, NO_VALUE], &mut a, &mut t, &mut calls, &DEFAULT_LIMITS);
                let status = *calls.status.last().unwrap();
                let at = format!("{d} digits, rational {rat}, degree {n}: ({f_text}) and (x + 1)");
                if n > cap {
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

#[test]
fn the_nested_bypass_does_not_reach_a_top_level_call() {
    // `exec_nested` skips the degree caps for POLY_GCD's nested calls only. A top-level POLY_PREM one
    // degree over its own cap is still refused, before and after a GCD whose PRS runs nested PREMs.
    use riftmaths::poly::prem_cap;
    for d in [5u32, 10, 20] {
        let c = format!("1{}", "0".repeat(d as usize - 1));
        let n = prem_cap(d) + 1;
        let f = format!("x^{n} + {c}");
        let s = solve(OP_POLY_PREM, &f, "2x + 1", &limits_for(OP_POLY_PREM));
        assert_eq!(s.calls.status[0], ERR_TOO_LARGE, "PREM degree {n}, {d} digits, before a GCD");
        assert_eq!(ok("x^4 - 1", "x^3 + x^2 - x - 1"), "gcd x^2 - 1, cofactors x^2 + 1, x + 1");
        let s = solve(OP_POLY_PREM, &f, "2x + 1", &limits_for(OP_POLY_PREM));
        assert_eq!(s.calls.status[0], ERR_TOO_LARGE, "PREM degree {n}, {d} digits, after a GCD");
    }
}
