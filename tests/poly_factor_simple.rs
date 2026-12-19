//! `POLY_FACTOR` for square-free inputs whose parts are irreducible at a good prime
//! (r = 1) or linear; every other input is refused `TooLarge`, and the checker restates each refusal from f. Berlekamp
//! mod p is traced row by row (`K_MODP_STEP`, checked by `check_trace`). The checker's certificate: the product identity, and each
//! factor's irreducibility by exact low-degree tests, a rational-root search, Eisenstein on shifts and degree patterns, else
//! "irreducibility unproved" (6).

use riftmaths::check::{check_call, check_trace, V_ERROR_CONFIRMED, V_ERROR_UNCHECKED, V_IRRED_UNPROVED, V_PASS, V_WRONG};
use riftmaths::engine::{Limits, DEFAULT_LIMITS};
use riftmaths::poly::{factor_cap, parse_poly};
use riftmaths::run::{answer_text, limits_for, solve, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_id, trace_new, K_ERROR, K_FACTOR_PRIME, K_MODP_STEP, NO_VALUE};
use riftmaths::value::*;

fn run(f: &str) -> Solved {
    solve(OP_POLY_FACTOR, f, "", &limits_for(OP_POLY_FACTOR))
}

/// (factors, multiplicities, c) as text, after asserting the call and the whole trace pass and that no error row is written.
fn fac(f: &str) -> [String; 3] {
    let s = run(f);
    assert_eq!(s.calls.status[0], ERR_NONE, "{f}: {}", answer_text(&s));
    assert_eq!(verdict(&s), V_PASS, "{f}: {}", answer_text(&s));
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS, "{f}");
    assert!(!s.trace.kind.contains(&K_ERROR), "{f}: an error row");
    let t = |v: u32| value_text(&s.arena, v);
    [t(s.calls.result[0]), t(s.calls.aux[0][0]), t(s.calls.aux[0][1])]
}

fn three(l: &str, m: &str, c: &str) -> [String; 3] {
    [l.to_string(), m.to_string(), c.to_string()]
}

/// The checker's verdict on a hand-written answer for the real f.
fn judge(f: &str, factors: &[&str], mults: &[&str], c: &str) -> u8 {
    let mut a = arena_new();
    let fx = parse_poly(&mut a, f).unwrap();
    let fs: Vec<u32> = factors.iter().map(|t| parse_poly(&mut a, t).unwrap()).collect();
    let ms: Vec<u32> = mults.iter().map(|t| push_text(&mut a, t).unwrap()).collect();
    let fl = push_list(&mut a, &fs);
    let ml = push_list(&mut a, &ms);
    let cx = push_text(&mut a, c).unwrap();
    check_call(OP_POLY_FACTOR, [fx, NO_VALUE, NO_VALUE], fl, [ml, cx, NO_VALUE, NO_VALUE], ERR_NONE, &a)
}

/// The engine's status on f, and the checker's verdict on a fabricated `TooLarge` for it.
fn status_and_fabricated(f_text: &str) -> (u8, u8) {
    let mut a = arena_new();
    let f = parse_poly(&mut a, f_text).unwrap_or_else(|e| panic!("{f_text}: {e}"));
    let fabricated = check_call(OP_POLY_FACTOR, [f, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a);
    let (mut t, mut calls) = (trace_new(), calls_new());
    riftmaths::engine::call(OP_POLY_FACTOR, [f, NO_VALUE, NO_VALUE], &mut a, &mut t, &mut calls, &DEFAULT_LIMITS);
    (*calls.status.last().unwrap(), fabricated)
}

/// The engine refuses exactly when the checker's own restatement accepts the refusal.
fn agree(f_text: &str) -> u8 {
    let (status, fabricated) = status_and_fabricated(f_text);
    if status == ERR_TOO_LARGE {
        assert_ne!(fabricated, V_WRONG, "the checker should accept the refusal: {f_text}");
    } else {
        assert_eq!(fabricated, V_WRONG, "the checker should reject a refusal the engine did not make: {f_text}");
    }
    status
}

#[test]
fn the_degenerate_table() {
    let s = run("0");
    assert_eq!(s.calls.status[0], ERR_BAD_ARG);
    assert_eq!(verdict(&s), V_ERROR_CONFIRMED);
    assert_eq!(fac("5"), three("[]", "[]", "5"));
    assert_eq!(fac("-3/4"), three("[]", "[]", "-3/4"));
    assert_eq!(fac("6x + 4"), three("[3x + 2]", "[1]", "2"));
    assert_eq!(fac("5x^3"), three("[x]", "[3]", "5"));
    assert_eq!(fac("x^2 + 1"), three("[x^2 + 1]", "[1]", "1"));
}

#[test]
fn hand_worked_cases() {
    assert_eq!(fac("x^3 - 2"), three("[x^3 - 2]", "[1]", "1"));
    assert_eq!(fac("x^3 + x"), three("[x, x^2 + 1]", "[1, 1]", "1"));
    assert_eq!(fac("(1/2)x^2 + 1/2"), three("[x^2 + 1]", "[1]", "1/2"));
    assert_eq!(fac("-2x^2 - 2"), three("[x^2 + 1]", "[1]", "-2"));
    assert_eq!(fac("x^2 + x + 1"), three("[x^2 + x + 1]", "[1]", "1"));
    assert_eq!(fac("x^5 - x^4 + 3"), three("[x^5 - x^4 + 3]", "[1]", "1"));
    assert_eq!(answer_text(&run("x^3 + x")), "factors 1 · x · (x^2 + 1)");
    assert_eq!(answer_text(&run("-2x^2 - 2")), "factors -2 · (x^2 + 1)");
}

#[test]
fn refusals_are_restated_by_the_checker() {
    // refused in, answered since (r > 1; the Yun path): a fabricated refusal is now wrong
    for f in ["x^2 - 1", "x^4 + 1", "x^4 - 10x^2 + 1", "x^4 + 4", "6x^2 - x - 2", "x^4 + 2x^2 + 1", "x^2 + 105"] {
        assert_eq!(agree(f), ERR_NONE, "{f}");
    }
    // computed answers: a fabricated refusal is wrong
    for f in ["x^2 + 1", "x^3 - 2", "x^3 + x", "x^2 + x + 1", "5", "6x + 4"] {
        assert_eq!(agree(f), ERR_NONE, "{f}");
    }
    // on: an input not square-free mod most small primes. x² + P, P the product of the first 36 odd primes: at most 4
    // good primes below 100, refused by the engine; the checker restates it (P is past 20 digits, so over the tiers too)
    let mut primes = Vec::new();
    let mut n = 3u64;
    while primes.len() < 36 {
        if (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0) {
            primes.push(n);
        }
        n += 2;
    }
    let mut digits = vec![1u32];
    for &q in &primes {
        let mut carry = 0u64;
        for d in digits.iter_mut() {
            let t = *d as u64 * q + carry;
            *d = (t % 10) as u32;
            carry = t / 10;
        }
        while carry > 0 {
            digits.push((carry % 10) as u32);
            carry /= 10;
        }
    }
    let big: String = digits.iter().rev().map(|d| char::from(b'0' + *d as u8)).collect();
    assert_eq!(agree(&format!("x^2 + {big}")), ERR_TOO_LARGE);
    // a step stop is unchecked; an outer BadArg on a nonzero f is wrong, on f = 0 confirmed
    let s = solve(OP_POLY_FACTOR, "x^5 - x^4 + 3", "", &Limits { max_steps: 30, ..limits_for(OP_POLY_FACTOR) });
    assert_eq!(s.calls.status[0], ERR_STEP_CAP);
    assert_eq!(verdict(&s), V_ERROR_UNCHECKED);
    let mut a = arena_new();
    let f = parse_poly(&mut a, "x^2 + 1").unwrap();
    let z = parse_poly(&mut a, "0").unwrap();
    assert_eq!(check_call(OP_POLY_FACTOR, [f, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &a), V_WRONG);
    assert_eq!(check_call(OP_POLY_FACTOR, [z, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &a), V_ERROR_CONFIRMED);
}

#[test]
fn the_prime_rows_and_the_traced_berlekamp() {
    // x² + x + 1: 3 is bad (it is (x − 1)² mod 3); 5 is good with r = 1, the early exit
    let s = run("x^2 + x + 1");
    let rows: Vec<(u32, u32, u32)> = (0..s.trace.kind.len())
        .filter(|&i| s.trace.kind[i] == K_FACTOR_PRIME)
        .map(|i| (s.trace.ins[i][0], s.trace.ins[i][1], s.trace.pos[i]))
        .collect();
    // the shortcut: 3 tested and not square-free (r slot 0), 5 square-free (1); then the scan: 3 bad, 5 the early exit
    assert_eq!(rows, vec![(3, 0, 4), (5, 1, 4), (3, NO_VALUE, 0), (5, 1, 3)]);
    assert!(s.trace.kind.contains(&K_MODP_STEP));
    // a corrupted mod-p row is caught by check_trace
    let mut s = run("x^5 - x^4 + 3");
    let i = (0..s.trace.kind.len()).find(|&i| s.trace.kind[i] == K_MODP_STEP).unwrap();
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS);
    s.trace.outs[i][0] = (s.trace.outs[i][0] + 1) % 3;
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_WRONG);
}

#[test]
fn replay_is_identical() {
    for f in ["x^5 - x^4 + 3", "x^3 + x", "(1/2)x^2 + 1/2", "x^2 - 1"] {
        let (s1, s2) = (run(f), run(f));
        assert_eq!(trace_id(&s1.arena, &s1.trace, &s1.calls), trace_id(&s2.arena, &s2.trace, &s2.calls), "{f}");
    }
}

#[test]
fn the_engine_and_the_checker_agree_at_the_degree_cap() {
    // x^n + 3x + 3 is Eisenstein at 3, square-free; the degree cap refuses one over, and the checker agrees at both
    for d in [5u32, 10, 20] {
        let c = format!("1{}", "0".repeat(d as usize - 1));
        for rat in [false, true] {
            let cap = factor_cap(d, rat);
            for n in [cap, cap + 1] {
                let f = if rat { format!("x^{n} + ({c}/7)x + 3") } else { format!("x^{n} + {c}x + 3") };
                let status = agree(&f);
                if n > cap {
                    assert_eq!(status, ERR_TOO_LARGE, "{f}");
                }
            }
        }
    }
}

#[test]
fn the_checker_against_hand_answers() {
    // proved: exact quadratics, Eisenstein, patterns
    assert_eq!(judge("x^4 + 4", &["x^2 - 2x + 2", "x^2 + 2x + 2"], &["1", "1"], "1"), V_PASS);
    assert_eq!(judge("x^4 + 1", &["x^4 + 1"], &["1"], "1"), V_PASS); // Eisenstein at 2 after x → x + 1
    assert_eq!(judge("x^3 - 2", &["x^3 - 2"], &["1"], "1"), V_PASS);
    assert_eq!(judge("x^5 - x^4 + 3", &["x^5 - x^4 + 3"], &["1"], "1"), V_PASS);
    // unproved, never wrong: a Swinnerton-Dyer polynomial, and x⁴ + 4 left whole
    assert_eq!(judge("x^4 - 10x^2 + 1", &["x^4 - 10x^2 + 1"], &["1"], "1"), V_IRRED_UNPROVED);
    assert_eq!(judge("x^4 + 4", &["x^4 + 4"], &["1"], "1"), V_IRRED_UNPROVED);
    // a factor with a rational root is wrong: a quadratic, a cubic, and a quadratic past the size cap (its
    // discriminant is a square)
    assert_eq!(judge("x^2 - 1", &["x^2 - 1"], &["1"], "1"), V_WRONG);
    assert_eq!(judge("x^3 - x", &["x^3 - x"], &["1"], "1"), V_WRONG);
    assert_eq!(judge("x^2 - 1000004x + 1000003", &["x^2 - 1000004x + 1000003"], &["1"], "1"), V_WRONG);
    // the shape: unsorted, a duplicate, a constant factor, non-primitive, lc < 0, a multiplicity 0 or forged, c off, the identity
    assert_eq!(judge("x^3 + x", &["x^2 + 1", "x"], &["1", "1"], "1"), V_WRONG);
    assert_eq!(judge("x^2 + 2x + 1", &["x + 1", "x + 1"], &["1", "1"], "1"), V_WRONG);
    assert_eq!(judge("2x^2 + 2", &["2", "x^2 + 1"], &["1", "1"], "1"), V_WRONG);
    assert_eq!(judge("2x^2 + 2", &["2x^2 + 2"], &["1"], "1"), V_WRONG);
    assert_eq!(judge("x^2 + 1", &["-x^2 - 1"], &["1"], "-1"), V_WRONG);
    assert_eq!(judge("x^2 + 1", &["x^2 + 1"], &["0"], "1"), V_WRONG);
    let big = format!("1{}", "0".repeat(30));
    assert_eq!(judge("x - 1", &["x - 1"], &[big.as_str()], "1"), V_WRONG);
    assert_eq!(judge("x^2 + 1", &["x^2 + 1"], &["1"], "2"), V_WRONG);
    assert_eq!(judge("x^2 + x + 1", &["x^2 + 1"], &["1"], "1"), V_WRONG);
    assert_eq!(judge("x^2 + 2x + 1", &["x + 1"], &["2"], "1"), V_PASS);
    assert_eq!(judge("5", &[], &[], "5"), V_PASS);
    assert_eq!(judge("5", &["x"], &["1"], "5"), V_WRONG);
}
