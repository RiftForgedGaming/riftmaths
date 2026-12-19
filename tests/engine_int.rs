//! Integer opcodes: each against i128 on seeded random operands and
//! against hand-written large cases; Euclidean DIVMOD signs; extended GCD.

use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::gen::splitmix64;
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_new, NO_VALUE};
use riftmaths::value::*;

/// Runs one call on two integers; returns (status, result, aux) as i128 where they fit.
fn run(op: u16, a: i128, b: i128) -> (u8, Option<i128>, [Option<i128>; 4]) {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_i128(&mut ar, a);
    let y = push_i128(&mut ar, b);
    let c = call(op, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    let get = |v: u32| if v == NO_VALUE { None } else { to_i128(&ar, v) };
    let aux = cl.aux[c];
    (cl.status[c], get(cl.result[c]), [get(aux[0]), get(aux[1]), get(aux[2]), get(aux[3])])
}

/// Runs one call on two decimal texts; returns (status, result text, aux texts).
fn run_text(op: u16, a: &str, b: &str) -> (u8, String, Vec<String>) {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_text(&mut ar, a).unwrap();
    let y = push_text(&mut ar, b).unwrap();
    let c = call(op, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    let text = |v: u32| if v == NO_VALUE { String::from("-") } else { value_text(&ar, v) };
    (cl.status[c], text(cl.result[c]), cl.aux[c].iter().map(|&v| text(v)).collect())
}

/// Seeded operand with 1..=max_digits digits, either sign.
fn operand(state: &mut u64, max_digits: u32) -> i128 {
    let len = 1 + (splitmix64(state) % max_digits as u64) as u32;
    let mut x: i128 = 0;
    for _ in 0..len {
        x = x * 10 + (splitmix64(state) % 10) as i128;
    }
    if splitmix64(state) % 2 == 0 { -x } else { x }
}

fn gcd_ref(a: i128, b: i128) -> i128 {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    x
}

#[test]
fn add_sub_mul_match_i128_on_random_operands() {
    let mut s = 1u64;
    for _ in 0..600 {
        let a = operand(&mut s, 15);
        let b = operand(&mut s, 15);
        assert_eq!(run(OP_ADD, a, b), (ERR_NONE, Some(a + b), [None; 4]), "{a} + {b}");
        assert_eq!(run(OP_SUB, a, b), (ERR_NONE, Some(a - b), [None; 4]), "{a} - {b}");
        assert_eq!(run(OP_MUL, a, b), (ERR_NONE, Some(a * b), [None; 4]), "{a} * {b}");
    }
}

#[test]
fn add_sub_mul_with_zero_and_equal_sizes() {
    for (a, b) in [(0, 0), (0, 7), (7, 0), (-7, 0), (0, -7), (7, -7), (-7, 7), (123, -123), (10, -1), (-1000, 1)] {
        assert_eq!(run(OP_ADD, a, b).1, Some(a + b), "{a} + {b}");
        assert_eq!(run(OP_SUB, a, b).1, Some(a - b), "{a} - {b}");
        assert_eq!(run(OP_MUL, a, b).1, Some(a * b), "{a} * {b}");
    }
}

#[test]
fn divmod_is_euclidean_on_random_operands() {
    let mut s = 2u64;
    for _ in 0..400 {
        let a = operand(&mut s, 18);
        let mut b = operand(&mut s, 9);
        if b == 0 {
            b = 3;
        }
        let want = (ERR_NONE, Some(a.div_euclid(b)), [Some(a.rem_euclid(b)), None, None, None]);
        assert_eq!(run(OP_DIVMOD, a, b), want, "{a} divmod {b}");
    }
}

#[test]
fn divmod_signs() {
    // a = q * b + r with 0 <= r < |b|
    let cases: [(i128, i128, i128, i128); 9] = [
        (7, 2, 3, 1),
        (-7, 2, -4, 1),
        (7, -2, -3, 1),
        (-7, -2, 4, 1),
        (-6, 3, -2, 0),
        (6, -3, -2, 0),
        (0, 5, 0, 0),
        (3, 7, 0, 3),
        (-3, 7, -1, 4),
    ];
    for (a, b, q, r) in cases {
        assert_eq!(run(OP_DIVMOD, a, b), (ERR_NONE, Some(q), [Some(r), None, None, None]), "{a} divmod {b}");
    }
}

#[test]
fn gcd_returns_cofactors_and_bezout_coefficients() {
    let mut s = 3u64;
    let mut cases: Vec<(i128, i128)> = vec![(12, 18), (-12, 18), (12, -18), (0, 5), (5, 0), (0, -5), (-5, 0), (1, 1), (17, 5), (1071, 462)];
    for _ in 0..300 {
        cases.push((operand(&mut s, 12), operand(&mut s, 12)));
    }
    for (a, b) in cases {
        if a == 0 && b == 0 {
            continue;
        }
        let (st, g, aux) = run(OP_GCD, a, b);
        let g = g.unwrap();
        let [x, y, bs, bt] = aux.map(|v| v.unwrap());
        assert_eq!(st, ERR_NONE);
        assert_eq!(g, gcd_ref(a, b), "gcd({a}, {b})");
        assert_eq!((g * x, g * y), (a, b), "cofactors of gcd({a}, {b})");
        assert_eq!(bs * x + bt * y, 1, "Bezout for gcd({a}, {b})");
        assert_eq!(bs * a + bt * b, g, "Bezout for gcd({a}, {b})");
    }
}

#[test]
fn gcd_of_zero_and_zero_is_zero() {
    assert_eq!(run(OP_GCD, 0, 0), (ERR_NONE, Some(0), [Some(0); 4]));
}

#[test]
fn pow_matches_i128() {
    let mut s = 4u64;
    for _ in 0..300 {
        let a = operand(&mut s, 2);
        let e = (splitmix64(&mut s) % 16) as u32;
        assert_eq!(run(OP_POW, a, e as i128), (ERR_NONE, Some(a.pow(e)), [None; 4]), "{a} ^ {e}");
    }
    assert_eq!(run(OP_POW, 0, 0).1, Some(1), "0^0 = 1 by convention");
    assert_eq!(run(OP_POW, -1, 7).1, Some(-1));
    assert_eq!(run(OP_POW, -1, 8).1, Some(1));
}

#[test]
fn hand_written_large_cases() {
    let (st, s, _) = run_text(OP_ADD, "99999999999999999999", "1");
    assert_eq!((st, s.as_str()), (ERR_NONE, "100000000000000000000"));
    let (_, d, _) = run_text(OP_SUB, "100000000000000000000", "1");
    assert_eq!(d, "99999999999999999999");
    let (_, p, _) = run_text(OP_MUL, "123456789012345678901234567890", "987654321098765432109876543210");
    assert_eq!(p, "121932631137021795226185032733622923332237463801111263526900");
    let (_, q, aux) = run_text(OP_DIVMOD, "-123456789012345678901234567890", "987654321");
    assert_eq!((q.as_str(), aux[0].as_str()), ("-124999998873437499902", "412808652"));
    let (_, p2, _) = run_text(OP_POW, "2", "100");
    assert_eq!(p2, "1267650600228229401496703205376");
    let (_, p3, _) = run_text(OP_POW, "-3", "51");
    assert_eq!(p3, "-2153693963075557766310747");
    let (_, g, _) = run_text(OP_GCD, "1071000000000000462", "462000000000021");
    assert_eq!(g, "21");
}
