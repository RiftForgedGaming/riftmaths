//! Rational opcodes: results always reduced with a positive denominator; an integer
//! argument is promoted to n/1; checked against i128 fractions on seeded operands.

use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::gen::splitmix64;
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_new, NO_VALUE};
use riftmaths::value::*;

fn run(op: u16, a: &str, b: &str) -> (u8, String) {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_text(&mut ar, a).unwrap();
    let y = push_text(&mut ar, b).unwrap();
    let c = call(op, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    let r = cl.result[c];
    (cl.status[c], if r == NO_VALUE { String::from("-") } else { value_text(&ar, r) })
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    x
}

/// Reduced text of n/d (d != 0), denominator positive.
fn frac(n: i128, d: i128) -> String {
    let g = gcd(n, d);
    let (mut n, mut d) = (n / g, d / g);
    if d < 0 {
        n = -n;
        d = -d;
    }
    format!("{n}/{d}")
}

#[test]
fn hand_cases() {
    assert_eq!(run(OP_RAT_ADD, "1/2", "1/3"), (ERR_NONE, "5/6".into()));
    assert_eq!(run(OP_RAT_SUB, "1/2", "1/2"), (ERR_NONE, "0/1".into()));
    assert_eq!(run(OP_RAT_MUL, "-2/3", "3/4"), (ERR_NONE, "-1/2".into()));
    assert_eq!(run(OP_RAT_DIV, "1/2", "-1/4"), (ERR_NONE, "-2/1".into()));
    assert_eq!(run(OP_RAT_REDUCE, "6", "-8"), (ERR_NONE, "-3/4".into()));
    assert_eq!(run(OP_RAT_REDUCE, "0", "-5"), (ERR_NONE, "0/1".into()));
    assert_eq!(run(OP_RAT_REDUCE, "-7", "1"), (ERR_NONE, "-7/1".into()));
}

#[test]
fn integers_are_promoted_to_fractions() {
    assert_eq!(run(OP_RAT_ADD, "2", "1/2"), (ERR_NONE, "5/2".into()));
    assert_eq!(run(OP_RAT_DIV, "3", "6"), (ERR_NONE, "1/2".into()));
    assert_eq!(run(OP_RAT_MUL, "4", "-3"), (ERR_NONE, "-12/1".into()));
}

#[test]
fn unreduced_inputs_still_give_reduced_results() {
    assert_eq!(run(OP_RAT_ADD, "2/4", "3/6"), (ERR_NONE, "1/1".into()));
    assert_eq!(run(OP_RAT_MUL, "10/4", "6/15"), (ERR_NONE, "1/1".into()));
}

#[test]
fn random_fractions_match_i128() {
    let mut s = 11u64;
    let draw = |s: &mut u64, max: u64, nonzero: bool| -> i128 {
        loop {
            let x = (splitmix64(s) % max) as i128;
            let x = if splitmix64(s) % 2 == 0 { -x } else { x };
            if !nonzero || x != 0 {
                return x;
            }
        }
    };
    for _ in 0..300 {
        let (a, b) = (draw(&mut s, 100_000, false), draw(&mut s, 100_000, true).abs());
        let (c, d) = (draw(&mut s, 100_000, true), draw(&mut s, 100_000, true).abs());
        let (p, q) = (format!("{a}/{b}"), format!("{c}/{d}"));
        assert_eq!(run(OP_RAT_ADD, &p, &q), (ERR_NONE, frac(a * d + c * b, b * d)), "{p} + {q}");
        assert_eq!(run(OP_RAT_SUB, &p, &q), (ERR_NONE, frac(a * d - c * b, b * d)), "{p} - {q}");
        assert_eq!(run(OP_RAT_MUL, &p, &q), (ERR_NONE, frac(a * c, b * d)), "{p} * {q}");
        assert_eq!(run(OP_RAT_DIV, &p, &q), (ERR_NONE, frac(a * d, b * c)), "{p} / {q}");
        assert_eq!(run(OP_RAT_REDUCE, &a.to_string(), &c.to_string()), (ERR_NONE, frac(a, c)), "{a} over {c}");
    }
}
