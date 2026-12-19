//! The expression checker: `check_expr` takes the ORIGINAL
//! expression text and the engine's result, and re-derives the value with its own tokenizer and
//! parser. It passes correct results and fails corrupted ones, integer and rational alike. Wrong
//! values here are built by hand in the arena, so a precedence bug in the engine cannot hide in
//! them.

use riftmaths::check::*;
use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::expr::parse;
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_new, NO_VALUE};
use riftmaths::value::*;

/// The engine's answer to `text` as EVAL_EXPR: the arena it lives in, its result row and status.
fn engine(text: &str) -> (Arena, u32, u8) {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let e = parse(text).expect(text);
    let ei = push_expr(&mut ar, e);
    let c = call(OP_EVAL_EXPR, [ei, NO_VALUE, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    (ar, cl.result[c], cl.status[c])
}

/// The checker's verdict on the engine's own outcome for `text`.
fn engine_verdict(text: &str) -> u8 {
    let (ar, r, s) = engine(text);
    check_expr(text, r, s, &ar)
}

/// The checker's verdict on a hand-built result for `text`, with no error.
fn planted(text: &str, build: impl FnOnce(&mut Arena) -> u32) -> u8 {
    let mut ar = arena_new();
    let v = build(&mut ar);
    check_expr(text, v, ERR_NONE, &ar)
}

fn int(ar: &mut Arena, x: i128) -> u32 {
    push_i128(ar, x)
}

fn rat(ar: &mut Arena, n: i128, d: i128) -> u32 {
    let a = push_i128(ar, n);
    let b = push_i128(ar, d);
    push_rat(ar, a, b)
}

#[test]
fn correct_engine_results_pass() {
    for text in [
        "1 + 2 * 3",
        "(1 + 2) * 3",
        "2 ^ 3 ^ 2",
        "10 - 2 - 3",
        "3 * -4 + 1",
        "-7 * 3 + 1",
        "(3 + 4) * 5 - 6",
        "6 / 3",
        "7 / 2",
        "7 / 2 * 2",
        "1 / 3 + 1 / 6",
        "-7 / 2",
        "7 / -2",
        "2 ^ 3 / 4",
        "(1 + 2) * 3 / 4",
    ] {
        assert_eq!(engine_verdict(text), V_PASS, "{text}");
    }
}

#[test]
fn correct_hand_built_results_pass_including_past_i128() {
    assert_eq!(planted("1 + 2 * 3", |a| int(a, 7)), V_PASS);
    assert_eq!(planted("2 ^ 3 ^ 2", |a| int(a, 512)), V_PASS);
    assert_eq!(planted("7 / 2", |a| rat(a, 7, 2)), V_PASS);
    assert_eq!(planted("-7 / 2", |a| rat(a, -7, 2)), V_PASS);
    assert_eq!(planted("(1 + 2) * 3 / 4", |a| rat(a, 9, 4)), V_PASS);
    // 123456789012345678901234567890123456789 * 10, beyond i128 once squared
    let mut ar = arena_new();
    let v = push_text(&mut ar, "1234567890123456789012345678901234567890").unwrap();
    assert_eq!(check_expr("123456789012345678901234567890123456789 * 10", v, ERR_NONE, &ar), V_PASS);
}

#[test]
fn an_integer_off_by_one_is_wrong() {
    assert_eq!(planted("(3 + 4) * 5 - 6", |a| int(a, 28)), V_WRONG);
    assert_eq!(planted("(3 + 4) * 5 - 6", |a| int(a, 30)), V_WRONG);
    let mut ar = arena_new();
    let v = push_text(&mut ar, "1234567890123456789012345678901234567891").unwrap();
    assert_eq!(check_expr("123456789012345678901234567890123456789 * 10", v, ERR_NONE, &ar), V_WRONG);
}

#[test]
fn a_rational_with_a_changed_numerator_is_wrong() {
    assert_eq!(planted("7 / 2", |a| rat(a, 9, 2)), V_WRONG);
    assert_eq!(planted("-7 / 2", |a| rat(a, 7, 2)), V_WRONG, "the sign is part of the value");
    assert_eq!(planted("1 / 3 + 1 / 6", |a| rat(a, 3, 2)), V_WRONG);
}

#[test]
fn a_rational_with_denominator_one_instead_of_an_integer_is_wrong() {
    assert_eq!(planted("6 / 3", |a| rat(a, 2, 1)), V_WRONG);
    assert_eq!(planted("7 / 2 * 2", |a| rat(a, 7, 1)), V_WRONG);
}

#[test]
fn an_integer_where_the_value_is_a_rational_is_wrong() {
    // the quotient of 7 / 2 is 3: returning it as the value of an arithmetic expression is the old bug
    assert_eq!(planted("7 / 2", |a| int(a, 3)), V_WRONG);
}

#[test]
fn a_rational_that_fits_i128_but_is_not_in_lowest_terms_is_wrong() {
    assert_eq!(planted("7 / 2", |a| rat(a, 14, 4)), V_WRONG);
    assert_eq!(planted("1 / 2", |a| rat(a, 2, 4)), V_WRONG);
}

#[test]
fn a_wrong_precedence_reading_is_caught_because_the_checker_parses_the_text_itself() {
    // Each planted value is what a parser that ignored precedence or associativity would produce.
    // The checker reads the text, so every one of these must fail.
    assert_eq!(planted("1 + 2 * 3", |a| int(a, 9)), V_WRONG, "left to right would give 9");
    assert_eq!(planted("2 ^ 3 ^ 2", |a| int(a, 64)), V_WRONG, "left-associative power gives 64");
    assert_eq!(planted("10 - 2 - 3", |a| int(a, 11)), V_WRONG, "right-associative minus gives 11");
    assert_eq!(planted("8 / 4 / 2", |a| int(a, 4)), V_WRONG, "8 / (4 / 2) is 4");
}

#[test]
fn a_dropped_sign_on_a_negative_literal_is_wrong() {
    assert_eq!(planted("-7 * 3 + 1", |a| int(a, 22)), V_WRONG);
    assert_eq!(planted("3 * -4 + 1", |a| int(a, 13)), V_WRONG);
}

#[test]
fn error_outcomes_are_confirmed_or_refused_as_in_check_call() {
    let mut ar = arena_new();
    assert_eq!(check_expr("5 / 0", NO_VALUE, ERR_DIV_BY_ZERO, &ar), V_ERROR_CONFIRMED);
    assert_eq!(engine_verdict("1 + 5 / 0"), V_ERROR_CONFIRMED);
    // a value claimed where the expression divides by zero is wrong
    let v = int(&mut ar, 5);
    assert_eq!(check_expr("5 / 0", v, ERR_NONE, &ar), V_WRONG);
}

// ---- gate: literals beyond i128, error paths and guards. ----

/// `k * (10^40 + 1)` as text: k * 10^40 + k, 41 digits for a single digit k.
fn beyond_i128(k: u32) -> String {
    format!("{k}{}{k}", "0".repeat(39))
}

/// 2^61 - 1 (PRIMES[0]) times 10^20: a 39-digit divisor, beyond the exact path, and a multiple of a prime.
fn prime_multiple() -> String {
    format!("2305843009213693951{}", "0".repeat(20))
}

/// The checker's verdict on a result written as text, "n" or "n/d", with no error.
fn planted_text(text: &str, result: &str) -> u8 {
    let mut ar = arena_new();
    let v = push_text(&mut ar, result).expect(result);
    check_expr(text, v, ERR_NONE, &ar)
}

#[test]
fn a_rational_beyond_i128_must_be_in_lowest_terms() {
    let n = beyond_i128(1);
    assert_eq!(planted_text(&format!("{n} / 3"), &format!("{n}/3")), V_PASS, "guard: the reduced form");
    let unreduced = format!("{}/6", beyond_i128(2));
    assert_ne!(planted_text(&format!("{n} / 3"), &unreduced), V_PASS, "2N/6 is the same value, unreduced");
}

#[test]
fn an_integer_beyond_i128_returned_as_a_rational_is_wrong() {
    let n = beyond_i128(1);
    let text = format!("({n} * 3) / 3");
    assert_eq!(planted_text(&text, &n), V_PASS, "guard: the whole value as an integer");
    assert_eq!(planted_text(&text, &format!("{n}/1")), V_WRONG, "a whole value is not a rational");
    assert_ne!(planted_text(&text, &format!("{}/3", beyond_i128(3))), V_PASS, "3N/3 is not in lowest terms");
}

#[test]
fn a_cancellation_to_zero_returned_as_a_rational_is_wrong() {
    let n = beyond_i128(1);
    let text = format!("{n} / 3 - {n} / 3");
    assert_eq!(planted_text(&text, "0"), V_PASS, "guard: the value is 0");
    assert_ne!(planted_text(&text, "0/5"), V_PASS, "0/5 is 0 but not in lowest terms");
    assert_eq!(planted_text("1 / 3 - 1 / 3", "0/5"), V_WRONG, "guard: the exact path refuses it");
}

#[test]
fn a_divisor_that_is_a_multiple_of_a_prime_still_checks_on_the_other_primes() {
    let n = beyond_i128(1);
    let d = prime_multiple();
    let text = format!("{n} / {d}");
    assert_eq!(planted_text(&text, &format!("{n}/{d}")), V_PASS, "the reduced value");
    let plus_one = format!("1{}2", "0".repeat(39));
    assert_eq!(planted_text(&text, &format!("{plus_one}/{d}")), V_WRONG, "numerator +1");
    let whole = format!("{n} / {d} * {d}");
    assert_eq!(planted_text(&whole, &n), V_PASS, "the whole value as an integer");
    assert_eq!(planted_text(&whole, &plus_one), V_WRONG, "the whole value +1");
}

#[test]
fn values_that_are_easy_to_misread_pass_through_the_engine() {
    for (text, want) in [("2 ^ 3 ^ 2", "512"), ("2 ^ (1 + 1)", "4"), ("-2 ^ 2", "4"), ("7 - -3", "10"), ("1 - 2 - 3", "-4")] {
        let s = riftmaths::run::solve(OP_EVAL_EXPR, text, "", &DEFAULT_LIMITS);
        assert_eq!(riftmaths::run::verdict(&s), V_PASS, "{text}");
        assert_eq!(riftmaths::run::answer_text(&s), want, "{text}");
    }
}

#[test]
fn engine_error_outcomes_are_confirmed_by_the_checker() {
    for (text, code) in [
        ("1 / 2 / 0", ERR_DIV_BY_ZERO),
        ("1 / (1 / 2 - 1 / 2)", ERR_DIV_BY_ZERO),
        ("(7 / 2) ^ 2", ERR_BAD_ARG),
        ("2 ^ (7 / 2)", ERR_BAD_ARG),
        ("2 ^ -1", ERR_BAD_ARG),
    ] {
        let s = riftmaths::run::solve(OP_EVAL_EXPR, text, "", &DEFAULT_LIMITS);
        assert_eq!(s.calls.status[0], code, "{text}");
        assert_eq!(riftmaths::run::verdict(&s), V_ERROR_CONFIRMED, "{text}");
    }
}

#[test]
fn text_the_grammar_does_not_read_is_unchecked() {
    let mut ar = arena_new();
    let v = push_i128(&mut ar, 3);
    for text in ["", "   ", "1 +", "(1 + 2", "1 ? 2", "1 2", "+1"] {
        assert_eq!(check_expr(text, v, ERR_NONE, &ar), V_ERROR_UNCHECKED, "{text:?}");
    }
    assert_eq!(check_expr("1 + 2", v, ERR_TOO_LARGE, &ar), V_ERROR_UNCHECKED, "TooLarge is never checked");
}

#[test]
fn parentheses_past_the_checker_depth_are_unchecked_and_shallow_ones_are_checked() {
    let mut ar = arena_new();
    let v = push_i128(&mut ar, 1);
    let deep = format!("{}1{}", "(".repeat(300), ")".repeat(300));
    assert_eq!(check_expr(&deep, v, ERR_NONE, &ar), V_ERROR_UNCHECKED);
    let shallow = format!("{}1{}", "(".repeat(20), ")".repeat(20));
    assert_eq!(check_expr(&shallow, v, ERR_NONE, &ar), V_PASS);
}


// ---- multi-limb gcd: a rational beyond i128 must be in lowest terms, whatever the common factor. ----

/// Decimal text of `a * b` for decimal strings `a` and `b`, by schoolbook multiplication. The planted
/// values are built here, not by the engine under test.
fn dec_mul(a: &str, b: &str) -> String {
    let digits = |s: &str| -> Vec<u32> { s.bytes().rev().map(|c| u32::from(c - b'0')).collect() };
    let (x, y) = (digits(a), digits(b));
    let mut acc = vec![0u32; x.len() + y.len() + 1];
    for (i, &dx) in x.iter().enumerate() {
        let mut carry = 0;
        for (j, &dy) in y.iter().enumerate() {
            let t = acc[i + j] + dx * dy + carry;
            acc[i + j] = t % 10;
            carry = t / 10;
        }
        let mut k = i + y.len();
        while carry > 0 {
            let t = acc[k] + carry;
            acc[k] = t % 10;
            carry = t / 10;
            k += 1;
        }
    }
    while acc.len() > 1 && acc[acc.len() - 1] == 0 {
        acc.pop();
    }
    acc.iter().rev().map(|&d| char::from(b'0' + d as u8)).collect()
}

/// 2^e in decimal.
fn pow2(e: u32) -> String {
    (0..e).fold(String::from("1"), |p, _| dec_mul(&p, "2"))
}

/// u = 10^40 + 1, beyond i128.
fn u_text() -> String {
    format!("1{}1", "0".repeat(39))
}

/// v = 10^40 - 1, beyond i128. Coprime to u: both are odd and their difference is 2.
fn v_text() -> String {
    "9".repeat(40)
}

/// `U / V` has the true value u/v. The planted (g*u)/(g*v) is the same value, not in lowest terms.
fn unreduced_common_factor_is_not_a_pass(g: &str) {
    let (u, v) = (u_text(), v_text());
    let text = format!("{u} / {v}");
    assert_eq!(planted_text(&text, &format!("{u}/{v}")), V_PASS, "guard: the reduced value");
    let unreduced = format!("{}/{}", dec_mul(g, &u), dec_mul(g, &v));
    assert_ne!(planted_text(&text, &unreduced), V_PASS, "g = {g}: the same value, not in lowest terms");
}

#[test]
fn an_odd_common_factor_near_ten_to_the_forty_is_caught() {
    unreduced_common_factor_is_not_a_pass(&format!("1{}7", "0".repeat(39))); // 10^40 + 7, odd
}

#[test]
fn a_common_factor_of_two_to_the_seventy_is_caught() {
    unreduced_common_factor_is_not_a_pass(&pow2(70));
}

#[test]
fn a_common_factor_with_a_trailing_zero_limb_is_caught() {
    // 2^37 * 10^25 = 2^62 * 5^25: the low base-2^32 limb of the factor is zero
    unreduced_common_factor_is_not_a_pass(&dec_mul(&pow2(37), &format!("1{}", "0".repeat(25))));
}

#[test]
fn a_value_that_divides_the_common_factor_is_caught_against_the_integer() {
    // (g*u)/g is the integer u, written unreduced as a rational: it must not pass as u
    let u = u_text();
    assert_eq!(planted_text(&u, &u), V_PASS, "guard: the integer u");
    for g in [pow2(70), format!("1{}7", "0".repeat(39))] {
        let unreduced = format!("{}/{g}", dec_mul(&g, &u));
        assert_ne!(planted_text(&u, &unreduced), V_PASS, "g = {g}");
    }
}
