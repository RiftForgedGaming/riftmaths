//! The exact unit factors, the traced LEN_TO_MM and MM_TO_UNIT tools (trace kind K_UNIT), the exact 1 lb/ft figure,
//! and the q128 rational that the checker path and the display use. Every expected constant was worked by hand first;
//! the comment beside it is that arithmetic.
use std::cmp::Ordering;

use riftmaths::engine::DEFAULT_LIMITS;
use riftmaths::q128::{self, Q};
use riftmaths::tools::{OP_RAT_DIV, OP_RAT_MUL};
use riftmaths::trace::{calls_new, trace_new, Calls, Trace, K_UNIT};
use riftmaths::units::{len_to_mm, mm_to_unit, to_q, unit_factor, UNIT_NAMES, U_CM, U_FT, U_IN, U_M, U_MM};
use riftmaths::value::{arena_new, push_text, Arena};

// ------------------------------------------------------------------ helpers

fn kit() -> (Arena, Trace, Calls) {
    (arena_new(), trace_new(), calls_new())
}

/// Arena index of a literal that `push_text` accepts ("1524", "-7", "5/2").
fn lit(a: &mut Arena, s: &str) -> u32 {
    push_text(a, s).expect("literal accepted by push_text")
}

/// An arena value read back as Q (every value in these tests fits i128).
fn back(a: &Arena, v: u32) -> Q {
    to_q(a, v).expect("value fits i128")
}

/// A typed length turned into exact mm by the traced tool.
fn mm_of(text: &str, unit: u8) -> Q {
    let (mut a, mut t, mut c) = kit();
    let v = lit(&mut a, text);
    let r = len_to_mm(&mut a, &mut t, &mut c, v, unit, &DEFAULT_LIMITS).expect("known unit");
    back(&a, r)
}

/// Row indices of one step kind.
fn rows_of(t: &Trace, kind: u16) -> Vec<usize> {
    (0..t.kind.len()).filter(|&i| t.kind[i] == kind).collect()
}

/// Splitmix64 (Steele, Lea and Flood), our own copy: the test takes no dependency on the crate's RNG.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

/// Denominator positive and the fraction reduced (gcd(|num|, den) = 1; zero is 0/1).
fn assert_reduced(x: Q) {
    assert!(x.den > 0, "{x:?}");
    assert_eq!(gcd(x.num.abs(), x.den), 1, "{x:?}");
}

// ------------------------------------------------------------------ factor table

#[test]
fn factor_table_is_exact() {
    // mm 1; cm 10; m 1000; in 127/5 (25.4 mm exactly); ft 1524/5 (304.8 mm exactly)
    assert_eq!(unit_factor(U_MM), Some((1, 1)));
    assert_eq!(unit_factor(U_CM), Some((10, 1)));
    assert_eq!(unit_factor(U_M), Some((1000, 1)));
    assert_eq!(unit_factor(U_IN), Some((127, 5)));
    assert_eq!(unit_factor(U_FT), Some((1524, 5)));
    assert_eq!(unit_factor(5), None);
    assert_eq!(UNIT_NAMES, ["mm", "cm", "m", "in", "ft"]);
}

#[test]
fn k_unit_is_kind_30() {
    assert_eq!(K_UNIT, 30);
}

#[test]
fn five_feet_is_1524_mm() {
    // 5 x 1524/5 = 1524
    assert_eq!(mm_of("5", U_FT), q128::q(1524, 1));
}

#[test]
fn five_feet_six_inches_is_8382_over_5_mm() {
    // 5 ft = 7620/5 mm, 6 in = 762/5 mm; sum 8382/5 mm (1676.4 mm). Also 66 in = 66 x 127/5 = 8382/5.
    let sum = q128::add(mm_of("5", U_FT), mm_of("6", U_IN));
    assert_eq!(sum, q128::q(8382, 5));
    assert_eq!(mm_of("66", U_IN), q128::q(8382, 5));
}

#[test]
fn one_eighth_inch_is_127_over_40_mm() {
    // 1/8 x 127/5 = 127/40 (3.175 mm)
    assert_eq!(mm_of("1/8", U_IN), q128::q(127, 40));
}

#[test]
fn one_sixteenth_inch_is_127_over_80_mm() {
    // 1/16 x 127/5 = 127/80 (1.5875 mm)
    assert_eq!(mm_of("1/16", U_IN), q128::q(127, 80));
}

#[test]
fn metres_and_centimetres_are_exact() {
    assert_eq!(mm_of("1", U_M), q128::qi(1000));
    // 2.5 cm, written 5/2 because push_text has no decimal point: 5/2 x 10 = 25
    assert_eq!(mm_of("5/2", U_CM), q128::qi(25));
}

#[test]
fn pound_per_foot_in_kilograms_per_metre_is_held_exactly() {
    // 0.45359237 kg per lb (exact). One foot is 1524/5 mm = 0.3048 m, so
    // lb/ft -> kg/m = (45359237/10^8) x 1000 / (1524/5) = 45359237 x 5000 / (10^8 x 1524).
    // gcd(45359237 x 5000, 10^8 x 1524) = 5000, so the reduced value is 45359237/30480000.
    let kg_per_lb = q128::q(45359237, 100_000_000);
    let per_metre = q128::div(q128::mul(kg_per_lb, q128::qi(1000)), q128::q(1524, 5)).expect("divisor nonzero");
    assert_eq!(per_metre, q128::q(45359237, 30480000));
    // 1.48816394 <= x < 1.48816395, cross-multiplied (both denominators positive)
    let (n, d) = (per_metre.num, per_metre.den);
    assert!(n * 100_000_000 >= 148_816_394 * d, "lower bound");
    assert!(n * 100_000_000 < 148_816_395 * d, "upper bound");
}

#[test]
fn mm_to_unit_converts_back_for_display() {
    let (mut a, mut t, mut c) = kit();
    let v = lit(&mut a, "1524");
    let r = mm_to_unit(&mut a, &mut t, &mut c, v, U_FT, &DEFAULT_LIMITS).expect("known unit");
    // 1524 / (1524/5) = 5
    assert_eq!(back(&a, r), q128::qi(5));

    let (mut a, mut t, mut c) = kit();
    let v = lit(&mut a, "60579/40");
    let r = mm_to_unit(&mut a, &mut t, &mut c, v, U_IN, &DEFAULT_LIMITS).expect("known unit");
    // 60579/40 x 5/127 = 477 x 5/40 = 477/8 (59.625 in); 60579 = 127 x 477
    assert_eq!(back(&a, r), q128::q(477, 8));
}

// ------------------------------------------------------------------ traced rows (K_UNIT)

#[test]
fn len_to_mm_records_one_k_unit_step_and_a_rat_mul_call() {
    let (mut a, mut t, mut c) = kit();
    let v = lit(&mut a, "1/8");
    let r = len_to_mm(&mut a, &mut t, &mut c, v, U_IN, &DEFAULT_LIMITS).expect("known unit");
    let rows = rows_of(&t, K_UNIT);
    assert_eq!(rows.len(), 1, "one K_UNIT step per conversion");
    let i = rows[0];
    assert_eq!(t.ins[i][0], v, "ins[0] is the typed value");
    assert_eq!(back(&a, t.ins[i][1]), q128::q(127, 5), "ins[1] is the factor 127/5");
    assert_eq!(t.ins[i][2], U_IN as u32, "ins[2] is the unit");
    assert_eq!(t.outs[i][0], r, "outs[0] is the result");
    assert!(c.opcode.contains(&OP_RAT_MUL), "the product goes through engine RAT_MUL");
}

#[test]
fn mm_to_unit_records_one_k_unit_step_and_a_rat_div_call() {
    let (mut a, mut t, mut c) = kit();
    let v = lit(&mut a, "1524");
    let r = mm_to_unit(&mut a, &mut t, &mut c, v, U_FT, &DEFAULT_LIMITS).expect("known unit");
    let rows = rows_of(&t, K_UNIT);
    assert_eq!(rows.len(), 1, "one K_UNIT step per conversion");
    let i = rows[0];
    assert_eq!(t.ins[i][0], v);
    assert_eq!(t.ins[i][2], U_FT as u32);
    assert_eq!(t.outs[i][0], r);
    assert!(c.opcode.contains(&OP_RAT_DIV), "the quotient goes through engine RAT_DIV");
}

// ------------------------------------------------------------------ edge cases

#[test]
fn zero_length_is_zero_mm() {
    // 0 x 1524/5 = 0
    assert_eq!(mm_of("0", U_FT), q128::q(0, 1));
    assert_eq!(mm_of("0", U_MM), q128::q(0, 1));
}

#[test]
fn unknown_unit_code_is_refused() {
    let (mut a, mut t, mut c) = kit();
    let v = lit(&mut a, "1");
    assert!(len_to_mm(&mut a, &mut t, &mut c, v, 5, &DEFAULT_LIMITS).is_err());
    assert!(mm_to_unit(&mut a, &mut t, &mut c, v, 200, &DEFAULT_LIMITS).is_err());
}

#[test]
fn to_q_reads_integers_and_rationals_back_reduced() {
    let mut a = arena_new();
    let i = lit(&mut a, "-120");
    let r = lit(&mut a, "6/4");
    assert_eq!(to_q(&a, i), Some(q128::qi(-120)));
    assert_eq!(to_q(&a, r), Some(q128::q(3, 2)));
}

#[test]
fn to_q_refuses_values_beyond_i128() {
    // 10^40 has 41 digits; i128 holds about 1.7 x 10^38
    let mut a = arena_new();
    let big = format!("1{}", "0".repeat(40));
    let v = lit(&mut a, &big);
    assert_eq!(to_q(&a, v), None);
}

// ------------------------------------------------------------------ q128 (checker path and display)

#[test]
fn q_normalises_sign_and_reduces() {
    assert_eq!(q128::q(2, 4), q128::q(1, 2));
    assert_eq!(q128::q(-2, -4), q128::q(1, 2));
    assert_eq!(q128::q(2, -4), q128::q(-1, 2));
    assert_eq!(q128::q(0, -5), q128::q(0, 1));
    assert_reduced(q128::q(2, -4));
    assert_reduced(q128::q(0, -5));
}

#[test]
#[should_panic]
fn q_panics_on_zero_denominator() {
    let _ = q128::q(1, 0);
}

#[test]
fn arithmetic_on_hand_values() {
    assert_eq!(q128::add(q128::q(1, 2), q128::q(1, 3)), q128::q(5, 6));
    assert_eq!(q128::sub(q128::q(1, 2), q128::q(1, 2)), q128::q(0, 1));
    assert_eq!(q128::mul(q128::q(-2, 3), q128::q(3, 4)), q128::q(-1, 2));
    // (1/2) / (-1/4) = -2
    assert_eq!(q128::div(q128::q(1, 2), q128::q(-1, 4)), Some(q128::qi(-2)));
}

#[test]
fn div_by_zero_is_none() {
    assert_eq!(q128::div(q128::q(1, 2), q128::qi(0)), None);
}

#[test]
fn cmp_orders_signs_and_fractions() {
    assert_eq!(q128::cmp(q128::q(-1, 2), q128::q(1, 3)), Ordering::Less);
    assert_eq!(q128::cmp(q128::q(2, 4), q128::q(1, 2)), Ordering::Equal);
    assert_eq!(q128::cmp(q128::q(3, 2), q128::q(1, 2)), Ordering::Greater);
}

#[test]
fn floor_is_mathematical_including_negatives() {
    assert_eq!(q128::floor(q128::q(7, 2)), 3);
    assert_eq!(q128::floor(q128::q(-7, 2)), -4);
    assert_eq!(q128::floor(q128::q(-1, 3)), -1);
    assert_eq!(q128::floor(q128::qi(-4)), -4);
    assert_eq!(q128::floor(q128::q(0, 1)), 0);
}

#[test]
fn ceil_div_rounds_up() {
    assert_eq!(q128::ceil_div(7, 2), 4);
    assert_eq!(q128::ceil_div(6, 3), 2);
    assert_eq!(q128::ceil_div(0, 5), 0);
    assert_eq!(q128::ceil_div(1, 5), 1);
}

#[test]
fn parse_accepts_what_push_text_accepts() {
    assert_eq!(q128::parse("123"), Some(q128::qi(123)));
    assert_eq!(q128::parse("-7"), Some(q128::qi(-7)));
    assert_eq!(q128::parse("5/10"), Some(q128::q(1, 2)));
    assert_eq!(q128::parse("-3/4"), Some(q128::q(-3, 4)));
    // push_text refuses these, so parse must too: zero or signed denominator, two slashes, decimals, junk
    for bad in ["1/0", "1/-2", "1/2/3", "", "-", "x", "1.5"] {
        assert_eq!(q128::parse(bad), None, "{bad:?}");
    }
}

#[test]
fn text_is_integer_or_fraction() {
    assert_eq!(q128::text(q128::q(-1, 2)), "-1/2");
    assert_eq!(q128::text(q128::qi(5)), "5");
    assert_eq!(q128::text(q128::q(-6, 3)), "-2");
    assert_eq!(q128::text(q128::q(0, 7)), "0");
}

#[test]
#[should_panic]
fn overflow_panics_instead_of_wrapping() {
    // i128::MAX x 2 does not fit: checked ops panic with a message
    let _ = q128::mul(q128::qi(i128::MAX), q128::qi(2));
}

#[test]
fn checked_ops_return_none_on_overflow_and_never_panic() {
    let big = q128::qi(i128::MAX);
    assert_eq!(q128::checked_mul(big, q128::qi(2)), None);
    assert_eq!(q128::checked_add(big, q128::qi(1)), None);
    assert_eq!(q128::checked_sub(q128::qi(i128::MIN), q128::qi(1)), None);
    assert_eq!(q128::checked_cmp(big, q128::q(1, 3)), None, "MAX x 3 overflows the cross product");
    // two denominators near 1e20 multiply to about 1e40, past i128
    let d1 = q128::q(1, 99_999_999_999_999_999_989);
    let d2 = q128::q(1, 99_999_999_999_999_999_977);
    assert_eq!(q128::checked_mul(d1, d2), None, "the product of the denominators is about 1e40");
    let e = q128::q(7, 99_999_999_999_999_999_989);
    assert_eq!(q128::checked_cmp(e, e), Some(Ordering::Equal));
    assert_eq!(q128::checked_div(q128::qi(1), q128::qi(0)), None, "zero divisor");
    // in range, the checked forms agree with the panicking ones
    assert_eq!(q128::checked_add(q128::q(1, 2), q128::q(1, 3)), Some(q128::add(q128::q(1, 2), q128::q(1, 3))));
    assert_eq!(q128::checked_div(q128::q(1, 2), q128::q(-1, 4)), Some(q128::qi(-2)));
}

fn draw(s: &mut u64) -> Q {
    let n = (splitmix64(s) % 2001) as i128 - 1000;
    let d = (splitmix64(s) % 999) as i128 + 1;
    q128::q(n, d)
}

#[test]
fn seeded_operations_keep_the_invariant() {
    let mut s = 7u64;
    for _ in 0..2_000 {
        let a = draw(&mut s);
        let b = draw(&mut s);
        let sum = q128::add(a, b);
        let prod = q128::mul(a, b);
        let diff = q128::sub(a, b);
        assert_reduced(sum);
        assert_reduced(prod);
        assert_reduced(diff);
        assert_eq!(q128::sub(sum, b), a, "{a:?} {b:?}");
        if b.num != 0 {
            let quo = q128::div(prod, b).expect("divisor nonzero");
            assert_reduced(quo);
            assert_eq!(quo, a, "{a:?} {b:?}");
        }
    }
}
