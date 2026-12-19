//! Values: sign plus base-10 digits, least significant first, normalised; rationals are
//! (numerator, denominator > 0) pairs of integer rows in the same arena.

use riftmaths::value::*;

#[test]
fn i128_round_trip() {
    let xs: [i128; 12] = [0, 1, -1, 9, 10, -10, 100, -12345, 98_765_432_101_234, i128::MAX, i128::MIN, i128::MIN + 1];
    let mut a = arena_new();
    for &x in &xs {
        let v = push_i128(&mut a, x);
        assert_eq!(to_i128(&a, v), Some(x), "{x}");
        assert_eq!(value_text(&a, v), x.to_string());
    }
}

#[test]
fn digits_are_least_significant_first() {
    let mut a = arena_new();
    let v = push_i128(&mut a, -4071);
    assert_eq!(digits_of(&a, v), &[1, 7, 0, 4]);
    assert_eq!(sign_of(&a, v), -1);
    assert_eq!(a.kind[v as usize], KIND_INT);
}

#[test]
fn normalisation_strips_high_zeros_and_zero_has_sign_0() {
    let mut a = arena_new();
    let v = push_int(&mut a, 1, &[3, 0, 0]);
    assert_eq!(digits_of(&a, v), &[3]);
    let z = push_int(&mut a, -1, &[0, 0]);
    assert_eq!(digits_of(&a, z), &[] as &[u8]);
    assert_eq!(sign_of(&a, z), 0);
    assert_eq!(value_text(&a, z), "0");
    let z2 = push_int(&mut a, 1, &[]);
    assert_eq!(sign_of(&a, z2), 0);
}

#[test]
fn parse_integers_and_fractions() {
    let mut a = arena_new();
    let v = push_text(&mut a, "-000120").unwrap();
    assert_eq!(value_text(&a, v), "-120");
    let z = push_text(&mut a, "-0").unwrap();
    assert_eq!(sign_of(&a, z), 0);
    let r = push_text(&mut a, "-3/4").unwrap();
    assert_eq!(a.kind[r as usize], KIND_RAT);
    assert_eq!(value_text(&a, r), "-3/4");
    let (n, d) = rat_parts(&a, r);
    assert_eq!((to_i128(&a, n), to_i128(&a, d)), (Some(-3), Some(4)));
    let big = "123456789012345678901234567890123456789012345678901234567890";
    let b = push_text(&mut a, big).unwrap();
    assert_eq!(value_text(&a, b), big);
    assert_eq!(to_i128(&a, b), None);
}

#[test]
fn parse_rejects_malformed_text() {
    let mut a = arena_new();
    for s in ["", "-", "+", "1a", "1.5", "3/0", "3/-4", "3/", "/4", "1/2/3", " 1", "--1"] {
        assert_eq!(push_text(&mut a, s), None, "{s:?}");
    }
}
