//! Polynomial problems as text, and the independent check that they were read rightly.

use riftmaths::check::*;
use riftmaths::poly::{run_text, PolyRun};
use riftmaths::run::limits_for;
use riftmaths::tools::*;
use riftmaths::value::value_text;

fn run(text: &str) -> PolyRun {
    run_text(text, &limits_for(OP_POLY_ADD)).unwrap_or_else(|e| panic!("{text}: {e}"))
}

/// The answer and its side results, after every check has passed.
fn answer(text: &str) -> Vec<String> {
    let r = run(text);
    assert_eq!(check_poly_text(text, &r), V_PASS, "reading of {text}");
    assert_eq!(r.status, ERR_NONE, "{text}");
    assert!(matches!(check_trace(&r.arena, &r.trace, &r.calls), V_PASS | V_DIVISOR_CHECKED), "trace of {text}");
    let mut out = vec![value_text(&r.arena, r.value)];
    if let Some(aux) = r.calls.aux.last() {
        out.extend(aux.iter().filter(|&&x| x != u32::MAX).map(|&x| value_text(&r.arena, x)));
    }
    out
}

#[test]
fn expressions_are_expanded() {
    for (text, want, calls) in [
        ("x^2 - 3x + 1", "x^2 - 3x + 1", 0),
        ("0", "0", 0),
        ("(1/2)x^3 - x", "(1/2)x^3 - x", 0),
        ("(x-1)(x+2)^2", "x^3 + 3x^2 - 4", 2),
        ("2x + x", "3x", 1),
        ("-x^2", "-x^2", 0),
        ("-(x+1)^2", "-x^2 - 2x - 1", 2),
        ("x^2(x+1)", "x^3 + x^2", 1),
        ("2 (x + 1) * x", "2x^2 + 2x", 2),
        ("(x+1)/4", "(1/4)x + 1/4", 1),
        ("(x+1)/1", "x + 1", 1),
        ("x/2 - x", "(-1/2)x", 2),
        ("(1/2)x^2(x+1)", "(1/2)x^3 + (1/2)x^2", 1),
        ("(1/2)(x+1)", "(1/2)x + 1/2", 1),
        ("3 - (x - (x - 1))", "2", 2),
        ("0*(x+1)", "0", 1),
        ("(x+1)^2 - (x-1)^2", "4x", 3),
    ] {
        let want = want.replace("(-1/2)x", "-(1/2)x");
        assert_eq!(answer(text)[0], want, "{text}");
        assert_eq!(run(text).calls.opcode.len(), calls, "calls of {text}");
    }
    // C(64, 2) = 2016
    assert!(answer("(x+1)^64")[0].starts_with("x^64 + 64x^63 + 2016x^62 + "));
}

#[test]
fn every_opcode_by_name() {
    for (text, want) in [
        ("POLY_ADD(x + 1; x - 1)", vec!["2x"]),
        ("POLY_SUB(x + 1; x - 1)", vec!["2"]),
        ("POLY_MUL(x + 1; x - 1)", vec!["x^2 - 1"]),
        ("POLY_DIVMOD(x^2 + 1; x - 1)", vec!["x + 1", "2"]),
        ("POLY_PREM(x^2; 2x + 1)", vec!["1", "2x - 1"]),
        ("POLY_CONTENT(-4x + 6)", vec!["2x - 3", "-2"]),
        ("POLY_EXQUO((x+1)(x+2); x + 1)", vec!["x + 2"]),
        ("POLY_DERIV(x^3 - x)", vec!["3x^2 - 1"]),
        ("POLY_GCD((x+1)(x+2); (x+1)(x+3))", vec!["x + 1", "x + 2", "x + 3"]),
        ("POLY_SQFREE((x+1)(x+2)^2)", vec!["[x + 1, x + 2]", "1"]),
        ("POLY_RATROOTS((x-1)(x^2+1))", vec!["[1]", "[1]", "x^2 + 1", "1"]),
        ("POLY_FACTOR(x^4 - 1)", vec!["[x - 1, x + 1, x^2 + 1]", "[1, 1, 1]", "1"]),
    ] {
        assert_eq!(answer(text), want, "{text}");
    }
    assert_eq!(answer("POLY_REALROOTS(x^2 - 2)")[2], "x^2 - 2");
}

#[test]
fn ambiguous_text_is_refused() {
    for text in [
        "1/2x", "x/2(x+1)", "(x+1)/2^2", "(x+1)/2/3", "x^2^3", "x^-1", "x^65", "x^4000000000", "POLY_DERIV(x^65)", "x^0", "x^1", "2x^1 + x", "(x+1)^1", "(x+1)^65", "(x+1)^02", "x2", "2 3", "2^3", "x^2x", "(x+1)2",
        "(x+1)x", "1,000", "2/4", "(x+1)/0", "(x+1)/x", "y", "2*-3", "x + -3", "--x", "x +", "", "()", "(x+1", "x+1)", "*x", "x**2", "sin x", "x²", "01", "x=1",
        "POLY_GCD(x)", "POLY_GCD(x; x; x)", "POLY_DERIV(x; x)", "POLY_NONE(x)", "ADD(1; 2)", "POLY_GCD(POLY_MUL(x; x); x)", "POLY_GCD x; x", "POLY_DERIV(x) + 1", "POLY_", "x; x",
    ] {
        assert!(run_text(text, &limits_for(OP_POLY_ADD)).is_err(), "{text} was read");
    }
    let deep = "(".repeat(200) + "x" + &")".repeat(200);
    assert!(run_text(&deep, &limits_for(OP_POLY_ADD)).is_err());
    assert!(run_text(&vec!["x"; 80].join(" + "), &limits_for(OP_POLY_ADD)).is_err(), "more than 64 operations");
}

/// A text run as another problem: every kind of misreading must be caught.
#[test]
fn misreadings_are_caught() {
    for (text, read_as) in [
        ("POLY_DIVMOD(x^2 + 1; x - 1)", "POLY_DIVMOD(x - 1; x^2 + 1)"),
        ("POLY_SQFREE(x^2 - 1)", "POLY_FACTOR(x^2 - 1)"),
        ("POLY_SUB(x; 1)", "POLY_ADD(x; 1)"),
        ("POLY_DERIV(x - 1)", "POLY_DERIV(x + 1)"),
        ("(x+1)^3", "(x+1)^2"),
        ("(x+1)^2", "(x+1)*2"),
        ("-(x+1)^2", "(x+1)^2"),
        ("(x+1)/2", "(x+1)/3"),
        ("x^2(x+1)", "x^2 + x + 1"),
        ("x^2", "x^3"),
        ("x^2 + 1", "x^2"),
        ("x^2", "x^2 + 1"),
        ("POLY_DERIV(x)", "x"),
        ("x", "POLY_DERIV(x)"),
        ("POLY_DERIV(x; x)", "POLY_DERIV(x)"),
        ("1/2x", "(1/2)x"),
    ] {
        assert_eq!(check_poly_text(text, &run(read_as)), V_WRONG, "{text} read as {read_as}");
    }
    // the answer reported must be the last call's
    let mut r = run("(x+1)(x+2) + x");
    r.value = r.calls.result[0];
    assert_eq!(check_poly_text("(x+1)(x+2) + x", &r), V_WRONG);
    let mut r = run("POLY_DERIV(x^2)");
    r.status = ERR_BAD_ARG;
    assert_eq!(check_poly_text("POLY_DERIV(x^2)", &r), V_WRONG);
}

#[test]
fn errors_and_refusals_are_told_apart() {
    for (text, status) in [
        ("POLY_DIVMOD(x; 0)", ERR_DIV_BY_ZERO),
        ("POLY_PREM(x; x - x)", ERR_DIV_BY_ZERO),
        ("POLY_EXQUO(x^2 + 1; x)", ERR_BAD_ARG),
        ("POLY_FACTOR(0)", ERR_BAD_ARG),
    ] {
        let r = run(text);
        assert_eq!((r.status, r.value, check_poly_text(text, &r)), (status, u32::MAX, V_PASS), "{text}");
        assert_eq!(check_trace(&r.arena, &r.trace, &r.calls), V_PASS, "{text}");
    }
    // refused before the opcode named, or by it
    for text in ["POLY_DERIV((x+1)^64*x)", "(x+1)^9/4", "POLY_GCD(x^9 + 1; x)", "POLY_MUL((x+1)^40*(x+1)^40; x)"] {
        let r = run(text);
        assert_eq!((r.status, r.value), (ERR_TOO_LARGE, u32::MAX), "{text}");
        assert_ne!(check_poly_text(text, &r), V_WRONG, "{text}");
        assert_eq!(check_trace(&r.arena, &r.trace, &r.calls), V_ERROR_UNCHECKED, "{text}");
    }
}

/// Anything at all gets a reply, and whatever is read passes the reading check.
#[test]
fn garbage_gets_a_reply() {
    let parts = ["x", "(", ")", "^", "2", "+", "-", "*", "/", " ", "3", "1/2", "x^2", "(x+1)", "POLY_DERIV(", ";", "0"];
    let mut s = 4u64;
    let mut read = 0;
    for _ in 0..20_000 {
        let n = 1 + riftmaths::gen::splitmix64(&mut s) % 9;
        let text: String = (0..n).map(|_| parts[riftmaths::gen::splitmix64(&mut s) as usize % parts.len()]).collect();
        if let Ok(r) = run_text(&text, &limits_for(OP_POLY_ADD)) {
            let v = check_poly_text(&text, &r);
            assert!(v == V_PASS || r.status != ERR_NONE && v == V_ERROR_UNCHECKED, "{text}: {v}");
            read += 1;
        }
    }
    assert!(read > 1_000, "{read}");
}
