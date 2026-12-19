//! `math_identity`: two expressions in named variables,
//! with `given` substitutions, proved equal or shown different.
//! Like `tool_compare.rs`, it drives the library through `read_line` and `answer`. `math_identity` takes JSON lines
//! only, so there are no exit-code tests here.
//!
//! Every identity was checked by hand before it was written. Each wrong version changes one sign or drops one term, and is
//! expected to be disproved with a `differs_at` point.

use riftmaths::tool::*;

/// The question as one JSON line with id 1. The `given` key is left out when `given` is `None`.
fn question(left: &str, right: &str, given: Option<&[&str]>) -> String {
    let given_key = match given {
        None => String::new(),
        Some(list) => {
            let items: Vec<String> = list.iter().map(|g| format!("\"{g}\"")).collect();
            format!(",\"given\":[{}]", items.join(","))
        }
    };
    format!("{{\"id\":1,\"tool\":\"math_identity\",\"left\":\"{left}\",\"right\":\"{right}\"{given_key}}}")
}

/// One JSON line, as a `Reply`.
fn line(text: &str) -> Reply {
    let (_, ask) = read_line(text.as_bytes());
    ask.map_or_else(|e| refused(&e), |ask| answer(&ask))
}

fn ident(left: &str, right: &str) -> Reply {
    line(&question(left, right, None))
}

fn ident_given(left: &str, right: &str, given: &[&str]) -> Reply {
    line(&question(left, right, Some(given)))
}

fn s(text: &str) -> Option<String> {
    Some(text.to_string())
}

/// Proved true: ok, equal, proved, not disproved, the verdict, and checked by the grid.
#[track_caller]
fn proved_true(r: &Reply) {
    let got = (r.get("ok"), r.get("equal"), r.get("proved"), r.get("disproved"), r.get("verdict"), r.get("checked_by"));
    assert_eq!(got, (s("true"), s("true"), s("true"), s("false"), s("proved true"), s("grid")), "{}", r.lines());
}

/// Proved false: ok, not equal, disproved, the verdict, checked by one point, and `differs_at` with two different sides.
#[track_caller]
fn proved_false(r: &Reply) {
    let got = (r.get("ok"), r.get("equal"), r.get("proved"), r.get("disproved"), r.get("verdict"), r.get("checked_by"));
    assert_eq!(got, (s("true"), s("false"), s("false"), s("true"), s("proved false"), s("point")), "{}", r.lines());
    let (left, right) = differs_at_sides(r);
    assert_ne!(left, right, "{}", r.lines());
}

/// The `left` and `right` values of `differs_at`, after checking its shape: `free`, `given`, `left` and `right`.
#[track_caller]
fn differs_at_sides(r: &Reply) -> (String, String) {
    let json = r.json("1");
    let start = json.find("\"differs_at\":{").unwrap_or_else(|| panic!("no differs_at: {json}"));
    let at = &json[start..];
    assert!(at.contains("\"free\":{") && at.contains("\"given\":{"), "{json}");
    let grab = |field: &str| -> String {
        let key = format!("\"{field}\":\"");
        let from = at.find(key.as_str()).unwrap_or_else(|| panic!("no {field} in {at}")) + key.len();
        let rest = &at[from..];
        rest[..rest.find('"').expect("unclosed value")].to_string()
    };
    (grab("left"), grab("right"))
}

/// Over a limit, or a grid over the cap: `ok` false (as every `not checked` reply), verdict `not checked`, proved false, disproved false, and never `equal: true`.
#[track_caller]
fn not_checked(r: &Reply) {
    let got = (r.get("ok"), r.get("verdict"), r.get("proved"), r.get("disproved"));
    assert_eq!(got, (s("false"), s("not checked"), s("false"), s("false")), "{}", r.lines());
    assert!(!r.json("1").contains("\"equal\":true"), "{}", r.lines());
}

/// A refusal: ok false, an error that contains `text`, and no `equal` field.
#[track_caller]
fn refused_with(r: &Reply, text: &str) {
    assert_eq!(r.get("ok"), s("false"), "{}", r.lines());
    assert!(r.get("error").is_some_and(|e| !e.is_empty() && e.contains(text)), "{}", r.lines());
    assert!(!r.json("1").contains("\"equal\""), "{}", r.lines());
}

/// A refusal with any non-empty error text.
#[track_caller]
fn refused_question(r: &Reply) {
    refused_with(r, "");
}

/// The entries of `"denominators"`, in order. Each entry is a plain string with no comma or quote inside.
#[track_caller]
fn denominators(r: &Reply) -> Vec<String> {
    let json = r.json("1");
    let key = "\"denominators\":[";
    let start = json.find(key).unwrap_or_else(|| panic!("no denominators: {json}")) + key.len();
    let end = start + json[start..].find(']').expect("unclosed denominators");
    json[start..end].split(',').map(|d| d.trim_matches('"').to_string()).filter(|d| !d.is_empty()).collect()
}

/// `divisor` is one of the listed denominators, written as the reply writes it (fully bracketed).
#[track_caller]
fn lists(r: &Reply, divisor: &str) {
    let all = denominators(r);
    assert!(all.iter().any(|d| d == divisor), "{divisor} not in {all:?}\n{}", r.lines());
}

/// A variable list `prefix1`,..., `prefixK`.
fn letters(prefix: &str, k: usize) -> Vec<String> {
    (1..=k).map(|i| format!("{prefix}{i}")).collect()
}

/// How a builder writes its statement: correctly, with the last term dropped, or with the last term's sign changed.
#[derive(Clone, Copy, PartialEq)]
enum Wrong {
    Right,
    Dropped,
    Signed,
}

/// The terms as one sum. `Dropped` leaves the last term out and `Signed` subtracts it. Give at least two terms.
fn join_terms(terms: &[String], wrong: Wrong) -> String {
    let last = terms.len() - 1;
    let mut out = String::new();
    for (n, term) in terms.iter().enumerate() {
        match (n, wrong) {
            (_, Wrong::Dropped) if n == last => {}
            (0, _) => out = term.clone(),
            (_, Wrong::Signed) if n == last => out = format!("{out} - {term}"),
            _ => out = format!("{out} + {term}"),
        }
    }
    out
}

/// n choose k.
fn choose(n: u64, k: u64) -> u64 {
    (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1))
}

/// A coefficient times powers of letters, such as `3*a^2*b`. A coefficient of 1 and powers of 0 and 1 are written short.
fn monomial(coef: u64, powers: &[(&str, u64)]) -> String {
    let mut parts: Vec<String> = Vec::new();
    if coef != 1 {
        parts.push(coef.to_string());
    }
    for (letter, power) in powers {
        match *power {
            0 => {}
            1 => parts.push((*letter).to_string()),
            p => parts.push(format!("{letter}^{p}")),
        }
    }
    if parts.is_empty() {
        "1".to_string()
    } else {
        parts.join("*")
    }
}

/// The binomial theorem: (a + b)^n against its n + 1 terms.
fn binomial(n: u64, wrong: Wrong) -> (String, String) {
    let terms: Vec<String> = (0..=n).map(|k| monomial(choose(n, k), &[("a", n - k), ("b", k)])).collect();
    (format!("(a + b)^{n}"), join_terms(&terms, wrong))
}

/// The multinomial theorem in three letters: (a + b + c)^n against its terms n! / (i! j! k!) a^i b^j c^k.
fn multinomial3(n: u64, wrong: Wrong) -> (String, String) {
    let mut terms: Vec<String> = Vec::new();
    for i in (0..=n).rev() {
        for j in (0..=(n - i)).rev() {
            let k = n - i - j;
            terms.push(monomial(choose(n, i) * choose(n - i, j), &[("a", i), ("b", j), ("c", k)]));
        }
    }
    (format!("(a + b + c)^{n}"), join_terms(&terms, wrong))
}

/// The square of a sum of k letters against the squares plus twice each product of two different letters.
fn multinomial_square(k: usize, wrong: Wrong) -> (String, String) {
    let x = letters("x", k);
    let mut terms: Vec<String> = x.iter().map(|v| format!("{v}^2")).collect();
    for i in 0..k {
        for j in (i + 1)..k {
            terms.push(format!("2*{}*{}", x[i], x[j]));
        }
    }
    (format!("({})^2", x.join(" + ")), join_terms(&terms, wrong))
}

/// The binomial theorem with the complement `q = 1 - p` given: the n + 1 terms of (p + q)^n add up to 1.
fn binomial_terms_sum_to_one(n: u64, wrong: Wrong) -> (String, String) {
    let terms: Vec<String> = (0..=n).map(|k| monomial(choose(n, k), &[("p", n - k), ("q", k)])).collect();
    (join_terms(&terms, wrong), "1".to_string())
}

/// A geometric sum: (1 - r) times a(1 + r + ... + r^(n-1)) against a(1 - r^n).
fn geometric_product(n: u64, wrong: Wrong) -> (String, String) {
    let terms: Vec<String> = (0..n).map(|i| monomial(1, &[("a", 1), ("r", i)])).collect();
    (format!("(1 - r)*({})", join_terms(&terms, wrong)), format!("a - a*r^{n}"))
}

/// The same sum as a quotient: 1 + r + ... + r^(n-1) against (r^n - 1)/(r - 1).
fn geometric_quotient(n: u64, wrong: Wrong) -> (String, String) {
    let terms: Vec<String> = (0..n).map(|i| monomial(1, &[("r", i)])).collect();
    (join_terms(&terms, wrong), format!("(r^{n} - 1)/(r - 1)"))
}

/// A telescoping sum: the sum of 1/((x + i)(x + i + 1)) for i below n against 1/x - 1/(x + n).
fn telescoping(n: u64, wrong: Wrong) -> (String, String) {
    let shifted = |i: u64| if i == 0 { "x".to_string() } else { format!("(x + {i})") };
    let terms: Vec<String> = (0..n).map(|i| format!("1/({}*{})", shifted(i), shifted(i + 1))).collect();
    (join_terms(&terms, wrong), format!("1/x - 1/(x + {n})"))
}

/// Lagrange's identity for k vectors: (sum of a_i^2)(sum of b_i^2) - (sum of a_i b_i)^2 against the sum of (a_i b_j - a_j b_i)^2 over i < j.
fn lagrange_identity(k: usize, wrong: Wrong) -> (String, String) {
    let (a, b) = (letters("a", k), letters("b", k));
    let squares = |v: &[String]| v.iter().map(|x| format!("{x}^2")).collect::<Vec<_>>().join(" + ");
    let dot = a.iter().zip(&b).map(|(x, y)| format!("{x}*{y}")).collect::<Vec<_>>().join(" + ");
    let mut terms: Vec<String> = Vec::new();
    for i in 0..k {
        for j in (i + 1)..k {
            terms.push(format!("({}*{} - {}*{})^2", a[i], b[j], a[j], b[i]));
        }
    }
    (format!("({})*({}) - ({dot})^2", squares(&a), squares(&b)), join_terms(&terms, wrong))
}

/// The Brahmagupta-Fibonacci identity with the constant n: (a^2 + n b^2)(c^2 + n d^2) against (ac - n bd)^2 + n (ad + bc)^2.
fn brahmagupta_fibonacci(n: u64, wrong: Wrong) -> (String, String) {
    let terms = vec![format!("(a*c - {n}*b*d)^2"), format!("{n}*(a*d + b*c)^2")];
    (format!("(a^2 + {n}*b^2)*(c^2 + {n}*d^2)"), join_terms(&terms, wrong))
}

/// Vandermonde's identity as polynomials: (1 + x)^(m + n) against (1 + x)^m times (1 + x)^n, each factor written out by its coefficients.
/// The wrong versions change the second factor.
fn vandermonde(m: u64, n: u64, wrong: Wrong) -> (String, String) {
    let first: Vec<String> = (0..=m).map(|i| monomial(choose(m, i), &[("x", i)])).collect();
    let second: Vec<String> = (0..=n).map(|i| monomial(choose(n, i), &[("x", i)])).collect();
    (format!("(1 + x)^{}", m + n), format!("({})*({})", join_terms(&first, Wrong::Right), join_terms(&second, wrong)))
}

/// The Lagrange basis polynomials for three nodes add up to 1 at every x.
fn lagrange_basis(wrong: Wrong) -> (String, String) {
    let terms = vec![
        "((x - x2)*(x - x3))/((x1 - x2)*(x1 - x3))".to_string(),
        "((x - x1)*(x - x3))/((x2 - x1)*(x2 - x3))".to_string(),
        "((x - x1)*(x - x2))/((x3 - x1)*(x3 - x2))".to_string(),
    ];
    (join_terms(&terms, wrong), "1".to_string())
}

/// A softmax written two ways, in k letters: e1/(e1 + ... + ek) against 1/(1 + e2/e1 + ... + ek/e1).
fn softmax_two_ways(k: usize, wrong: Wrong) -> (String, String) {
    let mut terms = vec!["1".to_string()];
    terms.extend((2..=k).map(|i| format!("e{i}/e1")));
    (format!("e1/({})", letters("e", k).join(" + ")), format!("1/({})", join_terms(&terms, wrong)))
}

/// Fractions of a total add up to 1: a1/(a1 + ... + ak) + ... + ak/(a1 + ... + ak) against 1.
fn fractions_of_a_total(k: usize, wrong: Wrong) -> (String, String) {
    let total = letters("a", k).join(" + ");
    let terms: Vec<String> = letters("a", k).iter().map(|a| format!("({a}/({total}))")).collect();
    (join_terms(&terms, wrong), "1".to_string())
}

/// Partial fractions: the left side, the correct right side, and two wrong right sides (a sign changed, a term dropped).
const PARTIAL_FRACTIONS: [[&str; 4]; 4] = [
    ["(3*x + 5)/((x + 1)*(x + 2))", "2/(x + 1) + 1/(x + 2)", "2/(x + 1) - 1/(x + 2)", "2/(x + 1)"],
    ["1/(x^2 - 1)", "(1/(x - 1) - 1/(x + 1))/2", "(1/(x - 1) + 1/(x + 1))/2", "(1/(x - 1))/2"],
    ["1/(a*b)", "(1/a - 1/b)/(b - a)", "(1/a + 1/b)/(b - a)", "(1/a)/(b - a)"],
    ["1/(x*(x + 1)*(x + 2))", "(1/x - 2/(x + 1) + 1/(x + 2))/2", "(1/x - 2/(x + 1) - 1/(x + 2))/2", "(1/x - 2/(x + 1))/2"],
];

/// Sixteen or seventeen variables in a plain sum, as the same two-sided question.
fn many_variables(count: usize) -> Reply {
    let names = letters("a", count).join(" + ");
    ident(&names, &names)
}

/// Squeeze out spaces, so a `read` can be compared with the question as typed.
fn squash(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

/// A builder's right version proved, and its two wrong versions disproved.
#[track_caller]
fn right_and_wrong(build: impl Fn(Wrong) -> (String, String)) {
    let (l, r) = build(Wrong::Right);
    proved_true(&ident(&l, &r));
    for wrong in [Wrong::Dropped, Wrong::Signed] {
        let (l, r) = build(wrong);
        proved_false(&ident(&l, &r));
    }
}

// ---- expansions: binomial, multinomial and squares of sums, with a term dropped or a sign changed ----

#[test]
fn binomial_theorem_proved_and_wrong_versions_disproved() {
    for n in [2, 3, 5] {
        right_and_wrong(|wrong| binomial(n, wrong));
    }
}

#[test]
fn a_minus_b_cubed_proved_and_wrong_sign_disproved() {
    proved_true(&ident("(a - b)^3", "a^3 - 3*a^2*b + 3*a*b^2 - b^3"));
    proved_false(&ident("(a - b)^3", "a^3 + 3*a^2*b + 3*a*b^2 - b^3"));
    proved_false(&ident("(a - b)^3", "a^3 - 3*a^2*b + 3*a*b^2"));
}

#[test]
fn multinomial_theorem_in_three_letters_proved_and_wrong_versions_disproved() {
    for n in [2, 3, 4] {
        right_and_wrong(|wrong| multinomial3(n, wrong));
    }
}

#[test]
fn square_of_a_sum_proved_at_2_3_4_6_letters() {
    for k in [2, 3, 4, 6] {
        right_and_wrong(|wrong| multinomial_square(k, wrong));
    }
}

/// Eleven letters have a grid of 3^11 points, over the 100,000 cap. A proof or `not checked` is accepted; a disproof is not.
/// So is a sum of six quotients over one total, whose grid is also over the cap.
#[test]
fn many_letters_proved_or_not_checked_never_disproved() {
    for (l, r) in [multinomial_square(11, Wrong::Right), fractions_of_a_total(6, Wrong::Right)] {
        let reply = ident(&l, &r);
        let verdict = reply.get("verdict");
        assert!(verdict == s("proved true") || verdict == s("not checked"), "{}", reply.lines());
        assert_ne!(reply.get("disproved"), s("true"), "{}", reply.lines());
        assert_ne!(reply.get("equal"), s("false"), "{}", reply.lines());
        if verdict == s("proved true") {
            proved_true(&reply);
        }
    }
}

#[test]
fn vandermonde_identity_proved_and_wrong_versions_disproved() {
    for (m, n) in [(2, 3), (3, 4)] {
        right_and_wrong(|wrong| vandermonde(m, n, wrong));
    }
}

#[test]
fn lagrange_identity_proved_and_wrong_versions_disproved() {
    for k in [3, 4] {
        right_and_wrong(|wrong| lagrange_identity(k, wrong));
    }
}

#[test]
fn brahmagupta_fibonacci_identity_proved_and_wrong_versions_disproved() {
    for n in [1, 2, 5] {
        right_and_wrong(|wrong| brahmagupta_fibonacci(n, wrong));
    }
}

// ---- sums and quotients ----

#[test]
fn geometric_sums_proved_and_wrong_versions_disproved() {
    for n in [2, 3, 5, 8] {
        right_and_wrong(|wrong| geometric_product(n, wrong));
    }
}

#[test]
fn geometric_sums_as_quotients_proved_and_list_their_divisor() {
    for n in [2, 4, 6] {
        right_and_wrong(|wrong| geometric_quotient(n, wrong));
    }
    let (l, r) = geometric_quotient(3, Wrong::Right);
    lists(&ident(&l, &r), "(r - 1)");
}

#[test]
fn telescoping_sums_proved_and_wrong_versions_disproved() {
    for n in [2, 3, 4] {
        right_and_wrong(|wrong| telescoping(n, wrong));
    }
}

#[test]
fn partial_fractions_proved_and_wrong_versions_disproved() {
    for [left, right, sign, dropped] in PARTIAL_FRACTIONS {
        proved_true(&ident(left, right));
        proved_false(&ident(left, sign));
        proved_false(&ident(left, dropped));
    }
}

#[test]
fn lagrange_basis_polynomials_add_up_to_one() {
    right_and_wrong(lagrange_basis);
}

#[test]
fn softmax_written_two_ways_proved_at_k_2_3_4() {
    for k in [2, 3, 4] {
        right_and_wrong(|wrong| softmax_two_ways(k, wrong));
    }
}

#[test]
fn fractions_of_a_total_add_up_to_one_at_k_2_3_4() {
    for k in [2, 3, 4] {
        right_and_wrong(|wrong| fractions_of_a_total(k, wrong));
    }
}

#[test]
fn a_plus_b_squared_proved_and_wrong_versions_disproved() {
    proved_true(&ident("(a+b)^2", "a^2 + 2*a*b + b^2"));
    proved_false(&ident("(a+b)^2", "a^2 + a*b + b^2"));
    proved_false(&ident("(a+b)^2", "a^2 - 2*a*b + b^2"));
    proved_false(&ident("(a+b)^2", "a^2 + 2*a*b"));
}

// ---- `given` ----

#[test]
fn binomial_terms_add_up_to_one_given_the_complement() {
    for n in [2, 3] {
        let (l, r) = binomial_terms_sum_to_one(n, Wrong::Right);
        proved_false(&ident(&l, &r));
        proved_true(&ident_given(&l, &r, &["q = 1 - p"]));
        for wrong in [Wrong::Dropped, Wrong::Signed] {
            let (l, r) = binomial_terms_sum_to_one(n, wrong);
            proved_false(&ident_given(&l, &r, &["q = 1 - p"]));
        }
    }
}

#[test]
fn identities_that_hold_only_with_given_are_disproved_without_it() {
    let (l, r) = ("a + b + c", "1");
    proved_false(&ident(l, r));
    proved_true(&ident_given(l, r, &["c = 1 - a - b"]));
    proved_false(&ident("a^2 - 1", "(b+1)^2 - 1"));
    proved_true(&ident_given("a^2 - 1", "(b+1)^2 - 1", &["a = b + 1"]));
}

/// The read of a question with two chained givens. With the givens it is disproved (c = 0 is the only point where it holds), and the read is exact.
#[test]
fn given_read_example_is_disproved_with_exact_read() {
    let r = ident_given("a + b", "c + 1", &["a = b + 1", "b = c"]);
    assert_eq!(r.get("read"), s("((a + b) = (c + 1)), given (a = (b + 1)), (b = c)"), "{}", r.lines());
    proved_false(&r);
}

#[test]
fn given_in_the_wrong_order_is_refused_and_reordered_is_proved() {
    let r = ident_given("a", "c + 1", &["b = c", "a = b + 1"]);
    refused_with(&r, "before");
    let r = ident_given("a", "c + 1", &["a = b + 1", "b = c"]);
    proved_true(&r);
    assert!(denominators(&r).is_empty(), "{}", r.lines());
}

#[test]
fn given_cycles_and_self_reference_are_refused() {
    refused_question(&ident_given("a", "b", &["a = b", "b = a"]));
    refused_question(&ident_given("a", "b", &["a = b + 1", "b = a + 1"]));
    refused_question(&ident_given("a", "b", &["a = a + 1"]));
}

#[test]
fn given_same_left_side_twice_is_refused() {
    refused_question(&ident_given("a", "b", &["a = 1", "a = 2"]));
}

#[test]
fn given_empty_list_gives_the_same_verdict_as_no_given() {
    proved_true(&ident_given("a + b", "b + a", &[]));
    proved_true(&ident("a + b", "b + a"));
}

/// A left-side variable that appears in neither side changes nothing.
#[test]
fn given_variable_in_neither_side_changes_nothing() {
    proved_true(&ident_given("a + b", "b + a", &["z = 3"]));
    proved_false(&ident_given("a + b", "b + 2", &["z = 3"]));
}

/// Every divisor in a `given` right side is listed, whether that entry is used or not.
#[test]
fn given_divisor_is_listed_even_when_unused() {
    let r = ident_given("a", "a", &["b = 1/c"]);
    proved_true(&r);
    lists(&r, "c");
}

#[test]
fn given_entries_16_allowed_17_refused() {
    let sixteen: Vec<String> = letters("v", 16).iter().map(|v| format!("{v} = 0")).collect();
    let refs: Vec<&str> = sixteen.iter().map(|g| g.as_str()).collect();
    proved_true(&ident_given("0", "0", &refs));
    let seventeen: Vec<String> = letters("v", 17).iter().map(|v| format!("{v} = 0")).collect();
    let refs: Vec<&str> = seventeen.iter().map(|g| g.as_str()).collect();
    refused_question(&ident_given("0", "0", &refs));
}

// ---- divisors, zero divisors and the quotients ----

#[test]
fn quotients_are_proved_and_list_their_divisors_as_written() {
    let r = ident("(x^2-1)/(x-1)", "x+1");
    proved_true(&r);
    lists(&r, "(x - 1)");
    let r = ident("x/x", "1");
    proved_true(&r);
    lists(&r, "x");
}

#[test]
fn a_to_the_zero_is_one() {
    proved_true(&ident("a^0", "1"));
}

/// Divisors zero for every value: an error with the stated text and no `equal`. The verdict, if written, is `error confirmed` or `not checked`.
#[test]
fn zero_everywhere_divisors_are_errors() {
    for r in [ident("(a-a)/(a-a)", "1"), ident("1/(1/(a-a))", "0"), ident_given("1/(x-y)", "0", &["x = y"])] {
        refused_with(&r, "division by zero for every value");
        let verdict = r.get("verdict");
        assert!(verdict.is_none() || verdict == s("error confirmed") || verdict == s("not checked"), "{}", r.lines());
    }
}

/// Control for the case above: 1/(x-y) is not zero everywhere, so 0 is disproved, by a point where x and y differ.
#[test]
fn a_divisor_that_is_not_zero_everywhere_is_not_an_error() {
    proved_false(&ident("1/(x-y)", "0"));
}

// ---- grammar and refusals ----

#[test]
fn seventeen_variables_refused_sixteen_allowed() {
    refused_question(&many_variables(17));
    let fwd = letters("a", 16);
    let back: Vec<String> = fwd.iter().rev().cloned().collect();
    proved_true(&ident(&fwd.join(" + "), &back.join(" + ")));
}

#[test]
fn exp_and_other_reserved_words_are_refused_as_variables() {
    for w in ["exp", "log", "log2", "sqrt", "sin", "cos", "tan", "lt", "le", "eq", "ge", "gt", "ne"] {
        refused_question(&ident(&format!("{w} + 1"), &format!("1 + {w}")));
    }
}

#[test]
fn upper_case_and_function_calls_are_refused() {
    refused_question(&ident("A + 1", "1 + A"));
    refused_question(&ident("a", "B"));
    refused_question(&ident("sqrt(a)", "a"));
    refused_question(&ident("exp(a)", "a"));
    refused_question(&ident("sin(a)", "a"));
}

#[test]
fn unary_minus_is_refused_and_zero_minus_is_the_form() {
    refused_question(&ident("-a", "0 - a"));
    proved_true(&ident("0 - a", "0 - a"));
}

#[test]
fn power_65_refused_power_64_on_a_letter_is_fine() {
    refused_question(&ident("a^65", "a^65"));
    refused_question(&ident("a^(1/2)", "a^(1/2)"));
    proved_true(&ident("a^64", "a^64"));
}

#[test]
fn empty_side_and_missing_right_are_refused() {
    refused_question(&ident("", "a"));
    refused_question(&ident("a", "  "));
    refused_with(&line(r#"{"id":1,"tool":"math_identity","left":"a"}"#), "missing");
}

/// 250 operators on one side is the limit, as for `math_eval`; 251 is refused.
#[test]
fn operator_limit_is_250_per_side() {
    let at_limit = vec!["a"; 251].join(" + ");
    proved_true(&ident(&at_limit, "251*a"));
    let over = vec!["a"; 252].join(" + ");
    refused_question(&ident(&over, "a"));
}

// ---- the grid cap ----

/// (x1 +... + x16)^2 against the same product written out: true, but the grid has 3^16 points, over the 100,000 cap.
#[test]
fn grid_over_cap_true_identity_is_not_checked() {
    let x = letters("x", 16).join(" + ");
    not_checked(&ident(&format!("({x})^2"), &format!("({x})*({x})")));
}

/// The same shape made false is still disproved, by one point.
#[test]
fn grid_over_cap_false_identity_is_still_disproved() {
    let x = letters("x", 16).join(" + ");
    proved_false(&ident(&format!("({x})^2"), &format!("({x})*({x}) + 1")));
}

// ---- determinism and `read` ----

#[test]
fn a_reply_repeats() {
    let questions = [
        question("(a+b)^2", "a^2 + 2*a*b + b^2", None),
        question("a*b + c", "1 + a*(b-1)", Some(&["c = 1 - a"][..])),
        question("1/(x-y)", "0", Some(&["x = y"][..])),
    ];
    for q in questions {
        assert_eq!(line(&q).json("1"), line(&q).json("1"), "{q}");
    }
}

/// For a disproved reply, `read` still shows the question as typed (spaces and brackets aside), and no `given`.
#[test]
fn read_for_a_disproved_reply_shows_the_question_as_typed() {
    let r = ident("a*b + c", "1 + a*(b-1)");
    proved_false(&r);
    let read = squash(&r.get("read").unwrap_or_default());
    for part in ["a*b", "c", "(b-1)"] {
        assert!(read.contains(part), "{part} not in {read}");
    }
    assert!(!read.contains("given"), "{read}");
}

// ---- Signs, zero divisors, names, shown values and depth ----
// These go through the whole tool, so the checker's grid and point work (signs included) is what makes `proved` true.

/// Negative values and odd and even powers of a negative: `(0 - a)` is negative at every point where a > 0.
#[test]
fn negative_values_and_powers_of_a_negative() {
    proved_true(&ident("(0 - a)^2", "a^2"));
    proved_true(&ident("(0 - a)^3", "0 - a^3"));
    proved_true(&ident("(0 - a)^3 + a^3", "0"));
    proved_true(&ident("(0 - a)^4", "a^4"));
    proved_true(&ident("(0 - a)*(0 - b)", "a*b"));
    proved_true(&ident("(0 - a)^0", "1"));
    // odd power of a negative is not the positive power; even is not the negative one
    proved_false(&ident("(0 - a)^3", "a^3"));
    proved_false(&ident("(0 - a)^2", "0 - a^2"));
}

/// A zero divisor inside a given right side that no side uses: the divisor is listed, and nothing is proved (no witness exists where it has a value).
#[test]
fn zero_divisor_in_an_unused_given_right_side_proves_nothing() {
    let r = ident_given("a + b", "b + a", &["z = 1/(a-a)"]);
    assert_ne!(r.get("proved"), s("true"), "{}", r.lines());
    assert_ne!(r.get("disproved"), s("true"), "{}", r.lines());
    assert!(!r.json("1").contains("\"equal\":true"), "{}", r.lines());
    // a given divisor that is not zero everywhere is listed and still allows a proof
    let r = ident_given("a + b", "b + a", &["z = 1/(a+1)"]);
    proved_true(&r);
    lists(&r, "(a + 1)");
}

/// Names that begin like a reserved word, or hold digits and underscores, are variables in both tokenisers.
#[test]
fn names_that_look_like_reserved_words_or_numbers() {
    for name in ["exponent", "log2x", "x2y", "e1", "a_b", "expo", "sqrtx", "lte"] {
        proved_true(&ident(&format!("({name} + 1)^2"), &format!("{name}^2 + 2*{name} + 1")));
        proved_false(&ident(&format!("({name} + 1)^2"), &format!("{name}^2 + {name} + 1")));
    }
    // `2a` is not a variable. Either it is refused, or it is read as 2*a and then proved; it is never disproved or given a wrong reading.
    let r = ident("2a", "a + a");
    assert!(r.get("ok") == s("false") || r.get("proved") == s("true"), "{}", r.lines());
    refused_question(&ident_given("a", "b", &["2a = b"]));
}

/// A `differs_at` reply with a negative shown value and with a fractional one: the values are exact text (`-6`, `1/3`), and the point is confirmed.
#[test]
fn differs_reply_with_negative_and_fractional_shown_values() {
    let r = ident("0 - 5 - a", "0 - 6 - a");
    proved_false(&r);
    let (left, right) = differs_at_sides(&r);
    assert!(left.starts_with('-') && right.starts_with('-'), "{left} {right}\n{}", r.lines());
    let r = ident("0 - 1/(a+1)", "0 - 1/(a+2)");
    proved_false(&r);
    let (left, right) = differs_at_sides(&r);
    assert!(left.starts_with('-') && right.starts_with('-'), "{left} {right}\n{}", r.lines());
    assert!(right.contains('/'), "{left} {right}\n{}", r.lines());
}

/// A long chain of given entries: 15 entries, each a chain of 150 additions with the next variable at its deepest leaf, so the left side `v0`
/// becomes a tree about 2,250 deep (about 4,500 nodes, under the 5,000 limit). It runs on a thread with the binary's 64 MB stack
/// (`bin/math_tool_server.rs`), since the tool runs on no smaller one. The two recursive walks over a tree (`show` and `divisors` in
/// `identity.rs`, and their twins in the checker) take a few hundred bytes a level, so 5,000 levels need a few MB at most in either build.
/// The reply may be `proved true`, `not checked` or a refusal (the checker's own nesting limit is 256 brackets); it must never be
/// `disproved`, and the process must not overflow.
#[test]
fn depth_probe_fifteen_chained_givens_into_a_long_chain() {
    let adds = " + 1".repeat(150);
    let given: Vec<String> = (0..15).map(|i| format!("v{i} = v{} {adds}", i + 1)).collect();
    let refs: Vec<&str> = given.iter().map(String::as_str).collect();
    let q = question("v0", &format!("v15 + {}", 150 * 15), Some(&refs));
    let r = std::thread::Builder::new().stack_size(64 << 20).spawn(move || line(&q).json("1")).expect("thread").join().expect("the probe overflowed or panicked");
    assert!(!r.contains("\"disproved\":true"), "{r}");
    assert!(!r.contains("\"equal\":false"), "{r}");
}

/// Every `not checked` reply has `ok` false: a true identity whose grid is over the cap, and the limit refusals.
#[test]
fn every_not_checked_reply_has_ok_false() {
    let x = letters("x", 16).join(" + ");
    let r = ident(&format!("({x})^2"), &format!("({x})*({x})"));
    assert_eq!((r.get("ok"), r.get("verdict")), (s("false"), s("not checked")), "{}", r.lines());
    let seventeen = (0..17).map(|i| format!("z{i} = 1")).collect::<Vec<_>>();
    let refs: Vec<&str> = seventeen.iter().map(String::as_str).collect();
    let r = ident_given("a", "a", &refs);
    assert_eq!((r.get("ok"), r.get("verdict")), (s("false"), s("not checked")), "{}", r.lines());
}
