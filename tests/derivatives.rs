//! Derivatives, and the check of a formula.

use riftmaths::calc::notation::read;
use riftmaths::calc::*;
use riftmaths::check::calc::{answer, formula, Verdict, *};
use riftmaths::check::*;
use riftmaths::engine::{call, Limits, DEFAULT_LIMITS};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

struct Run {
    a: Arena,
    t: Trace,
    c: Calls,
}

fn run(text: &str, limits: &Limits) -> Run {
    let q = read(text).unwrap_or_else(|e| panic!("{text}: {e}"));
    let (mut a, mut t, mut c) = (q.arena, trace_new(), calls_new());
    call(OP_DERIV, [q.left, q.letter.unwrap(), NO_VALUE], &mut a, &mut t, &mut c, limits);
    Run { a, t, c }
}

fn derivative(text: &str) -> String {
    let r = run(text, &DEFAULT_LIMITS);
    assert_eq!(r.c.status[0], ERR_NONE, "{text}");
    assert_eq!(answer(text, &r.a, r.c.result[0]), Some(Verdict::Proved), "{text} = {}", value_text(&r.a, r.c.result[0]));
    assert_eq!(check_trace(&r.a, &r.t, &r.c), V_PASS, "{text}");
    value_text(&r.a, r.c.result[0])
}

/// Softmax's formulas: the left side and its letter, the right side, `where`, another letter.
const F: [(&str, &str, &str, &str, &str); 6] = [
    ("z", "p", "p*(1-p)", "p = exp(z)/(exp(z)+a)", "a"),
    ("z", "-log(p)", "p - 1", "p = exp(z)/(exp(z)+a)", "a"),
    ("z", "q", "-p*q", "p = exp(z)/(exp(z)+b+c), q = c/(exp(z)+b+c)", "c"),
    ("z", "-log(q)", "p", "p = exp(z)/(exp(z)+b+c), q = c/(exp(z)+b+c)", "c"),
    ("z", "p", "p*(1-p)/t", "p = exp(z/t)/(exp(z/t)+a)", "t"),
    (
        "z_1",
        "-t_1*log(exp(z_1)/s) - t_2*log(exp(z_2)/s) - t_3*log(exp(z_3)/s)",
        "(t_1+t_2+t_3)*exp(z_1)/s - t_1",
        "s = exp(z_1)+exp(z_2)+exp(z_3)",
        "z_2",
    ),
];

#[test]
fn softmax_formulas_are_proved_and_wrong_versions_are_not() {
    for (z, f, g, meanings, other) in F {
        let with = |z: &str, g: &str| formula(&format!("d/d{z} {f} = {g} where {meanings}")).unwrap();
        assert_eq!(with(z, g), Verdict::Proved, "{f}");
        for (z, g) in [(z, format!("-({g})")), (z, format!("1.01*({g})")), (z, format!("{g} + 0.01")), (other, g.to_string())] {
            assert!(matches!(with(z, &g), Verdict::Wrong(_)), "d/d{z} {f} = {g}");
        }
        derivative(&format!("d/d{z} {f} where {meanings}"));
    }
}

#[test]
fn every_rule_with_a_constant_letter() {
    for (text, want) in [
        ("d/dx a", "0"),
        ("d/dx 3", "0"),
        ("d/dx x", "1"),
        ("d/dx sin(a)^2*exp(a*b)", "0"),
        ("d/dx x + a*x + a", "a + 1"),
        ("d/dx a*x^3", "3*a*x^2"),
        ("d/dx x^25", "25*x^24"),
        ("d/dx a/x", "-a/x^2"),
        ("d/dx (x+a)^(-2)", "-2/(a + x)^3"),
        ("d/dx a*x*sin(x)", "a*x*cos(x) + a*sin(x)"),
        ("d/dx exp(a*x)", "a*exp(a*x)"),
        ("d/dx log(a*x)", "1/x"),
        ("d/dx sin(a*x)", "a*cos(a*x)"),
        ("d/dx cos(a*x)", "-a*sin(a*x)"),
        ("d/dx tan(a*x)", "a/cos(a*x)^2"),
        ("d/dx sqrt(a + x)", "1/(2*sqrt(a + x))"),
        ("d/dz_2 z_1*z_2", "z_1"),
        ("d/dd d/d + d", "1"),
        ("d/dx_1 2x_1", "2"),
        (" d / dx 2x", "2"),
    ] {
        assert_eq!(derivative(text), want, "{text}");
    }
    assert_eq!(run("d/dx x^(-64)", &DEFAULT_LIMITS).c.status, [ERR_TOO_LARGE]);
    assert_eq!(run("d/dx x/(a-a)", &DEFAULT_LIMITS).c.status, [ERR_DIV_BY_ZERO]);
}

#[test]
fn formulas() {
    let w = "w = sqrt((sqrt(4)-2)*x)";
    let v = "w = sqrt(sqrt(x^2)-x)";
    for (text, want) in [
        // the check's two false formulas
        (format!("d/dx w + w = w/x + sqrt(4) + 2 where {w}"), "not proved"),
        (format!("d/dx w + w = -w/sqrt(x^2) + sqrt(x^2) + x where {v}"), "not proved"),
        // ordinary ones with roots
        ("d/dx sqrt(x) = 1/(2*sqrt(x))".into(), "proved"),
        ("d/dx sqrt(1+x^2) = x/sqrt(1+x^2)".into(), "proved"),
        ("d/dx sqrt(x)*sqrt(x+a) = (2x+a)/(2*sqrt(x)*sqrt(x+a))".into(), "proved"),
        ("d/dx 1/(1+sqrt(x)) = -1/(2*sqrt(x)*(1+sqrt(x))^2)".into(), "proved"),
        ("d/dx sqrt(x+sqrt(x)) = (1+1/(2*sqrt(x)))/(2*sqrt(x+sqrt(x)))".into(), "proved"),
        ("d/dx sqrt(x/a) = sqrt(x/a)/(2x)".into(), "proved"),
        ("d/dx log(-1-x^2) = 2*x/(1+x^2)".into(), NO_POINT),
        ("d/dx log(x) = 1/(sin(x)^2+cos(x)^2-1)".into(), NO_POINT),
        ("d/dx sin(x) = 2*cos(x)".into(), "wrong"),
        ("d/dx sin(x) = -cos(x)".into(), "wrong"),
        ("d/dx sin(x)^2 = sin(2*x)".into(), NOT_SHOWN),
        ("d/dx sin(x)^2 = 2*sin(x)*cos(x)".into(), "proved"),
        ("d/dx tan(x) = 1 + tan(x)^2".into(), "proved"),
        ("d/dx tan(x) = 1/cos(x)^2".into(), "proved"),
        ("d/dx exp(x*a+x) = (a+1)*exp(x*(a+1))".into(), "proved"),
        ("d/dx a*sqrt(a^2) = 0".into(), "proved"),
        ("d/dx x*sqrt(a^2) = a".into(), "wrong"),
        ("d/dx x^25 = 24*x^24".into(), "wrong"),
        ("d/dx (a+b+c+d+f+g+h+x)^64 = 64*(a+b+c+d+f+g+h+x)^63".into(), TOO_LARGE),
        ("d/dx (a+b+c+d+f+g+h+x)^64 = 65*(a+b+c+d+f+g+h+x)^63".into(), "wrong"),
    ] {
        let got = match formula(&text).unwrap_or_else(|| panic!("{text} was not read")) {
            Verdict::Proved => "proved",
            Verdict::Wrong(_) => "wrong",
            Verdict::CannotTell(why) => why,
            Verdict::Disagree(at) => panic!("{text} at {at}"),
        };
        assert!(if want == "not proved" { got != "proved" } else { got == want }, "{text}: {got}, not {want}");
    }
    assert_eq!(formula("d/dx x*sqrt(a^2) = a"), Some(Verdict::Wrong("a = -2.1875, x = -1.46875".into())));
}

/// Powers and numbers that no longer fit, as found by an earlier check.
#[test]
fn huge_powers_prove_nothing() {
    let p = "(32x-98)*(32x-14)*(32x-25)*(32x-6)*(32x+70)*(32x+65)*(32x-57)*(32x+84)*(32x-97)*(32x+47)";
    let sixty_four = |from: &str, times: usize| format!("{}{from}{}", "(".repeat(times), "^64)".repeat(times));
    let e = format!("{}^6", sixty_four("a", 10));
    let t = format!("{}^4", sixty_four("a", 10));
    let start = std::time::Instant::now();
    for text in [
        // The power 65,536 became 0, and these were proved
        format!("d/dx x^2 = 2x + {p}*(1 - (((x^2+10)^(-64))^64)^16)"),
        "d/dx x = 1 + (((x^2+10)^(-64))^64)^16 - (((x^2+11)^(-64))^64)^16".into(),
        "d/dx x*(((1+a^2)^(-64))^64)^16 + x*exp(900000) - x*exp(900000) = 1".into(),
        // True, and called wrong
        format!("d/dx x*((1+b)^2 - 1 - 2*b) = b^2 where b = {e}"),
        format!("d/dx x*sqrt(t^4) = t^2 where t = {t}"),
        // A crash
        format!("d/dx x*(1+t)^2 = 1+2*t+t^2 where t = {t}"),
        // Over 60 seconds
        "d/dx x = 1 + (((1/3)^64)^64)^64".into(),
    ] {
        assert_eq!(formula(&text), Some(Verdict::CannotTell(TOO_LARGE)), "{text}");
    }
    assert!(matches!(formula("d/dx x = (((1/3)^64)^64)^64"), Some(Verdict::Wrong(_))));
    assert!(start.elapsed().as_secs() < 30);
}

#[test]
fn planted_errors_are_wrong() {
    for (text, wrong) in [
        ("d/dx sin(a*x)", "cos(a*x)"),
        ("d/dx a*x", "a + x"),
        ("d/dx x^25", "24*x^24"),
        ("d/dx exp(x^2)", "exp(x^2)"),
        ("d/dx log(x^2)", "1/x^2"),
        ("d/dx x*a + x", "a"),
        ("d/dx x*sin(x)", "cos(x)"),
        ("d/dx sqrt(x)", "1/sqrt(x)"),
        ("d/dx tan(x)", "1/cos(x)"),
        ("d/dx cos(x)", "sin(x)"),
    ] {
        let mut r = run(text, &DEFAULT_LIMITS);
        let q = read(wrong).unwrap();
        // the wrong answer's rows, in this arena
        let base = r.a.kind.len() as u32;
        let wrong_row = copy(&q.arena, q.left, &mut r.a);
        assert!(wrong_row >= base);
        assert!(matches!(answer(text, &r.a, wrong_row), Some(Verdict::Wrong(_))), "{text}");
        let i = (0..r.t.kind.len()).rev().find(|&i| r.t.kind[i] == K_DERIVED).unwrap();
        r.t.outs[i][0] = wrong_row;
        assert_eq!(check_trace(&r.a, &r.t, &r.c), V_WRONG, "{text}: a row");
        r.t.outs[0][0] = wrong_row;
        r.c.result[0] = wrong_row;
        assert_eq!(check_trace(&r.a, &r.t, &r.c), V_WRONG, "{text}: all of it");
    }
    let mut r = run("d/dx x^3 + x", &DEFAULT_LIMITS);
    let i = r.t.kind.iter().position(|&k| k == K_DERIVED).unwrap();
    r.t.ins[i][2] += 1;
    assert_eq!(check_trace(&r.a, &r.t, &r.c), V_WRONG, "the rule's name");
}

fn copy(from: &Arena, v: u32, to: &mut Arena) -> u32 {
    if expr_kind(from, v).is_none() {
        return push_text(to, &value_text(from, v)).unwrap();
    }
    let parts: Vec<u32> = expr_parts(from, v).iter().map(|&p| copy(from, p, to)).collect();
    push_node(to, from.num[v as usize], from.den[v as usize], &parts)
}

#[test]
fn stopped_anywhere_and_replayed() {
    let text = "d/dx a*x^3*sin(2x) + exp(x/3)/(x+a)";
    let whole = run(text, &DEFAULT_LIMITS);
    let again = run(text, &DEFAULT_LIMITS);
    assert_eq!(serialise(&whole.a, &whole.t, &whole.c), serialise(&again.a, &again.t, &again.c));
    for max_steps in 0..whole.t.kind.len() as u32 {
        let r = run(text, &Limits { max_steps, ..DEFAULT_LIMITS });
        assert_ne!(check_trace(&r.a, &r.t, &r.c), V_WRONG, "{max_steps}");
    }
}
