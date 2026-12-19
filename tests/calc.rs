//! How expressions are read, and their fixed form.

use riftmaths::calc::notation::{read, Question};
use riftmaths::calc::*;
use riftmaths::check::calc::{answer, Verdict};
use riftmaths::check::{check_call, V_PASS, V_WRONG};
use riftmaths::engine::{call, Limits, DEFAULT_LIMITS};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, serialise, trace_new, NO_VALUE};
use riftmaths::value::*;

fn form_with(text: &str, limits: &Limits) -> (Result<String, u8>, Vec<u8>, usize) {
    let Question { mut arena, left, .. } = read(text).unwrap_or_else(|e| panic!("{text}: {e}"));
    let (mut t, mut c) = (trace_new(), calls_new());
    call(OP_EXPR_FORM, [left, NO_VALUE, NO_VALUE], &mut arena, &mut t, &mut c, limits);
    let r = if c.status[0] == ERR_NONE { Ok(value_text(&arena, c.result[0])) } else { Err(c.status[0]) };
    let v = check_call(OP_EXPR_FORM, c.args[0], c.result[0], c.aux[0], c.status[0], &arena);
    assert!(v != V_WRONG && (r.is_ok() || v != V_PASS), "{text}");
    if r.is_ok() {
        // the checker reads the text for itself
        let v = answer(text, &arena, c.result[0]);
        assert!(matches!(v, Some(Verdict::Proved | Verdict::CannotTell(_))), "{text}: {v:?}");
    }
    (r, serialise(&arena, &t, &c), t.kind.len())
}

fn form(text: &str) -> Result<String, u8> {
    form_with(text, &DEFAULT_LIMITS).0
}

#[test]
fn one_fixed_form() {
    for (texts, want) in [
        (&["x + a", "a + x", "(a) + (x)", "0 + a + x*1", "x - (-a)", "2*(x+a) - (x+a)"][..], "a + x"),
        (&["2x", "x*2", "x + x", "4x/2", "x/0.5", "6x - 4*x"], "2*x"),
        (&["x^2*x^3", "x^5", "(x^(-5))^(-1)", "x^6/x"], "x^5"),
        (&["1/2 + 0.25", "3/4", "0.75", "1.5 - 3/4", "(4/3)^(-1)"], "3/4"),
        (&["x/x", "sin(x)/sin(x)"], "1"),
        (&["x - x", "0*x", "sin(x+a) - sin(a+x)"], "0"),
        (&["-x^2", "-(x^2)", "0 - x*x"], "-x^2"),
        (&["(2x)^3", "8x^3"], "8*x^3"),
        (&["(a/b)^(-2)", "b^2/a^2", "(b/a)^2"], "b^2/a^2"),
        (&["x/(2y)", "0.5*x/y", "(1/2)*x*y^(-1)"], "x/(2*y)"),
        (&["2(x+1)", "(1+x)*2"], "2*(x + 1)"),
        (&["ln(x)", "log(x)"], "log(x)"),
        (&["exp(a+b)*exp(b+a)", "exp(b+a)^2"], "exp(a + b)^2"),
        (&["z_2 - z_10 - z", "-z - z_10 + z_2"], "-z + z_2 - z_10"),
        (&["exp(z)/(exp(z)+a)", "exp(z)*(a+exp(z))^(-1)"], "exp(z)/(a + exp(z))"),
        (&["1/x - 3/x^2"], "-3/x^2 + 1/x"),
        (&["p*(1-p) where p = a/b, b = 2c", "a/(2c)*(1-a/(2*c))"], ""),
    ] {
        for text in texts {
            let got = form(text).unwrap();
            assert!(got == want || want.is_empty(), "{text} gives {got}, not {want}");
            assert_eq!(got, form(texts[0]).unwrap(), "{text}");
            // the printed form reads back to itself
            assert_eq!(form(&got).as_ref(), Ok(&got), "{text}");
        }
    }
}

/// Random expressions, with each sum and product written in either order.
fn random(seed: &mut u64, depth: u32) -> (String, String) {
    let mut draw = |n: u64| {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (*seed >> 33) % n
    };
    let pick = draw(if depth == 0 { 3 } else { 10 });
    let (k, f) = (draw(5) + 2, FUNCTIONS[draw(6) as usize]);
    if pick < 3 {
        let t = ["x", "a", "z_1", "2", "0.5", "7"][(pick * 2 + k % 2) as usize].to_string();
        return (t.clone(), t);
    }
    let (a, a2) = random(seed, depth - 1);
    if pick == 3 {
        return (format!("({a})^{k}"), format!("({a2})^{k}"));
    }
    if pick == 4 {
        return (format!("{f}({a})"), format!("{f}({a2})"));
    }
    let (b, b2) = random(seed, depth - 1);
    match pick {
        5 | 6 => (format!("({a}) + ({b})"), format!("({b2}) + ({a2})")),
        7 => (format!("({a}) - ({b})"), format!("-({b2}) + ({a2})")),
        8 => (format!("({a})*({b})"), format!("({b2})*({a2})")),
        _ => (format!("({a})/({b})"), format!("({b2})^(-1)*({a2})")),
    }
}

#[test]
fn the_form_does_not_depend_on_the_order_and_reads_back() {
    let (mut seed, mut done, mut refused) = (1, 0, 0);
    while done < 600 {
        let (text, other) = random(&mut seed, 4);
        let Ok(q) = read(&text) else { continue };
        done += 1;
        let got = form(&text);
        refused += got.is_err() as u32;
        assert_eq!(got, form(&other), "{text}");
        assert_eq!(got, form(&q.read()), "{text} was read as {}", q.read());
        if let Ok(f) = got {
            // a form can be a little longer than what was typed
            if read(&f).is_ok() {
                assert_eq!(form(&f), Ok(f.clone()), "{text}");
            }
        }
    }
    assert!(refused < 120, "{refused}");
}

#[test]
fn errors_come_before_anything_hides_them() {
    for text in ["0/(x-x)", "1/(x-x)", "0*(1/(a-a))", "(1/(x-x))^(-1)", "sin(0^(-1))", "1/0"] {
        assert_eq!(form(text), Err(ERR_DIV_BY_ZERO), "{text}");
    }
    for text in ["(x^64)^64", "x^64*x", "(x^(-64))^2"] {
        assert_eq!(form(text), Err(ERR_TOO_LARGE), "{text}");
    }
    assert_eq!(form("(a+b+c+d+f+g+h+x)^64").unwrap(), "(a + b + c + d + f + g + h + x)^64");
}

#[test]
fn what_is_refused_says_why() {
    let many = |n: usize, t: &str, by: &str| vec![t; n].join(by);
    let cases: Vec<(String, &str)> = [
        ("e^x", "e is not read as a letter: write exp(1), or exp(x) for a power of e"),
        ("a*X", "X is not read: letters are small"),
        ("ab", "ab is not known: for a product, write a*b"),
        ("z_01", "z_01: a letter's number is 0 to 999"),
        ("z_", "z_: a letter's number is 0 to 999"),
        ("x(x+1)", "a product needs a *, or a fraction its brackets, before ("),
        ("x^2 sin(x)", "a product needs a *, or a fraction its brackets, before sin"),
        ("(x)(a)", "a product needs a *, or a fraction its brackets, before ("),
        ("1/2x", "a product needs a *, or a fraction its brackets, before x"),
        ("2 3", "a product needs a *, or a fraction its brackets, before 3"),
        ("2^3x", "a product needs a *, or a fraction its brackets, before x"),
        ("-2^2", "-2^ can be read two ways: write (-2)^ or 0 - 2^"),
        ("x^2^3", "a power of a power needs brackets"),
        ("x^-1", "a negative power needs brackets: x^(-1)"),
        ("x^0", "a power is a whole number from 1 to 64, or (-1) to (-64): for others write sqrt(x) or exp(x*log(a))"),
        ("x^65", "a power is a whole number from 1 to 64, or (-1) to (-64): for others write sqrt(x) or exp(x*log(a))"),
        ("x^(1/2)", "a power is a whole number from 1 to 64, or (-1) to (-64): for others write sqrt(x) or exp(x*log(a))"),
        ("2^x", "a power is a whole number from 1 to 64, or (-1) to (-64): for others write sqrt(x) or exp(x*log(a))"),
        ("x*-1", "a minus sign here needs brackets"),
        ("x--1", "a minus sign here needs brackets"),
        ("x +", "something is missing at the end"),
        ("", "something is missing at the end"),
        ("(x", "a ( is never closed"),
        ("x)", "a ) was never opened"),
        ("()", "something is missing before )"),
        ("sin x", "sin needs brackets: sin(x)"),
        (".5", "write 0.5, not .5"),
        ("5.", "a digit must follow the decimal point"),
        ("x % 2", "% is not read"),
        ("x = x", "only a derivative can be compared: write d/dx before it"),
        ("d/dx x = 1 = 1", "there is more than one ="),
        ("x + d/dx", "dx is not known: for a product, write d*x"),
        ("d/dx x where x = 2", "x varies, so `where` can't give it a meaning"),
        ("a where a = 1, a = 2", "a has two meanings"),
        ("a where a = a + 1", "a meaning may only use letters whose meaning comes after it, not a"),
        ("a where b = 1, a = b", "a meaning may only use letters whose meaning comes after it, not b"),
        ("a where", "after `where` write p = ..., q = ..."),
        ("a where b", "after `where` write p = ..., q = ..."),
        ("a where b = 1 where c = 2", "there is more than one `where`"),
    ]
    .map(|(t, why)| (t.to_string(), why))
    .into_iter()
    .chain([
        (many(31, "x", "+"), "more than 60 parts"),
        (format!("d/dx x = {}", many(301, "x", "+")), "more than 600 parts"),
        (format!("{}x{}", "(".repeat(65), ")".repeat(65)), "too many brackets inside each other"),
        ("9".repeat(201), "a number has more than 200 digits"),
        ((0..17).map(|i| format!("z_{i}")).collect::<Vec<_>>().join("+"), "more than 16 letters"),
        ((0..17).map(|i| format!("sin({i})")).collect::<Vec<_>>().join("+"), "functions of more than 16 different things"),
        // twice as long with every letter
        (format!("a where {}", ('a'..='d').chain('f'..='v').map(|c| format!("{c} = {0}*{0}", if c == 'd' { 'f' } else { (c as u8 + 1) as char })).collect::<Vec<_>>().join(", ")), "more than 600 parts"),
    ])
    .collect();
    for (text, why) in cases {
        assert_eq!(read(&text).err().as_deref(), Some(why), "{text}");
    }
    for text in [many(30, "x", "+"), format!("d/dx x = {}", many(300, "x", "+")), format!("{}x{}", "(".repeat(64), ")".repeat(64)), "x^64 + x^(-64)".into()] {
        assert!(read(&text).is_ok(), "{text}");
    }
}

#[test]
fn how_it_was_read() {
    for (text, want) in [
        ("d/dz -log(p) = p - 1 where p = exp(z)/(exp(z)+a)", "d/dz (-log(exp(z)/(exp(z) + a))) = (exp(z)/(exp(z) + a)) - 1"),
        ("d/dz p*q where q = 2z", "d/dz (p*(2*z))"),
        ("a - b - c", "a - b - c"),
        ("a - b*c^2/3", "a - ((b*c^2)/3)"),
        ("a/b*c/(d+f)", "(a*c)/(b*(d + f))"),
        ("-(2)^2", "-(2^2)"),
    ] {
        assert_eq!(read(text).unwrap().read(), want);
    }
}

#[test]
fn f6_is_the_longest_formula_and_fits() {
    let s = "(exp(z_1)+exp(z_2)+exp(z_3))";
    let f6 = format!("d/dz_1 -t_1*log(exp(z_1)/s) - t_2*log(exp(z_2)/s) - t_3*log(exp(z_3)/s) = (t_1+t_2+t_3)*exp(z_1)/s - t_1 where s = {s}");
    assert!(read(&f6).is_ok(), "{:?}", read(&f6).err());
}

#[test]
fn malformed_rows_are_refused_and_can_be_written() {
    let build: [fn(&mut Arena) -> u32; 8] = [
        |a| push_node(a, E_SUM, 0, &[]),
        |a| push_node(a, E_SUM, 0, &[1, 0]),
        |a| push_node(a, E_LETTER, 0, &[0]),
        |a| push_node(a, E_POWER, 0, &[0]),
        |a| push_node(a, E_POWER, 65, &[0]),
        |a| push_node(a, E_FUNCTION + 6, 0, &[0]),
        |a| push_node(a, u32::MAX, 0, &[0]),
        |a| push_mat(a, 1, 1, &[0]),
    ];
    for (i, b) in build.iter().enumerate() {
        let mut a = arena_new();
        push_i128(&mut a, 3);
        let v = b(&mut a);
        let (mut t, mut c) = (trace_new(), calls_new());
        call(OP_EXPR_FORM, [v, NO_VALUE, NO_VALUE], &mut a, &mut t, &mut c, &DEFAULT_LIMITS);
        assert_eq!(c.status[0], ERR_BAD_ARG, "{i}");
        value_text(&a, v);
    }
    // x + x, with each x the sum before it
    let mut a = arena_new();
    let mut v = push_node(&mut a, E_LETTER, 23, &[]);
    for _ in 0..200 {
        v = push_node(&mut a, E_SUM, 0, &[v, v]);
    }
    let (mut t, mut c) = (trace_new(), calls_new());
    call(OP_EXPR_FORM, [v, NO_VALUE, NO_VALUE], &mut a, &mut t, &mut c, &DEFAULT_LIMITS);
    assert_eq!(c.status[0], ERR_TOO_LARGE);
    assert_eq!(value_text(&a, v), "[an expression too long to write]");
}

#[test]
fn replayed_and_stopped_anywhere() {
    let text = "3x/4 + 5x/6 - (2/3)^5*a/7 + 2*a + 11/13 - 0.3";
    let (want, bytes, rows) = form_with(text, &DEFAULT_LIMITS);
    assert_eq!(form_with(text, &DEFAULT_LIMITS).1, bytes);
    for max_steps in 0..rows as u32 {
        let got = form_with(text, &Limits { max_steps, ..DEFAULT_LIMITS }).0;
        assert!(got == Err(ERR_STEP_CAP) || got == want, "{max_steps}: {got:?}");
    }
}

#[test]
fn the_deepest_expressions_fit_the_stack() {
    // 64 brackets in each of 4 meanings, each inside the next
    let deep = |c: char| format!("{}{c}{}", "(1+".repeat(64), ")".repeat(64));
    let meanings: Vec<String> = ['a', 'b', 'c', 'd', 'f'].windows(2).map(|w| format!("{} = {}", w[0], deep(w[1]))).collect();
    let text = format!("d/dx x = sin(a) where {}", meanings.join(", "));
    let q = read(&text).unwrap();
    let (mut a, mut t, mut c) = (q.arena, trace_new(), calls_new());
    call(OP_EXPR_FORM, [q.right.unwrap(), NO_VALUE, NO_VALUE], &mut a, &mut t, &mut c, &DEFAULT_LIMITS);
    assert_eq!(value_text(&a, c.result[0]), "sin(f + 256)");
    // and a row with 300 parts inside each other
    let mut v = push_node(&mut a, E_LETTER, 23, &[]);
    for _ in 0..299 {
        v = push_node(&mut a, E_FUNCTION + 2, 0, &[v]);
    }
    let x = push_node(&mut a, E_LETTER, 23, &[]);
    call(OP_DERIV, [v, x, NO_VALUE], &mut a, &mut t, &mut c, &DEFAULT_LIMITS);
    assert_ne!(check_call(OP_DERIV, c.args[1], c.result[1], c.aux[1], c.status[1], &a), V_WRONG);
    assert_eq!(c.status[1], ERR_NONE);
}
