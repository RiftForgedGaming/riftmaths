//! `math_tool_server`: its answers, refusals, labels and limits.

use riftmaths::gen::{generate_expr, generate_matrix, splitmix64, SPLIT_ALL};
use riftmaths::tool::*;
use riftmaths::units::{unit_factor, UNIT_NAMES};

fn shell(args: &[&str]) -> Reply {
    let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    read_args(&args).map_or_else(|e| refused(&e), |ask| answer(&ask))
}

fn line(text: &str) -> String {
    let (id, ask) = read_line(text.as_bytes());
    ask.map_or_else(|e| refused(&e), |ask| answer(&ask)).json(&id)
}

fn eval(text: &str) -> Reply {
    shell(&["eval", text])
}

#[track_caller]
fn proved(r: &Reply, want: &str) {
    assert_eq!(r.get("answer").or(r.get("error")).unwrap(), want);
    assert_eq!((r.get("ok"), r.get("proved"), r.get("verdict")), (Some("true".into()), Some("true".into()), Some("proved".into())));
}

#[test]
fn expressions() {
    for (text, want, read) in [
        ("1/3 + 1/6", "1/2", "((1 / 3) + (1 / 6))"),
        ("(1/3 + 0.25) * 12^2", "84", "(((1 / 3) + (25 / 100)) * (12 ^ 2))"),
        ("(-2)^2", "4", "((-2) ^ 2)"),
        ("0 - 2^2", "-4", "(0 - (2 ^ 2))"),
        ("2 - 3^2", "-7", "(2 - (3 ^ 2))"),
        ("-0.5", "-1/2", "((-5) / 10)"),
        ("3-0.5", "5/2", "(3 - (5 / 10))"),
        ("3--0.5", "7/2", "(3 - ((-5) / 10))"),
        ("2*-0.5", "-1", "(2 * ((-5) / 10))"),
        ("2.0^2", "4", "(2 ^ 2)"),
        ("2^2.0", "4", "(2 ^ 2)"),
        ("2^3^2", "512", "(2 ^ (3 ^ 2))"),
        ("6/2*3", "9", "((6 / 2) * 3)"),
        ("007", "7", "7"),
        ("0^0", "1", "(0 ^ 0)"),
        ("-0", "0", "0"),
        ("-1/2^2", "-1/4", "((-1) / (2 ^ 2))"),
    ] {
        let r = eval(text);
        proved(&r, want);
        assert_eq!(r.get("read").unwrap(), read, "{text}");
        // the other way of asking gives the same reply
        assert_eq!(line(&format!("{{\"id\":7,\"tool\":\"math_eval\",\"expr\":\"{text}\"}}")), r.json("7"));
    }
}

/// Each with the sentence that says what to write instead.
#[test]
fn refusals() {
    for (texts, say) in [
        (&["-2^2", "-2 ^2", "3--2^2", "2*-3^2", "1/-2^2", "2^-3^2", "-2.0^2", "3 * -2^2", "5 - -2^2", "(-2^2)"][..], "minus before a power"),
        (&["-(1/2)", "2*-(3+4)", "- (1)"], "0 - ("),
        (&["1.5^2", "(1/2)^2", "2^-1", "2^0.5", "2^(1/2)"], "whole number"),
        (&["2 3", "2(3)", "(1+2)3", "(2)(3)", "1 1/2", "8/2(4)"], "write * between"),
        (&["+2", "2*+3"], "plus"),
        (&["--2", "1---2"], "two minus signs"),
        (&["1,000"], "without commas"),
        (&[".5", "-.5", "1.", "1.2.3"], "0.5"),
        (&["1e3", "1E3"], "10^3"),
        (&["2**3"], "^"),
        (&["2×3"], "write *"),
        (&["6÷2"], "write /"),
        (&["5−2"], "write -"),
        (&["50%"], "/100"),
        (&["5!", "x", "sqrt(2)", "pi", "2 m", "=", "[1]", "\u{7}"], "cannot read"),
        (&["- 2"], "next to its number"),
        (&["2+", "", "  ", "()", "*2", "2*/3", "-", "(2+)"], "a number is missing"),
        (&["(2"], "never closed"),
        (&["2)"], "no bracket to close"),
    ] {
        for text in texts {
            let r = eval(text);
            assert!(r.get("error").unwrap_or_default().contains(say), "{text}: {}", r.lines());
            assert_eq!((r.get("ok"), r.get("proved"), r.get("answer")), (Some("false".into()), Some("false".into()), None), "{text}");
        }
    }
}

#[test]
fn maths_errors_are_answers() {
    for (r, say) in [
        (eval("1/(2-2)"), "division by zero"),
        (shell(&["matrix", "inv", "[[1,2],[2,4]]"]), "no inverse"),
        (shell(&["matrix", "add", "[[1]]", "[[1,2]]"]), "sizes"),
        (shell(&["matrix", "det", "[[1,2]]"]), "square"),
    ] {
        assert!(r.get("error").unwrap().contains(say), "{}", r.lines());
        assert_eq!((r.get("ok").unwrap().as_str(), r.get("verdict").unwrap().as_str()), ("false", "error confirmed"));
    }
    assert_eq!(eval("9^9^9").get("verdict").unwrap(), "not checked");
}

#[test]
fn matrices() {
    for (args, want) in [
        (&["add", "[[1,2],[3,4]]", "[[1,1],[1,0.5]]"][..], "[[2,3],[4,9/2]]"),
        (&["mul", "[[1,2],[3,4]]", "[[0,1],[1,0]]"], "[[2,1],[4,3]]"),
        (&["transpose", "[[1,6/4,3]]"], "[[1],[3/2],[3]]"),
        (&["rref", "[[2,4],[1,2]]"], "[[1,2],[0,0]]"),
        (&["rank", "[[2,4],[1,2]]"], "1"),
        (&["det", "[ [1, 2], [3, 1/2] ]"], "-11/2"),
        (&["inv", "[[2,0],[0,4]]"], "[[1/2,0],[0,1/4]]"),
        (&["solve", "[[2,1],[1,3]]", "[[3],[5]]"], "[[4/5],[7/5]]"),
        (&["solve", "[[1,1]]", "[[2]]"], "[[2],[0]]"),
        (&["solve", "[[0]]", "[[1]]"], "no solution"),
    ] {
        let mut all = vec!["matrix"];
        all.extend(args);
        let r = shell(&all);
        proved(&r, want);
        let ms: Vec<String> = args[1..].iter().map(|m| format!("\"{m}\"")).collect();
        assert_eq!(line(&format!("{{\"tool\":\"math_matrix\",\"op\":\"{}\",\"matrices\":[{}]}}", args[0], ms.join(","))), r.json("null"));
    }
    let s = |a: &str, b: &str| shell(&["matrix", "solve", a, b]);
    assert_eq!(s("[[1,1]]", "[[2]]").get("outcome").unwrap(), "infinite");
    assert_eq!(s("[[1,1]]", "[[2]]").get("null_space").unwrap(), "[[-1],[1]]");
    assert_eq!(s("[[0]]", "[[1]]").get("outcome").unwrap(), "none");
    assert_eq!(s("[[2]]", "[[1]]").get("outcome").unwrap(), "unique");
    assert_eq!(shell(&["matrix", "rref", "[[2,4],[1,2]]"]).get("rank").unwrap(), "1");
    assert_eq!(shell(&["matrix", "transpose", "[[1,234]]"]).get("read").unwrap(), "transpose [[1,234]]");
    for bad in ["[[1 -2]]", "[[1+2]]", "[[1],[2,3]]", "[1,2]", "[[1,2]", "[[]]", "[]", "", "[[1,,2]]", "[[1]] x", "[[1/0]]", "[[a]]", "[[1]][[2]]", "[[--1]]"] {
        assert_eq!(shell(&["matrix", "det", bad]).get("ok").unwrap(), "false", "{bad}");
    }
    for args in [&["matrix", "det"][..], &["matrix", "det", "[[1]]", "[[1]]"], &["matrix", "POLY_GCD", "[[1]]"], &["matrix", "eig", "[[1]]"]] {
        assert_eq!(shell(args).get("ok").unwrap(), "false", "{args:?}");
    }
}

/// The five factors by hand: 1 in = 25.4 mm, 1 ft = 12 in = 304.8 mm.
#[test]
fn units() {
    assert_eq!(UNIT_NAMES, ["mm", "cm", "m", "in", "ft"]);
    assert_eq!([0, 1, 2, 3, 4].map(|u| unit_factor(u).unwrap()), [(1, 1), (10, 1), (1000, 1), (127, 5), (1524, 5)]);
    for (value, from, to, want, read) in [
        ("1", "in", "mm", "127/5", "1 in to mm"),
        ("1", "ft", "mm", "1524/5", "1 ft to mm"),
        ("5", "ft", "mm", "1524", "5 ft to mm"),
        ("1", "m", "cm", "100", "1 m to cm"),
        ("25.4", "mm", "in", "1", "127/5 mm to in"),
        ("-1/2", "ft", "in", "-6", "-1/2 ft to in"),
        ("0", "m", "ft", "0", "0 m to ft"),
    ] {
        let r = shell(&["units", value, from, to]);
        proved(&r, want);
        assert_eq!(r.get("read").unwrap(), read);
        assert_eq!(line(&format!("{{\"tool\":\"math_units\",\"from\":\"{from}\",\"to\":\"{to}\",\"value\":\"{value}\"}}")), r.json("null"));
    }
    assert!(line(r#"{"tool":"math_units","value":2.5,"from":"cm","to":"mm"}"#).contains(r#""answer":"25""#));
    for (v, f, t) in [("1", "kg", "mm"), ("1", "mm", "yd"), ("1e3", "mm", "m"), ("x", "mm", "m"), ("", "mm", "m"), ("1", "MM", "m")] {
        assert_eq!(shell(&["units", v, f, t]).get("ok").unwrap(), "false", "{v} {f} {t}");
    }
}

#[test]
fn decimals_are_cut_not_rounded() {
    let (n, z) = (|k: usize| "9".repeat(k), |k: usize| "0".repeat(k));
    for (text, want, exact) in [
        ("1/3", format!("0.{}", "3".repeat(30)), "false"),
        ("0-2/3", format!("-0.{}", "6".repeat(30)), "false"),
        ("1/8", "0.125".into(), "true"),
        ("100", "100".into(), "true"),
        ("0", "0".into(), "true"),
        ("10^60", "1e60".into(), "true"),
        ("1/10^40", "1e-40".into(), "true"),
        ("10^29+1/3", format!("1{}", z(29)), "false"),
        ("10^30-1", n(30), "true"),
        ("10^31-1", format!("9.{}e30", n(29)), "false"),
        ("1/7/10^9", "1.42857142857142857142857142857e-10".into(), "false"),
        ("2000/3", format!("666.{}", "6".repeat(27)), "false"),
        ("1/999999", "0.00000100000100000100000100000100000".into(), "false"),
        ("7^1100/7^1099", "7".into(), "true"),
        ("10^3000", "1e3000".into(), "true"),
    ] {
        let r = eval(text);
        assert_eq!((r.get("decimal"), r.get("decimal_exact").as_deref()), (Some(want), Some(exact)), "{text}: {}", r.lines());
    }
}

/// A pass that is not a proof says so: here a rank past the checker's 64 primes.
#[test]
fn a_residue_check_is_never_called_proved() {
    let row = |c: &str| format!("[{}]", vec![c; 32].join(","));
    let r = shell(&["matrix", "rank", &format!("[{},{}]", row(&format!("1/1{}", "0".repeat(37))), row("0"))]);
    assert_eq!((r.get("answer").as_deref(), r.get("proved").as_deref()), (Some("1"), Some("false")), "{}", r.lines());
    assert_eq!(r.get("verdict").unwrap(), "checked by residues only");
}

#[test]
fn json_lines() {
    for (text, id, say) in [
        (r#"{"id":"a\"b","tool":"math_eval","expr":"1"}"#, r#""a\"b""#, r#""answer":"1""#),
        (r#" { "expr" : "2*3" , "tool" : "math_eval" , "id" : -1.5e3 } "#, "-1.5e3", r#""answer":"6""#),
        ("\u{feff}{\"tool\":\"math_eval\",\"expr\":\"1\"}\r", "null", r#""answer":"1""#),
        (r#"{"id":3,"tool":"math_eval"}"#, "3", "missing"),
        (r#"{"id":3,"tool":"math_eval","expr":"1","x":"2"}"#, "3", "unknown field"),
        (r#"{"id":3,"tool":"math_eval","expr":"1","expr":"2"}"#, "3", "twice"),
        (r#"{"id":3,"tool":"POLY_GCD","expr":"1"}"#, "3", "unknown tool"),
        (r#"{"id":3,"tool":"math_eval","expr":1}"#, "3", "must be text"),
        (r#"{"id":3,"tool":"math_matrix","op":"det","matrices":"[[1]]"}"#, "3", "must be a list"),
        (r#"{"id":{"a":1},"tool":"math_eval","expr":"1"}"#, "null", "JSON"),
        (r#"{"id":3,"tool":"math_matrix","op":"det","matrices":[[1]]}"#, "null", "JSON"),
        (r#"{"tool":"math_eval","expr":"2\^3"}"#, "null", "JSON"),
        (r#"{"tool":"math_eval","expr":"1"} {}"#, "null", "JSON"),
        (r#"{"tool":"math_eval","expr":"1",}"#, "null", "JSON"),
        (r#"{"id":01,"tool":"math_eval","expr":"1"}"#, "null", "JSON"),
        ("[[[[", "null", "JSON"),
        ("", "null", "JSON"),
    ] {
        let r = line(text);
        assert!(r.starts_with(&format!("{{\"id\":{id},")) && r.contains(say), "{text}\n{r}");
    }
    let (id, ask) = read_line(b"{\"tool\":\"math_eval\",\"expr\":\"\xff\"}");
    assert!(id == "null" && ask.is_err());
}

/// The program's exit codes: 0 is a proved answer, and nothing else.
#[test]
fn exit_codes() {
    let code = |args: &[&str]| std::process::Command::new(env!("CARGO_BIN_EXE_math_tool_server")).args(args).output().unwrap().status.code();
    assert_eq!(code(&["eval", "1/3 + 1/6"]), Some(0));
    assert_eq!(code(&["eval", "1/0"]), Some(1));
    assert_eq!(code(&["eval", "-2^2"]), Some(1));
    assert_eq!(code(&["eval", "1", "+", "2"]), Some(2));
    // right, but nested deeper than the checker reads
    let deep = vec!["1"; 130].join("^");
    assert_eq!((eval(&deep).get("answer").as_deref(), eval(&deep).get("proved").as_deref()), (Some("1"), Some("false")));
    assert_eq!(code(&["eval", &deep]), Some(3));
}

/// At each limit and one past it.
#[test]
fn limits() {
    let ok = |r: Reply| r.get("ok").unwrap() == "true";
    let sum = |n: usize| vec!["1"; n + 1].join("+");
    proved(&eval(&sum(MAX_OPERATORS)), &(MAX_OPERATORS + 1).to_string());
    // the deepest question the checker is given
    proved(&eval(&vec!["0.5"; MAX_OPERATORS + 1].join("-")), &format!("-{}/2", MAX_OPERATORS - 1));
    assert!(!ok(eval(&sum(MAX_OPERATORS + 1))));
    let nest = |n: usize| format!("{}1{}", "(".repeat(n), ")".repeat(n));
    assert!(ok(eval(&nest(64))) && !ok(eval(&nest(65))) && !ok(eval(&nest(30_000))));
    let n = |k: usize| "9".repeat(k);
    assert!(ok(eval(&n(200))) && !ok(eval(&n(201))));
    assert!(ok(eval(&format!("0.{}", n(199)))) && !ok(eval(&format!("0.{}", n(200)))));
    let m = |r: usize, c: &str| format!("[{}]", vec![format!("[{c}]"); r].join(","));
    let rank = |m: &str| shell(&["matrix", "rank", m]);
    assert!(ok(rank(&m(32, "1"))) && !ok(rank(&m(33, "1"))));
    assert!(ok(rank(&m(1, &n(200)))) && !ok(rank(&m(1, &n(201)))));
    assert!(ok(rank(&m(1, &format!("{}/7", n(38))))) && !ok(rank(&m(1, &format!("{}/7", n(39))))));
}

/// Any line at all gets one reply, and nothing panics.
#[test]
fn garbage_gets_a_reply() {
    let mut s = 1u64;
    let good = [
        r#"{"id":4,"tool":"math_numeric","fn":"cross_entropy","logits":"2 1 0","inputs":"exact","target":0,"got":"0.4076","got_as":"rounded","format":"f32"}"#,
        r#"{"id":1,"tool":"math_eval","expr":"(1/3 + 0.25) * 12^2 - -5"}"#,
        r#"{"id":2,"tool":"math_matrix","op":"solve","matrices":["[[1,2],[3,1/2]]","[[1],[0.5]]"]}"#,
        r#"{"id":3,"tool":"math_units","value":"5/2","from":"ft","to":"mm"}"#,
    ];
    let soup: Vec<char> = "0123456789.+-*/() ,[]{}\"\\:eux√−é".chars().collect();
    for k in 0..100_000usize {
        let mut cs: Vec<char> = good[k % 4].chars().collect();
        for _ in 0..splitmix64(&mut s) % 4 {
            let at = splitmix64(&mut s) as usize % cs.len();
            let c = soup[splitmix64(&mut s) as usize % soup.len()];
            match splitmix64(&mut s) % 3 {
                0 => cs[at] = c,
                1 => cs.insert(at, c),
                _ => drop(cs.remove(at)),
            }
        }
        if k % 5 == 0 {
            cs.truncate(splitmix64(&mut s) as usize % cs.len());
        }
        if k % 7 == 0 {
            cs = (0..splitmix64(&mut s) % 30).map(|_| soup[splitmix64(&mut s) as usize % soup.len()]).collect();
            assert!(eval(&cs.iter().collect::<String>()).get("ok").is_some());
        }
        let text: String = cs.iter().collect();
        let r = line(&text);
        assert!(r.starts_with("{\"id\":") && r.ends_with('}') && !r.contains('\n'), "{text}\n{r}");
    }
}

/// At least 99% of the generator's expression and matrix problems come back proved.
#[test]
#[ignore]
fn generated_problems() {
    let (mut all, mut good, mut rest) = (0, 0, std::collections::BTreeMap::new());
    let mut take = |r: Reply| {
        all += 1;
        if r.get("proved").unwrap() == "true" {
            good += 1;
        } else {
            *rest.entry(r.get("error").or(r.get("verdict")).unwrap()).or_insert(0) += 1;
        }
    };
    for t in &generate_expr(1, 1_000, SPLIT_ALL).a_text {
        take(eval(t));
    }
    let p = generate_matrix(1, 1_000);
    let m = |cells: &[String], cols: u32| format!("[{}]", cells.chunks(cols.max(1) as usize).map(|r| format!("[{}]", r.join(","))).collect::<Vec<_>>().join(","));
    for i in 0..1_000 {
        let op = MATRIX_OPS.iter().find(|o| o.1 == p.family[i]).unwrap();
        let mut args = vec!["matrix".to_string(), op.0.to_string(), m(&p.a_cells[i], p.a_cols[i])];
        if op.2 == 2 {
            args.push(m(&p.b_cells[i], p.b_cols[i]));
        }
        take(read_args(&args).map_or_else(|e| refused(&e), |a| answer(&a)));
    }
    println!("{good} of {all} proved; the rest: {rest:?}");
}

/// The slowest questions the limits allow, slowest first.
#[test]
#[ignore]
fn slowest_questions() {
    let mut s = 5u64;
    let mut num = |d: usize| (0..d).map(|_| char::from(b'1' + (splitmix64(&mut s) % 9) as u8)).collect::<String>();
    let mut asks: Vec<Vec<String>> = Vec::new();
    // dense, diagonal, and one full row above a diagonal
    for (op, _, arity) in MATRIX_OPS {
        for n in [2usize, 5, 12, 32] {
            for (d, over) in [(1, false), (20, false), (200, false), (3, true), (19, true), (38, true)] {
                for fill in 0..3 {
                    let mut m = || {
                        let mut cell = |i: usize, j: usize| match (fill, i == j, i) {
                            (0, _, _) | (_, true, _) | (2, _, 0) if over => format!("{}/{}", num(d), num(d)),
                            (0, _, _) | (_, true, _) | (2, _, 0) => num(d),
                            _ => "0".to_string(),
                        };
                        let rows: Vec<String> = (0..n).map(|i| format!("[{}]", (0..n).map(|j| cell(i, j)).collect::<Vec<_>>().join(","))).collect();
                        format!("[{}]", rows.join(","))
                    };
                    let mut args = vec!["matrix".to_string(), op.to_string(), m()];
                    args.extend((1..arity).map(|_| m()));
                    asks.push(args);
                }
            }
        }
    }
    let f = "((10^9000+1)/10^9000)";
    for e in [
        (1..=125).map(|i| format!("1/{i}")).collect::<Vec<_>>().join("+"),
        (0..125).map(|_| format!("{}/{}", num(100), num(100))).collect::<Vec<_>>().join("+"),
        (0..MAX_OPERATORS).map(|_| format!("0.{}", num(199))).collect::<Vec<_>>().join("+"),
        vec![num(200); MAX_OPERATORS].join("*"),
        vec!["10^9000"; 125].join("+"),
        format!("10^9000{}", "*1".repeat(240)),
        format!("10^9000{}", "/1".repeat(240)),
        format!("1/10^5000{}", "*1".repeat(240)),
        format!("1/10^3000{}", "+0".repeat(240)),
        format!("{f}{}", "*1".repeat(3)),
        format!("{f}{}", "+1".repeat(240)),
        vec!["(10^4900+1)/10^4900"; 60].join("+"),
        vec!["(10^900+1)/10^900"; 60].join("*"),
        "(10^9000+1)/(10^8999*7)".to_string(),
        "(10^9000-1)/(10^9000+1)".to_string(),
        format!("{}/0", vec!["1/7^300"; 80].join("+")),
    ] {
        asks.push(vec!["eval".into(), e]);
    }
    let mut out: Vec<(f64, String)> = Vec::new();
    for args in asks.iter().filter(|a| a.iter().map(String::len).sum::<usize>() < 64 * 1024) {
        let t = std::time::Instant::now();
        let r = read_args(args).map_or_else(|e| refused(&e), |a| answer(&a));
        let text: String = args.join(" ").chars().take(60).collect();
        out.push((t.elapsed().as_secs_f64(), format!("{text}: {}", r.get("error").or(r.get("verdict")).unwrap())));
    }
    out.sort_by(|a, b| b.0.total_cmp(&a.0));
    println!("{} questions", out.len());
    for (t, text) in &out[..12] {
        println!("{t:.2} s  {text}");
    }
    assert!(out[0].0 < 10.0);
}
