//! `math_compare`: two `math_eval` sides and one of
//! lt le eq ge gt ne, proved true or proved false.
//! Like `tool.rs`, it drives the library through `read_args`, `read_line` and `answer`, and the binary for exit codes.

use riftmaths::tool::*;

fn shell(args: &[&str]) -> Reply {
    let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    read_args(&args).map_or_else(|e| refused(&e), |ask| answer(&ask))
}

fn line(text: &str) -> String {
    let (id, ask) = read_line(text.as_bytes());
    ask.map_or_else(|e| refused(&e), |ask| answer(&ask)).json(&id)
}

/// The statement as a command line: `compare "<left>" <op> "<right>"`.
fn cmp(left: &str, op: &str, right: &str) -> Reply {
    shell(&["compare", left, op, right])
}

/// The same statement as one JSON line, with id 1.
fn json_cmp(left: &str, op: &str, right: &str) -> String {
    line(&format!("{{\"id\":1,\"tool\":\"math_compare\",\"left\":\"{left}\",\"op\":\"{op}\",\"right\":\"{right}\"}}"))
}

const OPS: [&str; 6] = ["lt", "le", "eq", "ge", "gt", "ne"];

/// A statement decided either way: ok, `holds`, and the proof and disproof flags as gives them.
#[track_caller]
fn decided(r: &Reply, holds: bool) {
    let verdict = if holds { "proved true" } else { "proved false" };
    assert_eq!(
        (r.get("ok"), r.get("holds"), r.get("proved"), r.get("disproved"), r.get("verdict")),
        (Some("true".into()), Some(holds.to_string()), Some(holds.to_string()), Some((!holds).to_string()), Some(verdict.to_string())),
        "{}",
        r.lines()
    );
}

/// A side with no value or over a limit: not ok, no `holds`, and the error names the side.
#[track_caller]
fn refused_side(r: &Reply, side: &str) {
    assert_eq!((r.get("ok"), r.get("holds")), (Some("false".into()), None), "{}", r.lines());
    assert!(r.get("error").unwrap_or_default().contains(side), "{}", r.lines());
}

/// for every reply: a proof is only of a true statement, a disproof only of a false one, never both.
#[track_caller]
fn consistent(r: &Reply) {
    let flag = |name: &str| r.get(name).map(|v| v == "true");
    let (proved, disproved, holds) = (flag("proved"), flag("disproved"), flag("holds"));
    assert!(proved != Some(true) || holds == Some(true), "{}", r.lines());
    assert!(disproved != Some(true) || holds == Some(false), "{}", r.lines());
    assert!(!(proved == Some(true) && disproved == Some(true)), "{}", r.lines());
    if let Some(h) = holds {
        assert_eq!((proved, disproved), (Some(h), Some(!h)), "{}", r.lines());
    }
}

/// The same rules on a JSON line, where the flags are written as bare words.
#[track_caller]
fn consistent_json(s: &str) {
    assert!(!(s.contains("\"proved\":true") && !s.contains("\"holds\":true")), "{s}");
    assert!(!(s.contains("\"disproved\":true") && s.contains("\"holds\":true")), "{s}");
    assert!(!(s.contains("\"proved\":true") && s.contains("\"disproved\":true")), "{s}");
}

#[test]
fn unequal_values_left_below_right() {
    // 131328/30752 = 4104/961, about 4.2706, below 43/10 = 4.3
    for (op, holds) in [("lt", true), ("le", true), ("eq", false), ("ge", false), ("gt", false), ("ne", true)] {
        let r = cmp("131328/30752", op, "43/10");
        decided(&r, holds);
        assert!(json_cmp("131328/30752", op, "43/10").contains(&format!("\"holds\":{holds}")), "{op}");
    }
}

#[test]
fn unequal_values_left_above_right() {
    for (op, holds) in [("gt", true), ("ge", true), ("lt", false), ("le", false), ("eq", false), ("ne", true)] {
        decided(&cmp("43/10", op, "131328/30752"), holds);
    }
}

/// Exact, not rounded: 131328/30752 - 43/10 = -283/9610, and its decimal is the one `math_eval` gives for it.
#[test]
fn difference_is_exact() {
    let r = cmp("131328/30752", "le", "43/10");
    assert_eq!(r.get("difference").unwrap(), "-283/9610", "{}", r.lines());
    assert_eq!(r.get("decimal").unwrap(), "-0.0294484911550468262226847034339", "{}", r.lines());
    assert_eq!(r.get("decimal_exact").unwrap(), "false", "{}", r.lines());
    let back = cmp("43/10", "ge", "131328/30752");
    assert_eq!(back.get("difference").unwrap(), "283/9610", "{}", back.lines());
    assert_eq!(back.get("decimal").unwrap(), "0.0294484911550468262226847034339", "{}", back.lines());
}

#[test]
fn read_is_the_question_bracketed() {
    for (left, op, right, want) in [
        ("131328/30752", "le", "43/10", "((131328 / 30752) le (43 / 10))"),
        ("1/3", "eq", "2/6", "((1 / 3) eq (2 / 6))"),
        ("-1/2", "lt", "1/3", "(((-1) / 2) lt (1 / 3))"),
    ] {
        assert_eq!(cmp(left, op, right).get("read").unwrap(), want, "{left} {op} {right}");
        assert!(json_cmp(left, op, right).contains(&format!("\"read\":\"{want}\"")), "{left} {op} {right}");
    }
}

#[test]
fn equal_values_under_all_six_ops() {
    for (op, holds) in [("lt", false), ("le", true), ("eq", true), ("ge", true), ("gt", false), ("ne", false)] {
        decided(&cmp("1/3", op, "2/6"), holds);
    }
    let r = cmp("1/3", "eq", "2/6");
    assert_eq!((r.get("difference").unwrap(), r.get("decimal").unwrap(), r.get("decimal_exact").unwrap()), ("0".into(), "0".into(), "true".into()));
}

#[test]
fn eq_on_equal_fractions_is_proved_true() {
    let r = cmp("1/3", "eq", "2/6");
    assert_eq!((r.get("proved").unwrap(), r.get("disproved").unwrap(), r.get("verdict").unwrap()), ("true".into(), "false".into(), "proved true".into()));
    let s = json_cmp("1/3", "eq", "2/6");
    assert!(s.contains("\"proved\":true") && s.contains("\"disproved\":false") && s.contains("\"holds\":true"), "{s}");
}

/// The disproof: proved false, disproved true, exit 4 on the command line (see `exit_codes_for_compare`).
#[test]
fn ne_on_equal_fractions_is_proved_false_and_disproved() {
    let r = cmp("1/3", "ne", "2/6");
    assert_eq!((r.get("proved").unwrap(), r.get("disproved").unwrap(), r.get("holds").unwrap()), ("false".into(), "true".into(), "false".into()));
    let s = json_cmp("1/3", "ne", "2/6");
    assert!(s.contains("\"proved\":false") && s.contains("\"disproved\":true") && s.contains("\"holds\":false"), "{s}");
}

#[test]
fn negative_values() {
    for (left, op, right, holds) in [
        ("-1/2", "lt", "1/3", true),
        ("-1/2", "gt", "-2/3", true),
        ("-1/2", "eq", "-2/4", true),
        ("-1/2", "ne", "-1/3", true),
        ("-1/2", "ge", "-1/3", false),
        ("-2/4", "le", "-1/2", true),
    ] {
        decided(&cmp(left, op, right), holds);
    }
    assert_eq!(cmp("-1/2", "eq", "-2/4").get("difference").unwrap(), "0");
}

#[test]
fn zero_difference() {
    let r = cmp("2/4", "eq", "1/2");
    decided(&r, true);
    assert_eq!((r.get("difference").unwrap(), r.get("decimal").unwrap(), r.get("decimal_exact").unwrap()), ("0".into(), "0".into(), "true".into()));
}

/// Division by zero on the left: no `holds`, the left side named, and the verdict math_eval gives for that side.
#[test]
fn division_by_zero_on_the_left_is_named() {
    let r = cmp("1/0", "le", "1");
    refused_side(&r, "left");
    assert_eq!(r.get("verdict").unwrap(), "error confirmed", "{}", r.lines());
    assert!(r.get("error").unwrap().contains("division by zero"), "{}", r.lines());
}

#[test]
fn division_by_zero_on_the_right_is_named() {
    let r = cmp("1", "le", "1/0");
    refused_side(&r, "right");
    assert_eq!(r.get("verdict").unwrap(), "error confirmed", "{}", r.lines());
}

/// A side with 251 operators is over the limit: not checked, no `holds`, the side named.
#[test]
fn a_side_with_251_operators_is_not_checked() {
    let over = vec!["1"; MAX_OPERATORS + 2].join("+");
    refused_side(&cmp(&over, "le", "1"), "left");
    refused_side(&cmp("1", "le", &over), "right");
    assert!(json_cmp(&over, "le", "1").contains("\"ok\":false"));
}

/// Exactly 250 operators is the limit, as for `math_eval`: that side is checked; 251 is not.
#[test]
fn the_operator_limit_is_250_per_side() {
    let at_limit = vec!["1"; MAX_OPERATORS + 1].join("+");
    decided(&cmp(&at_limit, "eq", "251"), true);
    refused_side(&cmp(&vec!["1"; MAX_OPERATORS + 2].join("+"), "eq", "252"), "left");
}

#[test]
fn unknown_op_is_refused() {
    for op in ["<=", "LE", "foo", "<", ""] {
        let r = cmp("1", op, "2");
        assert_eq!((r.get("ok"), r.get("proved"), r.get("holds")), (Some("false".into()), Some("false".into()), None), "{op}: {}", r.lines());
        assert!(!r.get("error").unwrap_or_default().is_empty(), "{op}");
        let s = line(&format!("{{\"id\":5,\"tool\":\"math_compare\",\"left\":\"1\",\"op\":\"{op}\",\"right\":\"2\"}}"));
        assert!(s.starts_with("{\"id\":5,\"ok\":false") && !s.contains("\"holds\""), "{op}: {s}");
    }
}

#[test]
fn missing_field_is_refused() {
    for (field, text) in [
        ("left", r#"{"id":3,"tool":"math_compare","op":"le","right":"2"}"#),
        ("op", r#"{"id":3,"tool":"math_compare","left":"1","right":"2"}"#),
        ("right", r#"{"id":3,"tool":"math_compare","left":"1","op":"le"}"#),
    ] {
        let s = line(text);
        assert!(s.starts_with("{\"id\":3,\"ok\":false") && s.contains("missing") && s.contains(field) && !s.contains("\"holds\""), "{s}");
    }
}

#[test]
fn unknown_extra_field_is_refused() {
    let s = line(r#"{"id":3,"tool":"math_compare","left":"1","op":"le","right":"2","x":"2"}"#);
    assert!(s.contains("unknown field") && !s.contains("\"holds\""), "{s}");
}

#[test]
fn a_side_must_be_text() {
    let s = line(r#"{"id":3,"tool":"math_compare","left":1,"op":"le","right":"2"}"#);
    assert!(s.contains("must be text") && !s.contains("\"holds\""), "{s}");
}

/// The first version of `math_compare` refused function calls; this one answers them (tests/tool_expr.rs covers the rest).
#[test]
fn function_calls_are_answered() {
    decided(&cmp("1", "lt", "exp(1)"), true);
}

/// A side follows `math_eval`'s rules exactly: 2^100 is proved, and (1/2)^2 is refused, as now.
#[test]
fn sides_follow_math_eval_rules() {
    decided(&cmp("2^100", "le", "2^101"), true);
    let r = cmp("(1/2)^2", "lt", "1");
    refused_side(&r, "left");
    assert!(r.get("error").unwrap().contains("whole number"), "{}", r.lines());
}

#[test]
fn empty_side_is_refused() {
    refused_side(&cmp("", "eq", "1"), "left");
    refused_side(&cmp("1", "eq", "  "), "right");
}

/// No reply anywhere breaks, over a small table of statements, every op, both routes.
#[test]
fn no_reply_contradicts_itself() {
    let over = vec!["1"; MAX_OPERATORS + 2].join("+");
    let pairs = [
        ("131328/30752", "43/10"),
        ("43/10", "131328/30752"),
        ("1/3", "2/6"),
        ("-1/2", "1/3"),
        ("-2/4", "-1/2"),
        ("0", "0"),
        ("-0", "0"),
        ("2^100", "2^101"),
        ("1/0", "1"),
        ("1", "1/0"),
        ("(1/2)^2", "1"),
        ("sqrt(4)", "2"),
        ("", "1"),
        ("2+", "1"),
        (over.as_str(), "1"),
    ];
    for (left, right) in pairs {
        for op in OPS.iter().copied().chain(["<=", "LE", "foo"]) {
            let r = cmp(left, op, right);
            consistent(&r);
            let s = json_cmp(left, op, right);
            consistent_json(&s);
            assert_eq!(s, r.json("1"), "{left} {op} {right}");
        }
    }
}

/// The CLI and JSON routes give the same reply, as `expressions` checks for `math_eval`.
#[test]
fn json_and_command_line_agree() {
    for (left, op, right) in [("1/3", "eq", "2/6"), ("131328/30752", "le", "43/10"), ("1/0", "le", "1")] {
        assert_eq!(json_cmp(left, op, right), cmp(left, op, right).json("1"), "{left} {op} {right}");
    }
}

/// Existing tools are unchanged: one `math_eval`, `math_matrix` and `math_units` line each, with no `holds` or `disproved` field.
#[test]
fn existing_tools_are_unchanged() {
    let r = shell(&["eval", "1/3 + 1/6"]);
    assert_eq!((r.get("answer").unwrap(), r.get("verdict").unwrap()), ("1/2".into(), "proved".into()));
    assert!(r.get("holds").is_none() && r.get("disproved").is_none());
    let s = line(r#"{"id":1,"tool":"math_eval","expr":"1/3 + 1/6"}"#);
    assert_eq!(s, r.json("1"));
    assert!(!s.contains("\"holds\"") && !s.contains("\"disproved\""), "{s}");
    for r in [shell(&["matrix", "det", "[[1,2],[3,1/2]]"]), shell(&["units", "5", "ft", "mm"])] {
        assert!(r.get("holds").is_none() && r.get("disproved").is_none(), "{}", r.lines());
    }
}

/// The unknown-tool refusal lists the new name too.
#[test]
fn unknown_tool_lists_math_compare() {
    let s = line(r#"{"id":3,"tool":"POLY_GCD","expr":"1"}"#);
    assert!(s.contains("unknown tool") && s.contains("math_compare"), "{s}");
}

/// The usage text lists the new command.
#[test]
fn usage_lists_compare() {
    assert!(shell(&["nope"]).get("error").unwrap().contains("math_tool_server compare"));
}

/// The program's exit codes for `compare`: 0 proved true, 4 proved false, 1 refused, 2 unknown command or wrong argument count.
#[test]
fn exit_codes_for_compare() {
    let code = |args: &[&str]| std::process::Command::new(env!("CARGO_BIN_EXE_math_tool_server")).args(args).output().unwrap().status.code();
    assert_eq!(code(&["compare", "1/3", "eq", "2/6"]), Some(0));
    assert_eq!(code(&["compare", "1/3", "ne", "2/6"]), Some(4));
    assert_eq!(code(&["compare", "131328/30752", "le", "43/10"]), Some(0));
    assert_eq!(code(&["compare", "131328/30752", "ge", "43/10"]), Some(4));
    assert_eq!(code(&["compare", "1/0", "le", "1"]), Some(1));
    assert_eq!(code(&["compare", "1", "le", "1/0"]), Some(1));
    assert_eq!(code(&["compare", "1", "<=", "2"]), Some(1));
    assert_eq!(code(&["compare", "1/3", "eq"]), Some(2));
    assert_eq!(code(&["compare", "1/3", "eq", "2/6", "x"]), Some(2));
}

// ---- Checked cases: decimals, a negative result, big numbers, a tampered `read` ----
// Decimal sides reach the engine and both checker routes as the rewritten fractions, as in `math_eval`; the answers below were worked by hand.

#[test]
fn decimal_sides_are_decided_exactly() {
    // 0.1 + 0.2 is exactly 0.3 here, with no float in sight
    let r = cmp("0.1+0.2", "eq", "0.3");
    decided(&r, true);
    assert_eq!(r.get("difference"), Some("0".into()), "{}", r.lines());
    decided(&cmp("0.1", "lt", "0.11"), true);
    decided(&cmp("0.1", "ge", "0.11"), false);
    // 0.30 is 0.3, so "not equal" is false: proved false
    decided(&cmp("0.30", "ne", "0.3"), false);
    decided(&cmp("0.30", "eq", "0.3"), true);
    decided(&cmp("1.0", "eq", "1"), true);
    decided(&cmp("0.05", "lt", "0.5"), true);
    let r = cmp("0.05", "lt", "0.5");
    assert_eq!(r.get("difference"), Some("-9/20".into()), "{}", r.lines());
}

#[test]
fn a_negative_result_is_decided_and_shown() {
    let r = cmp("2-5", "lt", "0");
    decided(&r, true);
    assert_eq!(r.get("difference"), Some("-3".into()), "{}", r.lines());
    decided(&cmp("2-5", "eq", "0-3"), true);
    decided(&cmp("(0-2)*3", "gt", "0-7"), true);
    let r = cmp("0.1", "lt", "0.25");
    decided(&r, true);
    assert_eq!(r.get("difference"), Some("-3/20".into()), "{}", r.lines());
}

/// Numbers of hundreds of digits: the two routes must still agree. A refusal at a limit is also acceptable, but never a wrong `holds`.
#[test]
fn very_large_numbers_are_decided_or_refused_never_wrong() {
    for (l, op, r, holds) in [
        ("2^1000", "lt", "2^1000+1", true),
        ("2^1000", "eq", "2^1000", true),
        ("2^1000-1", "ne", "2^1000", true),
        ("7^300", "gt", "7^299", true),
        ("1/3^500", "lt", "1/3^499", true),
    ] {
        let reply = cmp(l, op, r);
        consistent(&reply);
        if reply.get("ok") == Some("true".into()) {
            decided(&reply, holds);
        }
    }
    decided(&cmp("2^1000", "lt", "2^1000+1"), true);
}

fn found(h: bool, difference: &str) -> riftmaths::check::CmpCheck {
    riftmaths::check::CmpCheck::Holds { holds: h, difference: difference.into() }
}

/// The checker's route from `read` alone: a changed `read` does not give the engine's answer. 4104/961 - 43/10 = -283/9610.
#[test]
fn checker_read_route_fails_on_a_changed_read() {
    use riftmaths::check::{check_compare, check_compare_read, CmpCheck};
    let good = "((131328 / 30752) le (43 / 10))";
    assert_eq!(check_compare_read(good, "le"), found(true, "-283/9610"));
    assert_eq!(check_compare("(131328 / 30752)", "le", "(43 / 10)"), found(true, "-283/9610"));
    // the sides swapped
    assert_eq!(check_compare_read("((43 / 10) le (131328 / 30752))", "le"), found(false, "283/9610"));
    // a changed number
    assert_ne!(check_compare_read("((131328 / 30752) le (44 / 10))", "le"), found(true, "-283/9610"));
    // the operator word changed, so the read is not read at all
    assert_eq!(check_compare_read(good, "lt"), CmpCheck::Unknown);
    assert_eq!(check_compare_read(good, "ge"), CmpCheck::Unknown);
    // brackets removed or unbalanced
    assert_eq!(check_compare_read("(131328 / 30752) le (43 / 10)", "le"), CmpCheck::Unknown);
    assert_eq!(check_compare_read("((131328 / 30752 le (43 / 10))", "le"), CmpCheck::Unknown);
    // no operator word at all, and an operator that is not one of the six
    assert_eq!(check_compare_read("((131328 / 30752) (43 / 10))", "le"), CmpCheck::Unknown);
    assert_eq!(check_compare_read("((1 / 2) xx (1 / 3))", "xx"), CmpCheck::Unknown);
}
