//! Tests of `math_numeric` with
//! `"fn":"expr"` (exp, log, log2, sqrt inside an expression), and `math_compare` sides that call functions.
//! Like `tool_compare.rs`, it drives the library through `read_args`, `read_line`
//! and `answer`, and the binary for exit codes. Decimal bounds are checked by `math_compare` on exact decimals, never by floats.

use riftmaths::tool::*;

/// One JSON line, as a `Reply`.
fn line(text: &str) -> Reply {
    let (_, ask) = read_line(text.as_bytes());
    ask.map_or_else(|e| refused(&e), |ask| answer(&ask))
}

/// `math_numeric` with `fn: "expr"`. `extra` is more fields, each starting with a comma, or empty.
fn expr_with(text: &str, extra: &str) -> Reply {
    line(&format!("{{\"id\":1,\"tool\":\"math_numeric\",\"fn\":\"expr\",\"expr\":\"{text}\"{extra}}}"))
}

fn expr(text: &str) -> Reply {
    expr_with(text, "")
}

/// `math_compare` as one JSON line; `op` is a word: lt, le, eq, ge, gt or ne.
fn cmp(left: &str, op: &str, right: &str) -> Reply {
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

/// A proved expression: ok, proved, verdict "proved", and not disproved.
#[track_caller]
fn proved(r: &Reply) {
    assert_eq!(
        (r.get("ok").as_deref(), r.get("proved").as_deref(), r.get("verdict").as_deref()),
        (Some("true"), Some("true"), Some("proved")),
        "{}",
        r.lines()
    );
    assert_ne!(r.get("disproved").as_deref(), Some("true"), "{}", r.lines());
}

/// "cannot tell": ok true, not proved, not disproved, a `why`, and no `holds`.
#[track_caller]
fn cannot_tell(r: &Reply) {
    assert_eq!((r.get("ok").as_deref(), r.get("verdict").as_deref()), (Some("true"), Some("cannot tell")), "{}", r.lines());
    assert_ne!(r.get("proved").as_deref(), Some("true"), "{}", r.lines());
    assert_ne!(r.get("disproved").as_deref(), Some("true"), "{}", r.lines());
    assert!(r.get("why").is_some_and(|w| !w.is_empty()), "{}", r.lines());
    assert!(r.get("holds").is_none(), "{}", r.lines());
}

/// A refusal: not ok, not proved, no `holds`, and an `error` that says why.
#[track_caller]
fn refusal(r: &Reply) {
    assert_eq!(r.get("ok").as_deref(), Some("false"), "{}", r.lines());
    assert_ne!(r.get("proved").as_deref(), Some("true"), "{}", r.lines());
    assert!(r.get("holds").is_none(), "{}", r.lines());
    assert!(r.get("error").is_some_and(|e| !e.is_empty()), "{}", r.lines());
}

/// The printed ends lie inside [lo, hi]. Each end is compared by `math_compare` on exact decimals.
#[track_caller]
fn inside(r: &Reply, lo: &str, hi: &str) {
    let (lower, upper) = (r.get("lower").unwrap_or_default(), r.get("upper").unwrap_or_default());
    assert!(!lower.is_empty() && !upper.is_empty(), "{}", r.lines());
    decided(&cmp(&lower, "ge", lo), true);
    decided(&cmp(&upper, "le", hi), true);
}

/// The printed ends reach [lo, hi]: the lower end is at most hi, and the upper end at least lo.
#[track_caller]
fn meets(r: &Reply, lo: &str, hi: &str) {
    let (lower, upper) = (r.get("lower").unwrap_or_default(), r.get("upper").unwrap_or_default());
    decided(&cmp(&lower, "le", hi), true);
    decided(&cmp(&upper, "ge", lo), true);
}

/// for every reply: a proof is only of a true statement, a disproof only of a false one, never both.
#[track_caller]
fn consistent(r: &Reply) {
    let flag = |name: &str| r.get(name).as_deref() == Some("true");
    assert!(!(flag("proved") && flag("disproved")), "{}", r.lines());
    if flag("proved") {
        assert!(r.get("verdict").unwrap_or_default().starts_with("proved"), "{}", r.lines());
    }
    if let Some(holds) = r.get("holds") {
        assert_eq!((flag("proved"), flag("disproved")), (holds == "true", holds == "false"), "{}", r.lines());
    }
}

/// The same rules on a JSON line, where the flags are written as bare words.
#[track_caller]
fn consistent_json(s: &str) {
    assert!(!(s.contains("\"proved\":true") && s.contains("\"disproved\":true")), "{s}");
    assert!(!(s.contains("\"proved\":true") && !s.contains("\"verdict\":\"proved")), "{s}");
}

// ---- Acceptance ----

#[test]
fn worked_examples_sit_inside_their_bounds() {
    let r = expr("2/(exp(1)*log(2))");
    proved(&r);
    inside(&r, "1.0614", "1.0616");
    let r = expr("log2(2/(exp(1)*log(2)))");
    proved(&r);
    inside(&r, "0.0860", "0.0862");
    let r = expr("log(448)");
    proved(&r);
    inside(&r, "6.10", "6.11");
}

#[test]
fn exp_of_r_squared_over_eight_at_r_1_2_4() {
    for (text, lo, hi) in [("exp(1*1/8)", "1.1331484", "1.1331485"), ("exp(2*2/8)", "1.6487212", "1.6487213"), ("exp(4*4/8)", "7.3890560", "7.3890562")] {
        let r = expr(text);
        proved(&r);
        inside(&r, lo, hi);
    }
}

/// Fails if the engine carries its tight range upward: the printed ends must still reach the true value of 2 ln 2.
#[test]
fn log_two_times_two_is_proved() {
    let r = expr("log(2)*2");
    proved(&r);
    meets(&r, "1.3862943611198906", "1.3862943611198907");
}

#[test]
fn signed_intervals_inside_their_bounds() {
    let r = expr("(exp(1)-3)^2");
    proved(&r);
    inside(&r, "0.0793", "0.0794");
    let r = expr("(log(2)-1)^3");
    proved(&r);
    inside(&r, "-0.0289", "-0.0288");
    let r = expr("(exp(1)-exp(1))^2");
    proved(&r);
    assert_eq!(r.get("lower").as_deref(), Some("0"), "{}", r.lines());
}

/// `(1/2)^2 + exp(0)` is exactly 5/4. Exact calls keep their exact answers, and sqrt(4) stays exact upward.
#[test]
fn exact_parts_and_exact_calls_keep_exact_answers() {
    for (text, want) in [("(1/2)^2+exp(0)", "5/4"), ("exp(0)", "1"), ("log(1)", "0"), ("log2(8)", "3"), ("sqrt(4)", "2"), ("sqrt(4)+1", "3"), ("0.1+exp(0)", "11/10")] {
        let r = expr(text);
        proved(&r);
        assert_eq!((r.get("exact").as_deref(), r.get("answer").as_deref()), (Some("true"), Some(want)), "{text}\n{}", r.lines());
    }
}

/// Each single function through `expr` gives the same `lower` and `upper` as its own single-function reply.
#[test]
fn each_single_function_matches_its_own_reply() {
    for (fields, text) in [
        (r#""fn":"exp","x":1,"inputs":"exact""#, "exp(1)"),
        (r#""fn":"log","x":"2","inputs":"exact""#, "log(2)"),
        (r#""fn":"log2","x":"3","inputs":"exact""#, "log2(3)"),
        (r#""fn":"sqrt","x":"2","inputs":"exact""#, "sqrt(2)"),
    ] {
        let single = line(&format!("{{\"tool\":\"math_numeric\",{fields}}}"));
        let through = expr(text);
        proved(&through);
        assert!(single.get("lower").is_some(), "{}", single.lines());
        assert_eq!((through.get("lower"), through.get("upper")), (single.get("lower"), single.get("upper")), "{text}\n{}\n{}", single.lines(), through.lines());
    }
}

/// A log-sum-exp of three exact scores. Its range overlaps the existing log_softmax answer on the same scores, shifted by
/// the top score: lse = 2 - log p for class 0 of "2 1 0".
#[test]
fn log_sum_exp_overlaps_log_softmax_on_the_same_scores() {
    let lse = expr("log(exp(2)+exp(1)+exp(0))");
    proved(&lse);
    let ls = line(r#"{"tool":"math_numeric","fn":"log_softmax","logits":"2 1 0","class":0,"inputs":"exact"}"#);
    proved(&ls);
    let (lo, hi) = (ls.get("lower").unwrap_or_default(), ls.get("upper").unwrap_or_default());
    assert!(!lo.is_empty() && !hi.is_empty(), "{}", ls.lines());
    let (shifted_lo, shifted_hi) = (format!("2-({hi})"), format!("2-({lo})"));
    let (lse_lo, lse_hi) = (lse.get("lower").unwrap_or_default(), lse.get("upper").unwrap_or_default());
    decided(&cmp(&lse_lo, "le", &shifted_hi), true);
    decided(&cmp(&lse_hi, "ge", &shifted_lo), true);
}

// ---- Powers (for any expression with a call) ----

#[test]
fn powers_beyond_the_whole_number_rule_are_refused() {
    for text in ["2^100+exp(0)", "2^(1/2)+exp(0)", "exp(0)+(1/2)^65"] {
        refusal(&expr(text));
    }
}

#[test]
fn power_of_64_is_allowed_and_exact() {
    let r = expr("exp(0)+(1/2)^64");
    proved(&r);
    assert_eq!((r.get("exact").as_deref(), r.get("answer").as_deref()), (Some("true"), Some("18446744073709551617/18446744073709551616")), "{}", r.lines());
}

/// `x^0` is 1, for a range and for an exact base.
#[test]
fn any_base_to_the_zero_is_one() {
    let r = expr("exp(1)^0");
    proved(&r);
    assert_eq!((r.get("lower").as_deref(), r.get("upper").as_deref()), (Some("1"), Some("1")), "{}", r.lines());
    let r = expr("exp(0)^0");
    proved(&r);
    assert_eq!(r.get("answer").as_deref(), Some("1"), "{}", r.lines());
}

// ---- Minus ----

#[test]
fn unary_minus_on_a_call_is_refused() {
    refusal(&expr("-exp(1)"));
    refusal(&expr("-(1+exp(0))"));
}

#[test]
fn zero_minus_and_negative_literals_are_allowed() {
    let r = expr("0 - exp(1)");
    proved(&r);
    inside(&r, "-2.7182819", "-2.7182818");
    let r = expr("(-2)*exp(1)");
    proved(&r);
    inside(&r, "-5.4365637", "-5.4365636");
}

// ---- Limits: 250 operators, 64 brackets, 64 calls, exp within ±10,000, Range::fits ----

#[test]
fn at_most_64_function_calls() {
    let r = expr(&vec!["exp(0)"; 64].join("+"));
    proved(&r);
    assert_eq!(r.get("answer").as_deref(), Some("64"), "{}", r.lines());
    refusal(&expr(&vec!["exp(0)"; 65].join("+")));
}

#[test]
fn exp_argument_beyond_ten_thousand_is_refused() {
    for text in ["exp(10001)", "exp(0-10001)"] {
        let r = expr(text);
        refusal(&r);
        assert!(r.get("read").is_some(), "{}", r.lines());
    }
}

#[test]
fn inputs_other_than_absent_or_exact_are_refused() {
    for extra in [r#","inputs":"f32""#, r#","inputs":"f64""#, r#","inputs":"rounded""#, r#","inputs":"nonsense""#] {
        refusal(&expr_with("exp(0)+1", extra));
    }
}

#[test]
fn inputs_exact_is_accepted() {
    let r = expr_with("exp(0)+1", r#","inputs":"exact""#);
    proved(&r);
    assert_eq!((r.get("exact").as_deref(), r.get("answer").as_deref()), (Some("true"), Some("2")), "{}", r.lines());
}

#[test]
fn two_hundred_fifty_operators_allowed_251_refused() {
    let mut at_limit = vec!["exp(0)"];
    at_limit.extend(vec!["1"; 250]);
    let r = expr(&at_limit.join("+"));
    proved(&r);
    assert_eq!(r.get("answer").as_deref(), Some("251"), "{}", r.lines());
    let mut over = vec!["exp(0)"];
    over.extend(vec!["1"; 251]);
    refusal(&expr(&over.join("+")));
}

/// 64 nested brackets are allowed and 65 are refused, as `math_eval`; the brackets here hold no call.
#[test]
fn sixty_four_brackets_allowed_sixty_five_refused() {
    let nested = |n: usize| format!("{}1{}+exp(0)", "(".repeat(n), ")".repeat(n));
    let r = expr(&nested(64));
    proved(&r);
    assert_eq!(r.get("answer").as_deref(), Some("2"), "{}", r.lines());
    refusal(&expr(&nested(65)));
}

/// `exp(9000)` is within the argument limit of 10,000, so it is answered, with proved ends.
#[test]
fn exp_inside_the_argument_limit_is_answered() {
    let r = expr("exp(9000)");
    proved(&r);
    assert_eq!(r.get("exact").as_deref(), Some("false"), "{}", r.lines());
}

// ---- `got`: only with the caller's own ulps and a format ----

#[test]
fn got_agrees_or_disagrees_within_ulps() {
    let r = expr_with("exp(1)", r#","got":"f32:402df854","format":"f32","ulps":1"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("agrees"), "{}", r.lines());
    let r = expr_with("exp(1)", r#","got":"f32:402df884","format":"f32","ulps":1"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("disagrees"), "{}", r.lines());
    let r = expr_with("exp(1)", r#","got":"f32:402df884","format":"f32","ulps":100"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("agrees"), "{}", r.lines());
}

/// A printed decimal with too few digits for the question: "cannot tell", with a `why`. `proved` still holds.
#[test]
fn got_too_few_digits_is_cannot_tell() {
    let r = expr_with("exp(1)", r#","got":"2.7","got_as":"rounded","format":"f32","ulps":1"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("cannot tell"), "{}", r.lines());
    assert!(r.get("why").is_some_and(|w| !w.is_empty()), "{}", r.lines());
}

#[test]
fn got_without_ulps_is_refused_with_the_stated_text() {
    let r = expr_with("exp(1)", r#","got":"f32:402df854","format":"f32""#);
    refusal(&r);
    assert!(r.get("error").unwrap_or_default().contains("no usual rounding"), "{}", r.lines());
    assert!(r.get("error").unwrap_or_default().contains("ulps"), "{}", r.lines());
}

#[test]
fn got_without_format_is_refused() {
    refusal(&expr_with("exp(1)", r#","got":"f32:402df854","ulps":1"#));
}

// ---- Errors and "cannot tell" ----

/// An exact bad argument is an error, confirmed by the checker.
#[test]
fn exact_bad_arguments_are_confirmed_errors() {
    for text in ["log(1-1)", "sqrt(0-1)", "1/(exp(0)-1)"] {
        let r = expr(text);
        refusal(&r);
        assert_eq!(r.get("verdict").as_deref(), Some("error confirmed"), "{text}\n{}", r.lines());
    }
}

/// A range that might be bad is "cannot tell", with a `why`.
#[test]
fn ranges_that_might_be_bad_are_cannot_tell() {
    for text in ["1/(exp(1)-exp(1))", "log(exp(1)-exp(1))"] {
        cannot_tell(&expr(text));
    }
}

/// Every refusal of the stated list shows `read` and says why.
#[test]
fn refusals_show_the_question_and_say_why() {
    for text in ["2^100+exp(0)", "exp(10001)", "log(1-1)", "1/(exp(1)-exp(1))"] {
        let r = expr(text);
        assert!(r.get("read").is_some_and(|x| !x.is_empty()), "{text}\n{}", r.lines());
        assert!(r.get("error").or(r.get("why")).is_some_and(|x| !x.is_empty()), "{text}\n{}", r.lines());
    }
}

// ---- math_compare with function calls ----

#[test]
fn compare_worked_examples() {
    decided(&cmp("2/(exp(1)*log(2))", "lt", "10616/10000"), true);
    decided(&cmp("exp(1)", "lt", "2"), false);
    decided(&cmp("sqrt(4)", "eq", "2"), true);
    cannot_tell(&cmp("sqrt(2)*sqrt(2)", "eq", "2"));
    decided(&cmp("(2*3)/sqrt(36) - 3/sqrt(9)", "eq", "0"), true);
}

/// Proved true and proved false for each op where reachable, with exp(1) against exact sides.
#[test]
fn compare_ranged_side_each_op_true_and_false() {
    for (left, op, right, holds) in [
        ("exp(1)", "lt", "3", true),
        ("exp(1)", "lt", "2", false),
        ("exp(1)", "le", "3", true),
        ("exp(1)", "le", "2", false),
        ("exp(1)", "gt", "2", true),
        ("exp(1)", "gt", "3", false),
        ("exp(1)", "ge", "2", true),
        ("exp(1)", "ge", "3", false),
        ("exp(1)", "ne", "3", true),
        ("exp(1)", "ne", "2", true),
        ("exp(1)", "eq", "2", false),
        ("exp(1)", "eq", "3", false),
        ("2", "lt", "exp(1)", true),
        ("2", "ge", "exp(1)", false),
        ("3", "gt", "exp(1)", true),
        ("2", "eq", "exp(1)", false),
        ("2", "ne", "exp(1)", true),
    ] {
        decided(&cmp(left, op, right), holds);
    }
}

/// Both sides exact: `ne` on equal values is proved false, `eq` proved true, and `le` holds at equality.
#[test]
fn compare_exact_equal_sides_both_ways() {
    decided(&cmp("sqrt(4)", "ne", "2"), false);
    decided(&cmp("sqrt(4)", "eq", "2"), true);
    decided(&cmp("2", "eq", "sqrt(4)"), true);
    decided(&cmp("sqrt(4)", "le", "2"), true);
}

/// Two inexact sides with the same true value: "cannot tell" under every operator.
#[test]
fn two_inexact_sides_with_one_value_are_cannot_tell_under_every_op() {
    for op in OPS {
        cannot_tell(&cmp("exp(1)", op, "exp(1)"));
    }
}

/// A range side gives `difference_lower` and `difference_upper`; an exact pair gives `difference`.
#[test]
fn ranged_compare_gives_difference_bounds_and_exact_gives_difference() {
    let r = cmp("exp(1)", "lt", "2");
    decided(&r, false);
    assert!(r.get("difference").is_none(), "{}", r.lines());
    assert!(r.get("difference_lower").is_some() && r.get("difference_upper").is_some(), "{}", r.lines());
    let e = cmp("sqrt(4)", "eq", "2");
    assert!(e.get("difference").is_some() && e.get("difference_lower").is_none(), "{}", e.lines());
}

/// A side with no call follows `math_eval`'s rules exactly, as today.
#[test]
fn sides_without_a_call_keep_math_eval_rules() {
    decided(&cmp("2^100", "lt", "2^101"), true);
    let r = cmp("(1/2)^2", "lt", "1");
    refusal(&r);
    assert!(r.get("error").unwrap_or_default().contains("left"), "{}", r.lines());
    assert!(r.get("error").unwrap_or_default().contains("whole number"), "{}", r.lines());
}

/// A failing call on a side names that side.
#[test]
fn a_failing_call_on_a_side_names_the_side() {
    let r = cmp("log(1-1)", "le", "1");
    refusal(&r);
    assert!(r.get("error").unwrap_or_default().contains("left"), "{}", r.lines());
    let r = cmp("1", "le", "1/(exp(0)-1)");
    refusal(&r);
    assert!(r.get("error").unwrap_or_default().contains("right"), "{}", r.lines());
}

// ---- Read, determinism and exit codes ----

#[test]
fn read_shows_the_question_with_its_calls() {
    let r = expr("2/(exp(1)*log(2))");
    assert!(r.get("read").is_some_and(|x| x.contains("exp(1)") && x.contains("log(2)")), "{}", r.lines());
    let c = cmp("2/(exp(1)*log(2))", "lt", "10616/10000");
    assert!(c.get("read").is_some_and(|x| x.contains("exp(1)") && x.contains("lt")), "{}", c.lines());
}

/// Nothing is random: the same question gives the same reply line.
#[test]
fn a_reply_repeats() {
    for text in ["2/(exp(1)*log(2))", "log2(2/(exp(1)*log(2)))", "exp(1)*(-2)"] {
        assert_eq!(expr(text).json("1"), expr(text).json("1"), "{text}");
    }
    assert_eq!(cmp("exp(1)", "lt", "2").json("1"), cmp("exp(1)", "lt", "2").json("1"));
}

/// Exit codes for `compare` with calls: 0 proved true, 4 proved false, 3 cannot tell, 1 refused.
#[test]
fn exit_codes_for_expressions() {
    let code = |args: &[&str]| std::process::Command::new(env!("CARGO_BIN_EXE_math_tool_server")).args(args).output().unwrap().status.code();
    assert_eq!(code(&["compare", "2/(exp(1)*log(2))", "lt", "10616/10000"]), Some(0));
    assert_eq!(code(&["compare", "exp(1)", "lt", "2"]), Some(4));
    assert_eq!(code(&["compare", "sqrt(2)*sqrt(2)", "eq", "2"]), Some(3));
    assert_eq!(code(&["compare", "log(1-1)", "le", "1"]), Some(1));
}

/// No reply in this file is both proved and disproved, and a proof is only ever of its own verdict.
#[test]
fn no_reply_is_both_proved_and_disproved() {
    let exprs = [
        "2/(exp(1)*log(2))",
        "log2(2/(exp(1)*log(2)))",
        "log(448)",
        "exp(1*1/8)",
        "log(2)*2",
        "(exp(1)-3)^2",
        "(exp(1)-exp(1))^2",
        "(1/2)^2+exp(0)",
        "2^100+exp(0)",
        "2^(1/2)+exp(0)",
        "exp(0)+(1/2)^64",
        "exp(1)^0",
        "-exp(1)",
        "0 - exp(1)",
        "(-2)*exp(1)",
        "exp(10001)",
        "1/(exp(1)-exp(1))",
        "log(exp(1)-exp(1))",
        "log(1-1)",
        "exp(9000)",
        "sqrt(4)",
        "sqrt(2)",
        "log(1)",
    ];
    for text in exprs {
        let r = expr(text);
        consistent(&r);
        consistent_json(&r.json("1"));
    }
    let pairs = [
        ("exp(1)", "2"),
        ("2", "exp(1)"),
        ("exp(1)", "exp(1)"),
        ("sqrt(4)", "2"),
        ("sqrt(2)*sqrt(2)", "2"),
        ("2/(exp(1)*log(2))", "10616/10000"),
        ("1/(exp(1)-exp(1))", "1"),
        ("log(1-1)", "1"),
        ("(1/2)^2", "1"),
        ("2^100", "2^101"),
        ("1/3", "2/6"),
    ];
    for (left, right) in pairs {
        for op in OPS {
            let r = cmp(left, op, right);
            consistent(&r);
            consistent_json(&r.json("1"));
        }
    }
}

// ---- Checked cases ----
// Hand-worked: exp(1) = 2.718281828..., f32 spacing there is 2^-22 = 2.38e-7; the print 2.71828 stands for 2.71828 +- 0.000005 and is 1.83e-6 below e,
// so every value it could be is within 6.83e-6 of e, which is 28.7 ulps.

/// A printed number with enough digits, judged as every value it could stand for: within 40 ulps agrees (the two routes agree, so `match` is shown).
#[test]
fn got_printed_with_enough_digits_agrees_in_every_value_mode() {
    let r = expr_with("exp(1)", r#","got":"2.71828","got_as":"rounded","format":"f32","ulps":40"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("agrees"), "{}", r.lines());
}

/// With 20 ulps (4.8e-6) the print could stand for values 6.8e-6 away, so it is not "agrees", and the digits are the cause: the same number written
/// in full would be within 20 ulps. With 1 ulp the digits are not the cause.
#[test]
fn got_every_value_cannot_tell_gives_the_true_reason() {
    let r = expr_with("exp(1)", r#","got":"2.71828","got_as":"rounded","format":"f32","ulps":20"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("cannot tell"), "{}", r.lines());
    assert!(r.get("why").unwrap_or_default().contains("too few digits"), "{}", r.lines());
    let r = expr_with("exp(1)", r#","got":"2.7","got_as":"rounded","format":"f32","ulps":1"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("cannot tell"), "{}", r.lines());
    let why = r.get("why").unwrap_or_default();
    assert!(!why.contains("too few digits") && why.contains("some of the values"), "{}", r.lines());
}

/// A negative true value, and a `got` in full (raw bits): agrees within 1 ulp, disagrees a long way off.
#[test]
fn got_for_a_negative_true_value() {
    let r = expr_with("0 - exp(1)", r#","got":"f32:c02df854","format":"f32","ulps":1"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("agrees"), "{}", r.lines());
    let r = expr_with("0 - exp(1)", r#","got":"f32:402df854","format":"f32","ulps":1"#);
    proved(&r);
    assert_eq!(r.get("match").as_deref(), Some("disagrees"), "{}", r.lines());
}

/// No reply that is not proved carries a `match` or an `ulps` beside `proved: false`.
#[test]
fn match_is_never_beside_an_unproved_answer() {
    for text in ["1/(exp(1)-exp(1))", "log(exp(1)-exp(1))", "log(1-1)", "sqrt(0-1)+exp(0)"] {
        let r = expr_with(text, r#","got":"f32:402df854","format":"f32","ulps":1"#);
        assert_ne!(r.get("proved").as_deref(), Some("true"), "{text}\n{}", r.lines());
        assert!(r.get("match").is_none() && r.get("ulps").is_none(), "{text}\n{}", r.lines());
    }
}

/// Two different ranges, far apart: every operator is decided. Compare a sample table with the ends of the ranges: e = 2.718..., ln 20 = 2.9957.
#[test]
fn two_distinct_ranges_are_decided_under_all_six_ops() {
    for (op, holds) in [("lt", true), ("le", true), ("eq", false), ("ge", false), ("gt", false), ("ne", true)] {
        decided(&cmp("exp(1)", op, "log(20)"), holds);
        decided(&cmp("log(20)", op, "exp(1)"), matches!(op, "gt" | "ge" | "ne"));
    }
}

/// A side that is an interval around 1 (`log(exp(1))`) against the exact 1: the ends overlap, so nothing is decided under any operator.
#[test]
fn a_range_around_one_against_one_is_cannot_tell_under_all_six_ops() {
    for op in OPS {
        cannot_tell(&cmp("log(exp(1))", op, "1"));
        cannot_tell(&cmp("1", op, "log(exp(1))"));
    }
}
