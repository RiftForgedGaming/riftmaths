//! `EVAL_EXPR` end to end: precedence and parentheses resolved by the parser, one
//! `APPLY` per operator in postfix order, each the parent of its own traced call, and a renderer
//! that is a total, deterministic function of the trace.

use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::expr::parse;
use riftmaths::render::{render_full, render_summary};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

struct Run {
    arena: Arena,
    trace: Trace,
    status: u8,
    result: Option<String>,
    kind: Option<u8>,
}

/// Parses `text`, puts the expression in the arena, and runs `EVAL_EXPR` over it.
fn eval(text: &str) -> Run {
    let mut arena = arena_new();
    let mut trace = trace_new();
    let mut calls = calls_new();
    let e = parse(text).expect(text);
    let ei = push_expr(&mut arena, e);
    let c = call(OP_EVAL_EXPR, [ei, NO_VALUE, NO_VALUE], &mut arena, &mut trace, &mut calls, &DEFAULT_LIMITS) as usize;
    let status = calls.status[c];
    let r = calls.result[c];
    let result = if r == NO_VALUE { None } else { Some(value_text(&arena, r)) };
    let kind = if r == NO_VALUE { None } else { Some(arena.kind[r as usize]) };
    Run { arena, trace, status, result, kind }
}

/// The value of an expression, or `None` if the call failed.
fn value(text: &str) -> Option<String> {
    eval(text).result
}

fn kinds(r: &Run) -> Vec<u16> {
    r.trace.kind.clone()
}

// ------------------------------------------------------------------ arithmetic

#[test]
fn precedence_without_parentheses() {
    assert_eq!(value("1 + 2 * 3").as_deref(), Some("7"));
    assert_eq!(value("2 * 3 + 1").as_deref(), Some("7"));
    assert_eq!(value("10 - 2 * 3").as_deref(), Some("4"));
    assert_eq!(value("2 + 3 ^ 2").as_deref(), Some("11"));
}

#[test]
fn parentheses_override_precedence() {
    assert_eq!(value("(1 + 2) * 3").as_deref(), Some("9"));
    assert_eq!(value("(3 + 4) * 5 - 6").as_deref(), Some("29"));
    assert_eq!(value("((1 + 2) * (3 + 4)) ^ 2").as_deref(), Some("441"));
}

#[test]
fn associativity_matches_ordinary_notation() {
    // left for + - * /, right for ^
    assert_eq!(value("1 - 2 - 3").as_deref(), Some("-4"));
    assert_eq!(value("100 / 10 / 5").as_deref(), Some("2"));
    assert_eq!(value("2 ^ 3 ^ 2").as_deref(), Some("512"));
}

#[test]
fn a_bare_literal_needs_no_operator() {
    assert_eq!(value("42").as_deref(), Some("42"));
    assert_eq!(value("-7").as_deref(), Some("-7"));
    assert_eq!(value("(((5)))").as_deref(), Some("5"));
}

#[test]
fn large_operands_go_through_the_same_opcodes() {
    let big = "123456789012345678901234567890";
    assert_eq!(value(&format!("{big} + {big}")).as_deref(), Some("246913578024691357802469135780"));
    assert_eq!(value(&format!("{big} - {big}")).as_deref(), Some("0"));
}

// ------------------------------------------------------------------ division is exact

#[test]
fn division_with_a_zero_remainder_is_an_integer() {
    // a zero remainder keeps the integer quotient; a non-zero one promotes (tests below).
    assert_eq!(value("8 / 4").as_deref(), Some("2"));
    assert_eq!(value("-8 / 4").as_deref(), Some("-2"));
    assert_eq!(value("100 / 10 - 5").as_deref(), Some("5"));
}

// ------------------------------------------------------------------ division promotes
//
// chosen design: an inexact division promotes to
// a rational instead of being refused. The trace shape is one APPLY per '/' whose direct children
// are the DIVMOD call (quotient and remainder, as before) and then a RAT_DIV call on the promoted
// operands. A rational whose denominator reduces to 1 is demoted to an integer at the APPLY.

fn calls_with_opcode(r: &Run, op: u16) -> Vec<usize> {
    (0..r.trace.kind.len()).filter(|&j| r.trace.kind[j] == K_CALL && r.trace.ins[j][0] == op as u32).collect()
}

#[test]
fn inexact_division_promotes_to_a_rational() {
    let r = eval("7 / 2");
    assert_eq!(r.status, ERR_NONE);
    assert_eq!(r.result.as_deref(), Some("7/2"));
    assert_eq!(r.kind, Some(KIND_RAT));
}

#[test]
fn the_inexact_division_trace_is_one_apply_over_divmod_then_rat_div() {
    let r = eval("7 / 2");
    let k = kinds(&r);
    let applies: Vec<usize> = (0..k.len()).filter(|&i| k[i] == K_APPLY).collect();
    assert_eq!(applies.len(), 1, "one APPLY for the one operator");

    let under: Vec<u16> = (0..k.len())
        .filter(|&j| k[j] == K_CALL && r.trace.parent[j] == applies[0] as u32)
        .map(|j| r.trace.ins[j][0] as u16)
        .collect();
    assert_eq!(under, vec![OP_DIVMOD, OP_RAT_DIV]);
    assert_eq!(value_text(&r.arena, r.trace.outs[applies[0]][0]), "7/2");
}

#[test]
fn an_exact_division_stays_an_integer_and_makes_no_rational_call() {
    let r = eval("6 / 3");
    assert_eq!(r.status, ERR_NONE);
    assert_eq!(r.result.as_deref(), Some("2"));
    assert_eq!(r.kind, Some(KIND_INT));
    assert_eq!(calls_with_opcode(&r, OP_DIVMOD).len(), 1);
    assert!(calls_with_opcode(&r, OP_RAT_DIV).is_empty());
}

#[test]
fn a_rational_that_becomes_whole_is_demoted_to_an_integer_at_the_apply() {
    // 7/2 * 2: the RAT_MUL call keeps its rational result 7/1, and the APPLY outputs the integer 7
    let r = eval("7 / 2 * 2");
    assert_eq!(r.status, ERR_NONE);
    assert_eq!(r.result.as_deref(), Some("7"));
    assert_eq!(r.kind, Some(KIND_INT));

    let muls = calls_with_opcode(&r, OP_RAT_MUL);
    assert_eq!(muls.len(), 1);
    let sub = r.trace.outs[muls[0]][0];
    assert_eq!(r.arena.kind[sub as usize], KIND_RAT, "the sub-call keeps its rational result");
    assert_eq!(value_text(&r.arena, sub), "7/1");
}

#[test]
fn promoted_sums_and_signs_reduce_to_lowest_terms() {
    assert_eq!(value("1 / 3 + 1 / 6").as_deref(), Some("1/2"));
    assert_eq!(eval("1 / 3 + 1 / 6").kind, Some(KIND_RAT));
    assert_eq!(value("1 + 7 / 2").as_deref(), Some("9/2"));
    assert_eq!(value("-7 / 2").as_deref(), Some("-7/2"));
    assert_eq!(value("7 / -2").as_deref(), Some("-7/2"));
    assert_eq!(value("-7 / -2").as_deref(), Some("7/2"));
}

#[test]
fn power_binds_tighter_than_division() {
    assert_eq!(value("2 ^ 3 / 4").as_deref(), Some("2"));
    assert_eq!(eval("2 ^ 3 / 4").kind, Some(KIND_INT));
}

#[test]
fn a_rational_base_or_exponent_under_power_is_refused() {
    // A rational base is out of scope for `^`; the generator never produces it
    assert_eq!(eval("(7 / 2) ^ 2").status, ERR_BAD_ARG);
    assert_eq!(eval("2 ^ (7 / 2)").status, ERR_BAD_ARG);
}

#[test]
fn division_by_zero_inside_an_expression_is_the_error_not_a_panic() {
    assert_eq!(eval("1 + 5 / 0").status, ERR_DIV_BY_ZERO);
    assert_eq!(eval("1 / 2 / 0").status, ERR_DIV_BY_ZERO);
}

#[test]
fn division_by_zero_still_reports_division_by_zero() {
    assert_eq!(eval("5 / 0").status, ERR_DIV_BY_ZERO);
}

// ------------------------------------------------------------------ trace shape

#[test]
fn the_trace_is_parse_then_one_apply_per_operator() {
    let r = eval("(3 + 4) * 5 - 6");
    let k = kinds(&r);

    // the call itself, then PARSE, then the operators
    assert_eq!(k[0], K_CALL);
    assert_eq!(k[1], K_PARSE);
    assert_eq!(r.trace.parent[1], 0);

    // PARSE records the expression index and its node count: 4 literals + 3 operators
    assert_eq!(r.trace.ins[1][1], 7);

    let applies: Vec<usize> = (0..k.len()).filter(|&i| k[i] == K_APPLY).collect();
    assert_eq!(applies.len(), 3, "one APPLY per operator");

    // every APPLY hangs off the EVAL_EXPR call, and parents a call of its own
    for &i in &applies {
        assert_eq!(r.trace.parent[i], 0);
        let children: Vec<usize> =
            (0..k.len()).filter(|&j| r.trace.parent[j] == i as u32 && k[j] == K_CALL).collect();
        assert_eq!(children.len(), 1, "APPLY at {i} parents exactly one call");
    }

    // in postfix order: ADD, MUL, SUB
    let ops: Vec<u16> = applies.iter().map(|&i| r.trace.ins[i][0] as u16).collect();
    assert_eq!(ops, vec![OP_ADD, OP_MUL, OP_SUB]);

    // and each APPLY carries the operator's own result
    let last = *applies.last().unwrap();
    assert_eq!(value_text(&r.arena, r.trace.outs[last][0]), "29");
}

#[test]
fn a_bad_expression_index_is_a_bad_argument_not_a_panic() {
    let mut arena = arena_new();
    let mut trace = trace_new();
    let mut calls = calls_new();
    let c = call(OP_EVAL_EXPR, [7, NO_VALUE, NO_VALUE], &mut arena, &mut trace, &mut calls, &DEFAULT_LIMITS);
    assert_eq!(calls.status[c as usize], ERR_BAD_ARG);
}

// ------------------------------------------------------------------ the renderer

#[test]
fn the_renderer_names_the_expression_and_every_operator() {
    let r = eval("(3 + 4) * 5 - 6");
    let full = render_full(&r.arena, &r.trace);
    assert!(full.contains("read the expression as (((3 + 4) * 5) - 6): 7 nodes"), "{full}");
    assert!(full.contains("3 + 4 = 7"), "{full}");
    assert!(full.contains("7 * 5 = 35"), "{full}");
    assert!(full.contains("35 - 6 = 29"), "{full}");

    // the summary is one line, and shows the expression rather than an arena index
    let sum = render_summary(&r.arena, &r.trace);
    assert_eq!(sum, "EVAL_EXPR((((3 + 4) * 5) - 6)) = 29\n");
}

#[test]
fn the_renderer_is_byte_identical_on_two_runs() {
    for text in ["(3 + 4) * 5 - 6", "2 ^ 3 ^ 2", "8 / 4 + 1", "7 / 2"] {
        let a = eval(text);
        let b = eval(text);
        assert_eq!(render_full(&a.arena, &a.trace), render_full(&b.arena, &b.trace), "{text}");
        assert_eq!(render_summary(&a.arena, &a.trace), render_summary(&b.arena, &b.trace), "{text}");
    }
}

#[test]
fn a_refused_expression_renders_without_claiming_a_result() {
    // "7 / 2" now succeeds; the power over the rational 7/2 is the refusal
    let r = eval("(7 / 2) ^ 2");
    let full = render_full(&r.arena, &r.trace);
    // the APPLY row is pushed before the call runs, so it must not show a result it never got
    assert!(full.contains("(7/2) ^ 2: refused"), "{full}");
    assert!(!full.contains("(7/2) ^ 2 = "), "{full}");
}

#[test]
fn the_renderer_shows_a_promoted_division_in_fraction_form() {
    let r = eval("7 / 2");
    let full = render_full(&r.arena, &r.trace);
    assert!(full.contains("7 / 2 = 7/2"), "{full}");
    let sum = render_summary(&r.arena, &r.trace);
    assert!(sum.ends_with(" = 7/2\n"), "{sum}");
}

#[test]
fn the_renderer_is_byte_identical_on_two_runs_for_rational_results() {
    for text in ["7 / 2", "7 / 2 * 2", "1 / 3 + 1 / 6", "-7 / 2", "2 ^ 3 / 4"] {
        let a = eval(text);
        let b = eval(text);
        assert_eq!(render_full(&a.arena, &a.trace), render_full(&b.arena, &b.trace), "{text}");
        assert_eq!(render_summary(&a.arena, &a.trace), render_summary(&b.arena, &b.trace), "{text}");
    }
}
