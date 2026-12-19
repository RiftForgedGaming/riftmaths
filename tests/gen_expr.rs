//! The n-ary expression family: `generate_expr` emits expression
//! text as the operand `a`, with an empty `b`. Same splitmix64 stream rules as `generate`: seeded,
//! split by template ID (`id % 5`), train literals up to 6 digits, held-out up to 20. Every problem
//! is error-free by construction, so the generator never asks for a refused case.

use riftmaths::engine::DEFAULT_LIMITS;
use riftmaths::expr::{parse, Expr, N_LIT, N_OP};
use riftmaths::gen::*;
use riftmaths::run::solve;
use riftmaths::sha256::sha256_hex;
use riftmaths::tools::*;
use riftmaths::trace::K_CALL;

/// Operator opcodes of every interior node of a parsed expression.
fn ops_of(e: &Expr) -> Vec<u16> {
    (0..e.len()).filter(|&n| e.kind[n] == N_OP).map(|n| e.op[n]).collect()
}

/// Literal text without its sign.
fn magnitude(lit: &str) -> &str {
    lit.trim_start_matches('-')
}

/// The text after every slash, skipping spaces: the divisor as written (a sign and its digits).
fn divisor_tokens(a: &str) -> Vec<String> {
    let cs: Vec<char> = a.chars().collect();
    let mut out = Vec::new();
    for i in 0..cs.len() {
        if cs[i] != '/' {
            continue;
        }
        let mut j = i + 1;
        while j < cs.len() && cs[j] == ' ' {
            j += 1;
        }
        let mut t = String::new();
        if j < cs.len() && cs[j] == '-' {
            t.push('-');
            j += 1;
        }
        while j < cs.len() && cs[j].is_ascii_digit() {
            t.push(cs[j]);
            j += 1;
        }
        out.push(t);
    }
    out
}

/// True when the engine's trace for the problem contains a traced RAT_DIV call.
fn uses_rat_div(a: &str, b: &str) -> bool {
    let s = solve(OP_EVAL_EXPR, a, b, &DEFAULT_LIMITS);
    (0..s.trace.kind.len()).any(|j| s.trace.kind[j] == K_CALL && s.trace.ins[j][0] == OP_RAT_DIV as u32)
}

#[test]
fn zero_one_and_many_problems() {
    let none = generate_expr(1, 0, SPLIT_ALL);
    assert!(none.id.is_empty() && none.text.is_empty() && none.a_text.is_empty());

    let one = generate_expr(1, 1, SPLIT_ALL);
    assert_eq!(one.id, vec![0]);
    assert_eq!(one.family, vec![OP_EVAL_EXPR]);
    assert!(parse(&one.a_text[0]).is_ok(), "{}", one.a_text[0]);

    assert_eq!(generate_expr(1, 2000, SPLIT_ALL).id.len(), 2000);
}

#[test]
fn deterministic_per_seed() {
    let a = generate_expr(1, 300, SPLIT_ALL);
    let b = generate_expr(1, 300, SPLIT_ALL);
    let c = generate_expr(2, 300, SPLIT_ALL);
    assert_eq!(a, b);
    assert_ne!(a.text, c.text);
}

#[test]
fn every_row_is_an_eval_expr_problem_with_the_expression_as_operand_a() {
    let p = generate_expr(3, 500, SPLIT_ALL);
    for i in 0..500 {
        assert_eq!(p.family[i], OP_EVAL_EXPR);
        assert_eq!(p.b_text[i], "", "{}", p.text[i]);
        assert!(p.text[i].contains(&p.a_text[i]), "{} / {}", p.text[i], p.a_text[i]);
        assert!(parse(&p.a_text[i]).is_ok(), "{}", p.a_text[i]);
        assert!(p.template[i] < 15, "fifteen expression templates");
    }
}

#[test]
fn each_split_draws_only_its_own_templates() {
    for split in [SPLIT_TRAIN, SPLIT_VALIDATION, SPLIT_SEALED] {
        let p = generate_expr(7, 1000, split);
        for i in 0..1000 {
            assert_eq!(split_of_template(p.template[i]), split, "{}", p.text[i]);
            assert_eq!(p.split[i], split);
        }
    }
    let all = generate_expr(5, 2000, SPLIT_ALL);
    let used: std::collections::BTreeSet<u16> = all.template.iter().copied().collect();
    assert_eq!(used.len(), 15, "every expression template is reachable");
}

#[test]
fn literal_sizes_follow_the_split() {
    let train = generate_expr(7, 1000, SPLIT_TRAIN);
    for a in &train.a_text {
        for lit in &parse(a).unwrap().lits {
            assert!(magnitude(lit).len() <= 6, "train literal {lit}");
        }
    }
    for split in [SPLIT_VALIDATION, SPLIT_SEALED] {
        let p = generate_expr(7, 1000, split);
        let mut longest = 0;
        for a in &p.a_text {
            for lit in &parse(a).unwrap().lits {
                longest = longest.max(magnitude(lit).len());
            }
        }
        assert!(longest <= 20, "held-out literal of {longest} digits");
        if split == SPLIT_VALIDATION {
            assert!(longest > 6, "validation literals reach past the train size, got {longest}");
        }
    }
}

#[test]
fn shape_over_two_thousand_problems() {
    let p = generate_expr(5, 2000, SPLIT_ALL);
    let mut parenthesised = 0;
    let mut bare = 0;
    let mut seen = std::collections::BTreeSet::new();
    let mut negative = 0;
    for a in &p.a_text {
        let e = parse(a).unwrap();
        let n = ops_of(&e).len();
        assert!((2..=6).contains(&n), "{a} has {n} operators");
        seen.extend(ops_of(&e));
        if a.contains('(') {
            parenthesised += 1;
        } else {
            bare += 1;
        }
        if e.lits.iter().any(|l| l.starts_with('-')) {
            negative += 1;
        }
    }
    assert!(bare > 0, "some problems have no parentheses, so precedence is tested without them");
    assert!(parenthesised > 0, "and some have parentheses");
    for op in [OP_ADD, OP_SUB, OP_MUL, OP_DIVMOD, OP_POW] {
        assert!(seen.contains(&op), "operator {} never appears", tool_name(op));
    }
    assert!(negative > 0, "negative literals appear");
}

#[test]
fn every_divisor_is_a_non_zero_literal() {
    let p = generate_expr(9, 2000, SPLIT_ALL);
    let mut divisions = 0;
    for a in &p.a_text {
        for t in divisor_tokens(a) {
            divisions += 1;
            assert!(magnitude(&t).chars().any(|c| c.is_ascii_digit()), "{a}: divisor {t:?} is not a literal");
            assert!(magnitude(&t).chars().any(|c| c != '0'), "{a}: zero divisor {t:?}");
        }
    }
    assert!(divisions > 0, "divisions appear");
}

#[test]
fn powers_take_a_literal_base_and_a_small_literal_exponent_and_never_chain() {
    let p = generate_expr(11, 2000, SPLIT_ALL);
    for a in &p.a_text {
        let e = parse(a).unwrap();
        for n in 0..e.len() {
            if e.kind[n] != N_OP || e.op[n] != OP_POW {
                continue;
            }
            let (base, exp) = (e.a[n] as usize, e.b[n] as usize);
            assert_eq!(e.kind[base], N_LIT, "{a}: power base is not a literal");
            assert_eq!(e.kind[exp], N_LIT, "{a}: power exponent is not a literal");
            let lit = &e.lits[e.a[exp] as usize];
            assert!(!lit.starts_with('-'), "{a}: negative exponent {lit}");
            assert!(lit.parse::<u32>().unwrap() <= 20, "{a}: exponent {lit} is not small");
        }
    }
}

#[test]
fn powers_keep_the_digit_budget() {
    // the sum over factors of digits times exponent stays within the generated-size cap
    let p = generate_expr(11, 2000, SPLIT_ALL);
    for a in &p.a_text {
        let e = parse(a).unwrap();
        let mut budget: u64 = 0;
        for n in 0..e.len() {
            if e.kind[n] == N_OP && e.op[n] == OP_POW {
                let base = &e.lits[e.a[e.a[n] as usize] as usize];
                let exp: u64 = e.lits[e.a[e.b[n] as usize] as usize].parse().unwrap();
                budget += magnitude(base).len() as u64 * exp;
            }
        }
        assert!(budget <= GEN_MAX_RESULT_DIGITS, "{a}: digit budget {budget}");
    }
}

#[test]
fn no_generated_expression_returns_an_error() {
    let p = generate_expr(1, 2000, SPLIT_ALL);
    for i in 0..2000 {
        let s = solve(OP_EVAL_EXPR, &p.a_text[i], &p.b_text[i], &DEFAULT_LIMITS);
        assert_eq!(s.calls.status[0], ERR_NONE, "{} -> status {}", p.text[i], s.calls.status[0]);
    }
}

#[test]
fn some_divisions_have_a_remainder_so_rationals_are_exercised() {
    // observed through the engine's trace: a RAT_DIV call appears only where a division is inexact
    let p = generate_expr(1, 2000, SPLIT_ALL);
    let n = (0..2000).filter(|&i| uses_rat_div(&p.a_text[i], &p.b_text[i])).count();
    assert!(n > 0, "no generated problem divides with a non-zero remainder");
}

/// SHA-256 (hex) of the `text` lines of `generate_expr(1, 200, SPLIT_ALL)`, each line followed by a newline.
/// It changes whenever the generator's output changes, so change it only on purpose.
const EXPR_STREAM_DIGEST: &str = "268a37e7dcf0142990818fcf1563e3b761d877f710a4f88016f3072917558aa3";

#[test]
fn the_expression_generator_stream_is_pinned() {
    let p = generate_expr(1, 200, SPLIT_ALL);
    let mut lines = String::new();
    for t in &p.text {
        lines.push_str(t);
        lines.push('\n');
    }
    assert_eq!(sha256_hex(lines.as_bytes()), EXPR_STREAM_DIGEST);
}
