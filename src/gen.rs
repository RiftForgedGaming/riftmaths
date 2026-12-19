//! Seeded problem generator. splitmix64 from the seed; templates are data (15 English
//! patterns per family, pinned once written); the split is by template ID (`id % 5`: 0-2 train,
//! 3 validation, 4 sealed), so a held-out template is a held-out phrasing. Train operands
//! have 1-6 digits, validation and sealed 1-20. Problems never ask for an error: divisors and
//! denominators are non-zero, exponents non-negative and capped so results stay within 200 digits.

use crate::matrix::{SOLVE_INFINITE, SOLVE_NONE, SOLVE_UNIQUE};
use crate::tools::*;

pub mod calc;
pub mod matrix;
pub mod poly;

pub const SPLIT_TRAIN: u8 = 0;
pub const SPLIT_VALIDATION: u8 = 1;
pub const SPLIT_SEALED: u8 = 2;
/// Generate from every template (each problem still carries its own split).
pub const SPLIT_ALL: u8 = 3;

/// Generated operand size cap.
pub const GEN_MAX_RESULT_DIGITS: u64 = 200;

pub const FAMILIES: [u16; 11] = [
    OP_ADD, OP_SUB, OP_MUL, OP_DIVMOD, OP_GCD, OP_POW, OP_RAT_ADD, OP_RAT_SUB, OP_RAT_MUL, OP_RAT_DIV, OP_RAT_REDUCE,
];

/// (family, pattern). The template ID is the row's index within its family. Order is pinned.
pub const TEMPLATES: &[(u16, &str)] = &[
    (OP_ADD, "what is {a} plus {b}"),
    (OP_ADD, "add {a} and {b}"),
    (OP_ADD, "add {b} to {a}"),
    (OP_ADD, "{a} + {b}"),
    (OP_ADD, "find the sum of {a} and {b}"),
    (OP_ADD, "what do you get when you add {a} to {b}"),
    (OP_ADD, "compute {a} plus {b}"),
    (OP_ADD, "sum {a} and {b}"),
    (OP_ADD, "calculate {a} + {b}"),
    (OP_ADD, "what is the total of {a} and {b}"),
    (OP_ADD, "increase {a} by {b}"),
    (OP_ADD, "{a} added to {b} is what"),
    (OP_ADD, "evaluate {a} + {b}"),
    (OP_ADD, "tell me {a} plus {b}"),
    (OP_ADD, "how much is {a} plus {b}"),
    (OP_SUB, "what is {a} minus {b}"),
    (OP_SUB, "subtract {b} from {a}"),
    (OP_SUB, "{a} - {b}"),
    (OP_SUB, "find the difference {a} minus {b}"),
    (OP_SUB, "take {b} away from {a}"),
    (OP_SUB, "compute {a} minus {b}"),
    (OP_SUB, "calculate {a} - {b}"),
    (OP_SUB, "decrease {a} by {b}"),
    (OP_SUB, "what is {b} less than {a}"),
    (OP_SUB, "how much is {a} take away {b}"),
    (OP_SUB, "evaluate {a} - {b}"),
    (OP_SUB, "from {a} subtract {b}"),
    (OP_SUB, "tell me {a} minus {b}"),
    (OP_SUB, "what remains when {b} is subtracted from {a}"),
    (OP_SUB, "reduce {a} by {b}"),
    (OP_MUL, "what is {a} times {b}"),
    (OP_MUL, "multiply {a} by {b}"),
    (OP_MUL, "{a} * {b}"),
    (OP_MUL, "find the product of {a} and {b}"),
    (OP_MUL, "compute {a} times {b}"),
    (OP_MUL, "calculate {a} * {b}"),
    (OP_MUL, "what is {a} multiplied by {b}"),
    (OP_MUL, "evaluate {a} * {b}"),
    (OP_MUL, "how much is {a} times {b}"),
    (OP_MUL, "multiply {a} and {b} together"),
    (OP_MUL, "tell me {a} times {b}"),
    (OP_MUL, "what do you get when you multiply {a} by {b}"),
    (OP_MUL, "the product of {a} with {b}"),
    (OP_MUL, "scale {a} by {b}"),
    (OP_MUL, "{a} lots of {b}"),
    (OP_DIVMOD, "divide {a} by {b} with remainder"),
    (OP_DIVMOD, "what is {a} divided by {b}, quotient and remainder"),
    (OP_DIVMOD, "{a} divmod {b}"),
    (OP_DIVMOD, "find the quotient and remainder of {a} by {b}"),
    (OP_DIVMOD, "compute {a} divided by {b} with remainder"),
    (OP_DIVMOD, "how many times does {b} go into {a} and what is left"),
    (OP_DIVMOD, "long divide {a} by {b}"),
    (OP_DIVMOD, "divide {b} into {a}"),
    (OP_DIVMOD, "what are the quotient and remainder when {a} is divided by {b}"),
    (OP_DIVMOD, "evaluate {a} divmod {b}"),
    (OP_DIVMOD, "calculate {a} / {b} with remainder"),
    (OP_DIVMOD, "share {a} into groups of {b}, how many groups and how many left"),
    (OP_DIVMOD, "integer divide {a} by {b}"),
    (OP_DIVMOD, "tell me {a} divided by {b} with remainder"),
    (OP_DIVMOD, "euclidean division of {a} by {b}"),
    (OP_GCD, "what is the gcd of {a} and {b}"),
    (OP_GCD, "find the greatest common divisor of {a} and {b}"),
    (OP_GCD, "gcd({a}, {b})"),
    (OP_GCD, "compute the highest common factor of {a} and {b}"),
    (OP_GCD, "greatest common divisor of {a} and {b}"),
    (OP_GCD, "what is the largest number dividing both {a} and {b}"),
    (OP_GCD, "calculate gcd of {a} and {b}"),
    (OP_GCD, "find the hcf of {a} and {b}"),
    (OP_GCD, "evaluate gcd({a}, {b})"),
    (OP_GCD, "tell me the gcd of {a} and {b}"),
    (OP_GCD, "what common factor is largest for {a} and {b}"),
    (OP_GCD, "compute gcd {a} {b}"),
    (OP_GCD, "find the greatest common factor of {a} and {b}"),
    (OP_GCD, "what is the biggest divisor shared by {a} and {b}"),
    (OP_GCD, "run euclid on {a} and {b}"),
    (OP_POW, "what is {a} to the power of {b}"),
    (OP_POW, "raise {a} to the {b}"),
    (OP_POW, "{a} ^ {b}"),
    (OP_POW, "compute {a} to the power {b}"),
    (OP_POW, "calculate {a} ^ {b}"),
    (OP_POW, "evaluate {a} ^ {b}"),
    (OP_POW, "what is {a} raised to {b}"),
    (OP_POW, "find {a} to the {b}th power"),
    (OP_POW, "tell me {a} to the power of {b}"),
    (OP_POW, "how much is {a} to the power of {b}"),
    (OP_POW, "take {a} to the power {b}"),
    (OP_POW, "exponentiate {a} by {b}"),
    (OP_POW, "{a} raised to the power {b}"),
    (OP_POW, "power of {a} with exponent {b}"),
    (OP_POW, "what is the {b}th power of {a}"),
    (OP_RAT_ADD, "what is {a} plus {b} as a fraction"),
    (OP_RAT_ADD, "add the fractions {a} and {b}"),
    (OP_RAT_ADD, "{a} + {b} exactly"),
    (OP_RAT_ADD, "find the sum of the fractions {a} and {b}"),
    (OP_RAT_ADD, "add {b} to the fraction {a}"),
    (OP_RAT_ADD, "compute {a} plus {b} in lowest terms"),
    (OP_RAT_ADD, "calculate the fraction {a} + {b}"),
    (OP_RAT_ADD, "what is the exact sum of {a} and {b}"),
    (OP_RAT_ADD, "sum the fractions {a} and {b}"),
    (OP_RAT_ADD, "evaluate {a} + {b} as a fraction"),
    (OP_RAT_ADD, "tell me {a} plus {b} as a fraction"),
    (OP_RAT_ADD, "how much is {a} plus {b} exactly"),
    (OP_RAT_ADD, "add {a} and {b} and simplify"),
    (OP_RAT_ADD, "total of the fractions {a} and {b}"),
    (OP_RAT_ADD, "combine {a} and {b} by adding"),
    (OP_RAT_SUB, "what is {a} minus {b} as a fraction"),
    (OP_RAT_SUB, "subtract the fraction {b} from {a}"),
    (OP_RAT_SUB, "{a} - {b} exactly"),
    (OP_RAT_SUB, "find the difference of the fractions {a} and {b}"),
    (OP_RAT_SUB, "take {b} away from the fraction {a}"),
    (OP_RAT_SUB, "compute {a} minus {b} in lowest terms"),
    (OP_RAT_SUB, "calculate the fraction {a} - {b}"),
    (OP_RAT_SUB, "what is the exact difference {a} minus {b}"),
    (OP_RAT_SUB, "subtract the fractions {a} and {b}"),
    (OP_RAT_SUB, "evaluate {a} - {b} as a fraction"),
    (OP_RAT_SUB, "tell me {a} minus {b} as a fraction"),
    (OP_RAT_SUB, "how much is {a} minus {b} exactly"),
    (OP_RAT_SUB, "subtract {b} from {a} and simplify"),
    (OP_RAT_SUB, "decrease the fraction {a} by {b}"),
    (OP_RAT_SUB, "from the fraction {a} take {b}"),
    (OP_RAT_MUL, "what is {a} times {b} as a fraction"),
    (OP_RAT_MUL, "multiply the fractions {a} and {b}"),
    (OP_RAT_MUL, "{a} * {b} exactly"),
    (OP_RAT_MUL, "find the product of the fractions {a} and {b}"),
    (OP_RAT_MUL, "multiply the fraction {a} by {b}"),
    (OP_RAT_MUL, "compute {a} times {b} in lowest terms"),
    (OP_RAT_MUL, "calculate the fraction {a} * {b}"),
    (OP_RAT_MUL, "what is the exact product of {a} and {b}"),
    (OP_RAT_MUL, "what is {a} of {b}"),
    (OP_RAT_MUL, "evaluate {a} * {b} as a fraction"),
    (OP_RAT_MUL, "tell me {a} times {b} as a fraction"),
    (OP_RAT_MUL, "how much is {a} times {b} exactly"),
    (OP_RAT_MUL, "multiply {a} and {b} and simplify"),
    (OP_RAT_MUL, "scale the fraction {a} by {b}"),
    (OP_RAT_MUL, "the fraction {a} multiplied by {b}"),
    (OP_RAT_DIV, "what is {a} divided by {b} as a fraction"),
    (OP_RAT_DIV, "divide the fraction {a} by {b}"),
    (OP_RAT_DIV, "{a} / {b} exactly"),
    (OP_RAT_DIV, "find the quotient of the fractions {a} and {b}"),
    (OP_RAT_DIV, "divide {a} by the fraction {b}"),
    (OP_RAT_DIV, "compute {a} divided by {b} in lowest terms"),
    (OP_RAT_DIV, "calculate the fraction {a} / {b}"),
    (OP_RAT_DIV, "what is the exact quotient of {a} by {b}"),
    (OP_RAT_DIV, "how many times does {b} fit into {a} exactly"),
    (OP_RAT_DIV, "evaluate {a} / {b} as a fraction"),
    (OP_RAT_DIV, "tell me {a} divided by {b} as a fraction"),
    (OP_RAT_DIV, "how much is {a} over {b} exactly"),
    (OP_RAT_DIV, "divide {a} by {b} and simplify"),
    (OP_RAT_DIV, "multiply {a} by the reciprocal of {b}"),
    (OP_RAT_DIV, "the fraction {a} divided by {b}"),
    (OP_RAT_REDUCE, "reduce {a} over {b}"),
    (OP_RAT_REDUCE, "simplify the fraction {a} over {b}"),
    (OP_RAT_REDUCE, "write {a} over {b} in lowest terms"),
    (OP_RAT_REDUCE, "what is {a} over {b} in simplest form"),
    (OP_RAT_REDUCE, "reduce the fraction with numerator {a} and denominator {b}"),
    (OP_RAT_REDUCE, "simplify {a} divided by {b} as a fraction"),
    (OP_RAT_REDUCE, "put {a} over {b} in lowest terms"),
    (OP_RAT_REDUCE, "cancel common factors in {a} over {b}"),
    (OP_RAT_REDUCE, "express {a} over {b} in lowest terms"),
    (OP_RAT_REDUCE, "what is the reduced form of {a} over {b}"),
    (OP_RAT_REDUCE, "simplify the ratio {a} to {b}"),
    (OP_RAT_REDUCE, "lowest terms of {a} over {b}"),
    (OP_RAT_REDUCE, "tell me {a} over {b} simplified"),
    (OP_RAT_REDUCE, "reduce the ratio of {a} to {b}"),
    (OP_RAT_REDUCE, "make {a} over {b} as simple as possible"),
];

/// splitmix64 (Vigna): advances the state and returns the next output.
pub fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

pub fn split_of_template(template_id: u16) -> u8 {
    match template_id % 5 {
        0..=2 => SPLIT_TRAIN,
        3 => SPLIT_VALIDATION,
        _ => SPLIT_SEALED,
    }
}

/// The patterns of one family, in template-ID order.
pub fn templates_of(family: u16) -> Vec<&'static str> {
    TEMPLATES.iter().filter(|t| t.0 == family).map(|t| t.1).collect()
}

pub fn template_text(family: u16, template_id: u16) -> &'static str {
    templates_of(family)[template_id as usize]
}

/// Generated problems, one row per problem.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Problems {
    pub id: Vec<u32>,
    pub family: Vec<u16>,
    pub template: Vec<u16>,
    pub split: Vec<u8>,
    pub a_text: Vec<String>,
    pub b_text: Vec<String>,
    pub text: Vec<String>,
}

fn below(s: &mut u64, n: u64) -> u64 {
    splitmix64(s) % n
}

/// Digits of a size with exactly `len` digits (leading digit non-zero unless len is 1).
fn digits(s: &mut u64, len: u64) -> String {
    let mut t = String::with_capacity(len as usize);
    for i in 0..len {
        let d = if i == 0 && len > 1 { 1 + below(s, 9) } else { below(s, 10) };
        t.push((b'0' + d as u8) as char);
    }
    t
}

/// A size with 1..=max_len digits; `nonzero` redraws a 0.
fn size_text(s: &mut u64, max_len: u64, nonzero: bool) -> String {
    loop {
        let len = 1 + below(s, max_len);
        let t = digits(s, len);
        if !nonzero || t != "0" {
            return t;
        }
    }
}

fn signed(s: &mut u64, t: String) -> String {
    if !t.starts_with('0') && below(s, 4) == 0 {
        format!("-{t}")
    } else {
        t
    }
}

/// A size, then its sign (a quarter of non-zero operands are negative).
fn signed_size(s: &mut u64, max_len: u64, nonzero: bool) -> String {
    let t = size_text(s, max_len, nonzero);
    signed(s, t)
}

fn gcd_u128(mut x: u128, mut y: u128) -> u128 {
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x
}

/// A fraction "n/d" in lowest terms (d > 0, sign on n); `nonzero` keeps n != 0.
fn fraction(s: &mut u64, max_len: u64, nonzero: bool) -> String {
    let n: u128 = size_text(s, max_len, nonzero).parse().unwrap();
    let d: u128 = size_text(s, max_len, true).parse().unwrap();
    let g = gcd_u128(n, d).max(1);
    signed(s, format!("{}/{}", n / g, d / g))
}

/// Operand texts (a, b) for one problem of `family` with operands up to `max_len` digits.
fn operands(s: &mut u64, family: u16, max_len: u64) -> (String, String) {
    match family {
        OP_DIVMOD | OP_RAT_REDUCE => {
            let a = signed_size(s, max_len, false);
            (a, signed_size(s, max_len, true))
        }
        OP_POW => {
            let a = signed_size(s, max_len, false);
            let la = a.trim_start_matches('-').len() as u64;
            let e_max = (GEN_MAX_RESULT_DIGITS / la).min(20);
            (a, below(s, e_max + 1).to_string())
        }
        OP_RAT_ADD | OP_RAT_SUB | OP_RAT_MUL => (fraction(s, max_len, false), fraction(s, max_len, false)),
        OP_RAT_DIV => (fraction(s, max_len, false), fraction(s, max_len, true)),
        _ => {
            let a = signed_size(s, max_len, false);
            (a, signed_size(s, max_len, false))
        }
    }
}

/// `n` problems from `seed`, from the templates of `split` (or all with SPLIT_ALL).
pub fn generate(seed: u64, n: u32, split: u8) -> Problems {
    let mut s = seed;
    let mut p = Problems::default();
    for id in 0..n {
        let family = FAMILIES[below(&mut s, FAMILIES.len() as u64) as usize];
        let count = templates_of(family).len() as u16;
        let ids: Vec<u16> = (0..count).filter(|&t| split == SPLIT_ALL || split_of_template(t) == split).collect();
        let template = ids[below(&mut s, ids.len() as u64) as usize];
        let tsplit = split_of_template(template);
        let max_len = if tsplit == SPLIT_TRAIN { 6 } else { 20 };
        let (a, b) = operands(&mut s, family, max_len);
        let text = template_text(family, template).replace("{a}", &a).replace("{b}", &b);
        p.id.push(id);
        p.family.push(family);
        p.template.push(template);
        p.split.push(tsplit);
        p.a_text.push(a);
        p.b_text.push(b);
        p.text.push(text);
    }
    p
}

// ------------------------------------------------------------------ expressions

/// Expression templates, a table of its own (`TEMPLATES` is pinned and is not edited). `{e}` is the
/// expression text. Split by template ID exactly as the other families: `id % 5`.
pub const EXPR_TEMPLATES: [&str; 15] = [
    "what is {e}",
    "evaluate {e}",
    "compute {e}",
    "calculate {e}",
    "what is the value of {e}",
    "work out {e}",
    "find {e}",
    "tell me {e}",
    "how much is {e}",
    "simplify {e}",
    "what do you get for {e}",
    "give me the value of {e}",
    "{e} = ?",
    "solve {e}",
    "what does {e} come to",
];

/// Binary operators per generated expression: 2 to 6.
const EXPR_MIN_OPS: usize = 2;
const EXPR_OPS_SPAN: u64 = 5;
/// The largest exponent a generated power takes.
const EXPR_MAX_EXPONENT: u64 = 20;
/// The five operators in the set; a `^` is drawn from the last one only where it may follow.
const EXPR_OPERATORS: [u16; 5] = [OP_ADD, OP_SUB, OP_MUL, OP_DIVMOD, OP_POW];

fn expr_op_text(op: u16) -> &'static str {
    match op {
        OP_ADD => "+",
        OP_SUB => "-",
        OP_MUL => "*",
        OP_DIVMOD => "/",
        _ => "^",
    }
}

fn magnitude_len(lit: &str) -> usize {
    lit.trim_start_matches('-').len()
}

/// One expression as text. Operators are drawn left to right; a `^` never follows another `^`. Each
/// operand is a literal: a divisor (the operand after `/`) is a non-zero literal; the exponent (the
/// operand after `^`) is a small non-negative literal paid for from the digit budget, which is
/// `GEN_MAX_RESULT_DIGITS` over all powers. Parentheses wrap runs of operands, never a divisor, a
/// power's exponent or a power's base, so every power's base and exponent stay bare literals.
fn expression(s: &mut u64, max_len: u64) -> String {
    let k = EXPR_MIN_OPS + below(s, EXPR_OPS_SPAN) as usize;
    let mut ops: Vec<u16> = Vec::with_capacity(k);
    for i in 0..k {
        let pool = if i > 0 && ops[i - 1] == OP_POW { &EXPR_OPERATORS[..4] } else { &EXPR_OPERATORS[..] };
        ops.push(pool[below(s, pool.len() as u64) as usize]);
    }
    let mut lits: Vec<String> = Vec::with_capacity(k + 1);
    let mut budget = 0u64;
    for j in 0..=k {
        let after = if j > 0 { Some(ops[j - 1]) } else { None };
        let lit = if after == Some(OP_POW) {
            let base = magnitude_len(&lits[j - 1]) as u64;
            let room = ((GEN_MAX_RESULT_DIGITS - budget) / base).min(EXPR_MAX_EXPONENT);
            let e = below(s, room + 1);
            budget += base * e;
            e.to_string()
        } else {
            signed_size(s, max_len, after == Some(OP_DIVMOD))
        };
        lits.push(lit);
    }
    // parentheses: non-overlapping runs of two or more operands, drawn about one time in three
    let can_open = |j: usize| j == 0 || !matches!(ops[j - 1], OP_DIVMOD | OP_POW);
    let can_close = |r: usize| r == k || ops[r] != OP_POW;
    let mut starts = vec![false; k + 1];
    let mut ends = vec![false; k + 1];
    let mut j = 0usize;
    while j < k {
        if below(s, 3) == 0 && can_open(j) {
            let closes: Vec<usize> = (j + 1..=k).filter(|&r| can_close(r)).collect();
            if !closes.is_empty() {
                let r = closes[below(s, closes.len() as u64) as usize];
                starts[j] = true;
                ends[r] = true;
                j = r + 1;
                continue;
            }
        }
        j += 1;
    }
    let mut out = String::new();
    for j in 0..=k {
        if starts[j] {
            out.push('(');
        }
        out.push_str(&lits[j]);
        if ends[j] {
            out.push(')');
        }
        if j < k {
            out.push(' ');
            out.push_str(expr_op_text(ops[j]));
            out.push(' ');
        }
    }
    out
}

/// `n` expression problems from `seed`, from the expression templates of `split` (or all with
/// SPLIT_ALL). The expression goes in `a_text`, `b_text` is empty, `text` is the templated English.
/// Every problem is error-free: divisors are non-zero literals, powers take a literal base and a small
/// non-negative literal exponent, and the digit budget keeps every value small.
pub fn generate_expr(seed: u64, n: u32, split: u8) -> Problems {
    let mut s = seed;
    let mut p = Problems::default();
    let ids: Vec<u16> =
        (0..EXPR_TEMPLATES.len() as u16).filter(|&t| split == SPLIT_ALL || split_of_template(t) == split).collect();
    for id in 0..n {
        let template = ids[below(&mut s, ids.len() as u64) as usize];
        let tsplit = split_of_template(template);
        let max_len = if tsplit == SPLIT_TRAIN { 6 } else { 20 };
        let a = expression(&mut s, max_len);
        let text = EXPR_TEMPLATES[template as usize].replace("{e}", &a);
        p.id.push(id);
        p.family.push(OP_EVAL_EXPR);
        p.template.push(template);
        p.split.push(tsplit);
        p.a_text.push(a);
        p.b_text.push(String::new());
        p.text.push(text);
    }
    p
}

// ------------------------------------------------------------------ matrices

/// The matrix families: one opcode each.
pub const MAT_FAMILIES: [u16; 8] = [OP_MAT_ADD, OP_MAT_MUL, OP_MAT_TRANSPOSE, OP_RREF, OP_RANK, OP_DET, OP_INV, OP_MAT_SOLVE];

/// `expected_outcome` of a problem that is not a `MAT_SOLVE`.
pub const NO_OUTCOME: u8 = 255;

/// (family, pattern); `{a}` and `{b}` are matrices in the formal notation `[[1,2],[3,4]]`. Five per
/// family, so the split by template ID (`id % 5`) has all three parts. Order is pinned.
pub const MAT_TEMPLATES: &[(u16, &str)] = &[
    (OP_MAT_ADD, "add the matrices {a} and {b}"),
    (OP_MAT_ADD, "{a} + {b}"),
    (OP_MAT_ADD, "what is the matrix sum {a} plus {b}"),
    (OP_MAT_ADD, "find {a} + {b} as matrices"),
    (OP_MAT_ADD, "sum the matrices {a} and {b}"),
    (OP_MAT_MUL, "multiply the matrices {a} and {b}"),
    (OP_MAT_MUL, "{a} * {b}"),
    (OP_MAT_MUL, "what is the matrix product {a} times {b}"),
    (OP_MAT_MUL, "find the product of matrix {a} with matrix {b}"),
    (OP_MAT_MUL, "compute {a} times {b} as matrices"),
    (OP_MAT_TRANSPOSE, "transpose {a}"),
    (OP_MAT_TRANSPOSE, "what is the transpose of {a}"),
    (OP_MAT_TRANSPOSE, "find the transpose of the matrix {a}"),
    (OP_MAT_TRANSPOSE, "swap the rows and columns of {a}"),
    (OP_MAT_TRANSPOSE, "compute the transpose of {a}"),
    (OP_RREF, "row reduce {a}"),
    (OP_RREF, "what is the reduced row echelon form of {a}"),
    (OP_RREF, "rref {a}"),
    (OP_RREF, "find the rref of the matrix {a}"),
    (OP_RREF, "put {a} in reduced row echelon form"),
    (OP_RANK, "what is the rank of {a}"),
    (OP_RANK, "rank {a}"),
    (OP_RANK, "find the rank of the matrix {a}"),
    (OP_RANK, "how many independent rows does {a} have"),
    (OP_RANK, "compute the rank of {a}"),
    (OP_DET, "what is the determinant of {a}"),
    (OP_DET, "det {a}"),
    (OP_DET, "find the determinant of the matrix {a}"),
    (OP_DET, "compute det {a}"),
    (OP_DET, "evaluate the determinant of {a}"),
    (OP_INV, "what is the inverse of {a}"),
    (OP_INV, "invert {a}"),
    (OP_INV, "find the inverse of the matrix {a}"),
    (OP_INV, "compute the inverse of {a}"),
    (OP_INV, "inverse {a}"),
    (OP_MAT_SOLVE, "solve {a} x = {b}"),
    (OP_MAT_SOLVE, "find x with {a} x = {b}"),
    (OP_MAT_SOLVE, "solve the linear system {a} x = {b}"),
    (OP_MAT_SOLVE, "what x satisfies {a} x = {b}"),
    (OP_MAT_SOLVE, "solve for x: {a} x = {b}"),
];

/// Generated matrix problems, one row per problem. Matrices are row-major cell texts ("n" or "n/d");
/// `b_*` is empty (0 x 0) for the unary families. `expected` is the answer by construction (cell texts in
/// row-major order, or the one scalar), empty for a `MAT_SOLVE` with no solution; `expected_outcome` is the
/// solve outcome code (`SOLVE_UNIQUE`, `SOLVE_NONE`, `SOLVE_INFINITE`), `NO_OUTCOME` for other families.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MatProblems {
    pub id: Vec<u32>,
    pub family: Vec<u16>,
    pub template: Vec<u16>,
    pub split: Vec<u8>,
    pub a_rows: Vec<u32>,
    pub a_cols: Vec<u32>,
    pub a_cells: Vec<Vec<String>>,
    pub b_rows: Vec<u32>,
    pub b_cols: Vec<u32>,
    pub b_cells: Vec<Vec<String>>,
    pub expected: Vec<Vec<String>>,
    pub expected_outcome: Vec<u8>,
    pub text: Vec<String>,
}

/// An exact rational (reduced, d > 0) in i128, the generator's own arithmetic: it shares nothing with the
/// engine, so the construction is a second opinion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fr {
    n: i128,
    d: i128,
}

impl Fr {
    fn new(n: i128, d: i128) -> Fr {
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()).max(1) as i128;
        let s = if d < 0 { -1 } else { 1 };
        Fr { n: s * n / g, d: s * d / g }
    }
    fn int(n: i128) -> Fr {
        Fr { n, d: 1 }
    }
    fn add(self, o: Fr) -> Fr {
        Fr::new(self.n * o.d + o.n * self.d, self.d * o.d)
    }
    fn sub(self, o: Fr) -> Fr {
        Fr::new(self.n * o.d - o.n * self.d, self.d * o.d)
    }
    fn mul(self, o: Fr) -> Fr {
        Fr::new(self.n * o.n, self.d * o.d)
    }
    fn div(self, o: Fr) -> Fr {
        Fr::new(self.n * o.d, self.d * o.n)
    }
    fn text(self) -> String {
        if self.d == 1 {
            self.n.to_string()
        } else {
            format!("{}/{}", self.n, self.d)
        }
    }
    fn small(self, bound: i128) -> bool {
        self.n.abs() <= bound && self.d <= bound
    }
}

type Mx = Vec<Vec<Fr>>;

fn mx_zero(r: usize, c: usize) -> Mx {
    vec![vec![Fr::int(0); c]; r]
}

fn mx_id(n: usize) -> Mx {
    let mut m = mx_zero(n, n);
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = Fr::int(1);
    }
    m
}

fn mx_mul(a: &Mx, b: &Mx) -> Mx {
    let (r, n, c) = (a.len(), b.len(), b.first().map_or(0, |x| x.len()));
    let mut out = mx_zero(r, c);
    for i in 0..r {
        for j in 0..c {
            let mut acc = Fr::int(0);
            for k in 0..n {
                acc = acc.add(a[i][k].mul(b[k][j]));
            }
            out[i][j] = acc;
        }
    }
    out
}

fn mx_t(a: &Mx, rows: usize, cols: usize) -> Mx {
    let mut out = mx_zero(cols, rows);
    for i in 0..rows {
        for j in 0..cols {
            out[j][i] = a[i][j];
        }
    }
    out
}

fn mx_cells(a: &Mx) -> Vec<String> {
    a.iter().flat_map(|r| r.iter().map(|x| x.text())).collect()
}

fn mx_small(a: &Mx, bound: i128) -> bool {
    a.iter().all(|r| r.iter().all(|x| x.small(bound)))
}

/// An elementary row operation.
#[derive(Clone, Copy, Debug)]
enum Elem {
    Swap(usize, usize),
    /// row i += c row j
    AddMul(usize, usize, Fr),
    /// row i *= s
    Scale(usize, Fr),
}

/// Entries of generated matrices and answers stay within this, so every trace stays small.
const MAT_GEN_BOUND: i128 = 1000;

fn draw_elem(s: &mut u64, rows: usize, rational: bool) -> Elem {
    let kind = if rows < 2 { 2 } else { below(s, 3) };
    match kind {
        0 => {
            let i = below(s, rows as u64) as usize;
            let j = (i + 1 + below(s, rows as u64 - 1) as usize) % rows;
            Elem::Swap(i, j)
        }
        1 => {
            let i = below(s, rows as u64) as usize;
            let j = (i + 1 + below(s, rows as u64 - 1) as usize) % rows;
            let c = if rational && below(s, 6) == 0 {
                Fr::new(if below(s, 2) == 0 { 1 } else { -1 }, 2)
            } else {
                let v = 1 + below(s, 3) as i128;
                Fr::int(if below(s, 2) == 0 { v } else { -v })
            };
            Elem::AddMul(i, j, c)
        }
        _ => {
            let i = below(s, rows as u64) as usize;
            let f = if rational && below(s, 4) == 0 {
                [Fr::new(1, 2), Fr::new(1, 3), Fr::new(-1, 2), Fr::new(2, 3)][below(s, 4) as usize]
            } else {
                [Fr::int(2), Fr::int(3), Fr::int(-1), Fr::int(-2)][below(s, 4) as usize]
            };
            Elem::Scale(i, f)
        }
    }
}

fn apply_rows(m: &mut Mx, e: Elem) {
    match e {
        Elem::Swap(i, j) => m.swap(i, j),
        Elem::AddMul(i, j, c) => {
            for k in 0..m[i].len() {
                m[i][k] = m[i][k].add(c.mul(m[j][k]));
            }
        }
        Elem::Scale(i, f) => {
            for k in 0..m[i].len() {
                m[i][k] = m[i][k].mul(f);
            }
        }
    }
}

/// Number of elementary operations for a matrix with `rows` rows.
fn elem_count(s: &mut u64, rows: usize) -> usize {
    rows + below(s, rows as u64 + 1) as usize
}

/// A square matrix as a product of elementary matrices (applied to the identity), with its inverse and
/// determinant tracked alongside: A' = E A gives A'^-1 = A^-1 E^-1 (a column operation) and det A' = det E det A.
fn square_by_construction(s: &mut u64, n: usize, rational: bool) -> (Mx, Mx, Fr) {
    let (mut a, mut inv, mut det) = (mx_id(n), mx_id(n), Fr::int(1));
    for _ in 0..elem_count(s, n) {
        grow(draw_elem(s, n, rational), &mut a, &mut inv, &mut det);
    }
    (a, inv, det)
}

fn grow(e: Elem, a: &mut Mx, inv: &mut Mx, det: &mut Fr) {
    apply_rows(a, e);
    match e {
        Elem::Swap(i, j) => {
            *det = Fr::int(0).sub(*det);
            for row in inv.iter_mut() {
                row.swap(i, j);
            }
        }
        Elem::AddMul(i, j, c) => {
            for row in inv.iter_mut() {
                row[j] = row[j].sub(c.mul(row[i]));
            }
        }
        Elem::Scale(i, f) => {
            *det = det.mul(f);
            for row in inv.iter_mut() {
                row[i] = row[i].div(f);
            }
        }
    }
}

/// A random entry: an integer in -9..=9, a fraction one time in `frac_one_in` (0 = never).
fn entry(s: &mut u64, frac_one_in: u64) -> Fr {
    let v = below(s, 19) as i128 - 9;
    if frac_one_in > 0 && below(s, frac_one_in) == 0 {
        Fr::new(v, 2 + below(s, 5) as i128)
    } else {
        Fr::int(v)
    }
}

fn random_mx(s: &mut u64, r: usize, c: usize, frac_one_in: u64) -> Mx {
    (0..r).map(|_| (0..c).map(|_| entry(s, frac_one_in)).collect()).collect()
}

/// An RREF of rank `r` (r distinct pivot columns chosen at random): 1 at each pivot, 0 elsewhere in a
/// pivot column and left of the pivot, a small entry (often 0) right of it in the free columns.
fn rref_by_construction(s: &mut u64, m: usize, n: usize, r: usize, rational: bool) -> (Mx, Vec<usize>) {
    let mut cols: Vec<usize> = (0..n).collect();
    for i in 0..r {
        let j = i + below(s, (n - i) as u64) as usize;
        cols.swap(i, j);
    }
    let mut pivots: Vec<usize> = cols[..r].to_vec();
    pivots.sort_unstable();
    let mut e = mx_zero(m, n);
    for (i, &pc) in pivots.iter().enumerate() {
        e[i][pc] = Fr::int(1);
        for j in pc + 1..n {
            if !pivots.contains(&j) && below(s, 5) < 3 {
                let v = below(s, 9) as i128 - 4;
                e[i][j] = if rational && below(s, 8) == 0 { Fr::new(v, 2) } else { Fr::int(v) };
            }
        }
    }
    (e, pivots)
}

/// The formal notation of a matrix: "[[1,2],[3,4]]".
fn notation(rows: usize, cols: usize, cells: &[String]) -> String {
    let rs: Vec<String> = (0..rows).map(|i| format!("[{}]", cells[i * cols..(i + 1) * cols].join(","))).collect();
    format!("[{}]", rs.join(","))
}

/// One built problem: operands, the answer by construction, the solve outcome.
struct Built {
    a: Mx,
    b: Option<Mx>,
    expected: Vec<String>,
    outcome: u8,
}

fn build(s: &mut u64, family: u16) -> Option<Built> {
    let dim = |s: &mut u64| 1 + below(s, 6) as usize;
    let built = match family {
        OP_MAT_ADD => {
            let (m, n) = (dim(s), dim(s));
            let (a, b) = (random_mx(s, m, n, 6), random_mx(s, m, n, 6));
            let sum: Mx = (0..m).map(|i| (0..n).map(|j| a[i][j].add(b[i][j])).collect()).collect();
            Built { expected: mx_cells(&sum), a, b: Some(b), outcome: NO_OUTCOME }
        }
        OP_MAT_MUL => {
            let (m, c, k) = (dim(s), dim(s), dim(s));
            let (a, b) = (random_mx(s, m, c, 6), random_mx(s, c, k, 6));
            Built { expected: mx_cells(&mx_mul(&a, &b)), a, b: Some(b), outcome: NO_OUTCOME }
        }
        OP_MAT_TRANSPOSE => {
            let (m, n) = (dim(s), dim(s));
            let a = random_mx(s, m, n, 6);
            Built { expected: mx_cells(&mx_t(&a, m, n)), a, b: None, outcome: NO_OUTCOME }
        }
        OP_DET => {
            let n = dim(s);
            let rational = below(s, 5) == 0;
            let (a, _, det) = square_by_construction(s, n, rational);
            Built { expected: vec![det.text()], a, b: None, outcome: NO_OUTCOME }
        }
        OP_INV => {
            let n = dim(s);
            let rational = below(s, 5) == 0;
            let (a, inv, _) = square_by_construction(s, n, rational);
            Built { expected: mx_cells(&inv), a, b: None, outcome: NO_OUTCOME }
        }
        OP_RANK => {
            let (m, n) = (dim(s), dim(s));
            let r = below(s, m.min(n) as u64 + 1) as usize;
            let mut a = mx_zero(m, n);
            for (i, row) in a.iter_mut().enumerate().take(r) {
                row[i] = Fr::int(1);
            }
            for _ in 0..elem_count(s, m) {
                let e = draw_elem(s, m, false);
                apply_rows(&mut a, e);
            }
            // column operations: the same operations on the transpose
            let mut t = mx_t(&a, m, n);
            for _ in 0..elem_count(s, n) {
                let e = draw_elem(s, n, false);
                apply_rows(&mut t, e);
            }
            let a = mx_t(&t, n, m);
            Built { expected: vec![r.to_string()], a, b: None, outcome: NO_OUTCOME }
        }
        OP_RREF => {
            let (m, n) = (dim(s), dim(s));
            let r = below(s, m.min(n) as u64 + 1) as usize;
            let rational = below(s, 4) == 0;
            let (e, _) = rref_by_construction(s, m, n, r, rational);
            let mut a = e.clone();
            for _ in 0..elem_count(s, m) {
                let op = draw_elem(s, m, rational);
                apply_rows(&mut a, op);
            }
            Built { expected: mx_cells(&e), a, b: None, outcome: NO_OUTCOME }
        }
        _ => {
            // MAT_SOLVE: choose the RREF and the solution first, then the system is E [R | R X0 (+ e_z)]
            let outcome = below(s, 3) as u8;
            let (m, n, r) = match outcome {
                SOLVE_UNIQUE => {
                    let n = dim(s);
                    (n + below(s, (7 - n) as u64) as usize, n, n)
                }
                SOLVE_INFINITE => {
                    let n = 1 + dim(s).min(5);
                    let r = below(s, n as u64) as usize;
                    (r.max(1) + below(s, (7 - r.max(1)) as u64) as usize, n, r)
                }
                _ => {
                    let m = 2 + below(s, 5) as usize;
                    let n = dim(s);
                    (m, n, below(s, (m - 1).min(n) as u64 + 1) as usize)
                }
            };
            let k = 1 + below(s, 3) as usize;
            let rational = below(s, 5) == 0;
            let (e, pivots) = rref_by_construction(s, m, n, r, rational);
            let mut x0 = mx_zero(n, k);
            for &pc in &pivots {
                for j in 0..k {
                    x0[pc][j] = entry(s, if rational { 5 } else { 0 });
                }
            }
            let mut c = mx_mul(&e, &x0);
            if outcome == SOLVE_NONE {
                c[r][0] = c[r][0].add(Fr::int(1));
            }
            let mut aug: Mx = (0..m).map(|i| e[i].iter().chain(c[i].iter()).copied().collect()).collect();
            for _ in 0..elem_count(s, m) {
                let op = draw_elem(s, m, rational);
                apply_rows(&mut aug, op);
            }
            let a: Mx = aug.iter().map(|row| row[..n].to_vec()).collect();
            let b: Mx = aug.iter().map(|row| row[n..].to_vec()).collect();
            let expected = if outcome == SOLVE_NONE { Vec::new() } else { mx_cells(&x0) };
            Built { expected, a, b: Some(b), outcome }
        }
    };
    // entries and answer cells stay small, so every trace does too (an inverse's denominators come from
    // the scalings only)
    let operands_small = mx_small(&built.a, MAT_GEN_BOUND) && built.b.as_ref().map_or(true, |m| mx_small(m, MAT_GEN_BOUND));
    let answer_small = built.expected.iter().all(|t| t.split('/').all(|p| p.trim_start_matches('-').len() <= 4));
    if operands_small && answer_small {
        Some(built)
    } else {
        None
    }
}

/// `n` matrix problems from `seed`: every family from `MAT_FAMILIES`, the answer built first (a matrix is
/// a product of chosen elementary matrices, so its inverse and determinant are known; an RREF and a
/// solution are chosen and the system is row-operated from them). Sizes 1 to 6; entries bounded by
/// `MAT_GEN_BOUND`; some matrices have rational cells. Problems never ask for an error.
pub fn generate_matrix(seed: u64, n: u32) -> MatProblems {
    let mut s = seed ^ 0x6d31_315f_354d_5831;
    let mut p = MatProblems::default();
    for id in 0..n {
        let family = MAT_FAMILIES[below(&mut s, MAT_FAMILIES.len() as u64) as usize];
        let templates: Vec<&str> = MAT_TEMPLATES.iter().filter(|t| t.0 == family).map(|t| t.1).collect();
        let template = below(&mut s, templates.len() as u64) as usize;
        let built = loop {
            if let Some(b) = build(&mut s, family) {
                break b;
            }
        };
        let (ar, ac) = (built.a.len(), built.a.first().map_or(0, |r| r.len()));
        let a_cells = mx_cells(&built.a);
        let (br, bc, b_cells) = match &built.b {
            Some(b) => (b.len(), b.first().map_or(0, |r| r.len()), mx_cells(b)),
            None => (0, 0, Vec::new()),
        };
        let b_text = if built.b.is_some() { notation(br, bc, &b_cells) } else { String::new() };
        let text = templates[template].replace("{a}", &notation(ar, ac, &a_cells)).replace("{b}", &b_text);
        p.id.push(id);
        p.family.push(family);
        p.template.push(template as u16);
        p.split.push(split_of_template(template as u16));
        p.a_rows.push(ar as u32);
        p.a_cols.push(ac as u32);
        p.a_cells.push(a_cells);
        p.b_rows.push(br as u32);
        p.b_cols.push(bc as u32);
        p.b_cells.push(b_cells);
        p.expected.push(built.expected);
        p.expected_outcome.push(built.outcome);
        p.text.push(text);
    }
    p
}
