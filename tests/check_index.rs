//! The checker reads numbers (row and value indices, opcodes) from the trace and the calls table. An impossible one
//! must be judged, never panic. The traces stay small, so every row kind of every polynomial opcode is swept.

use std::panic::{catch_unwind, AssertUnwindSafe};

use riftmaths::check::{check_call, check_trace, nested_verdicts, V_PASS, V_WRONG};
use riftmaths::engine::call;
use riftmaths::poly::parse_poly;
use riftmaths::run::{limits_for, solve, Solved};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

/// Small inputs, so that together their traces hold every row kind the polynomial opcodes write.
const INPUTS: [(u16, &str, &str); 27] = [
    (OP_POLY_ADD, "2x + 1", "(1/2)x - 1"),
    (OP_POLY_SUB, "x^2 + 1", "x"),
    (OP_POLY_MUL, "x + 1", "(1/2)x - 1"),
    (OP_POLY_DIVMOD, "x^2 + 1", "2x - 1"),
    (OP_POLY_PREM, "x^2 + 1", "2x - 1"),
    (OP_POLY_CONTENT, "6x + 4", ""),
    (OP_POLY_EXQUO, "x^2 - 1", "x - 1"),
    (OP_POLY_DERIV, "3x^2 + x", ""),
    (OP_POLY_GCD, "x^2 - 1", "x + 1"),
    (OP_POLY_SQFREE, "x^3 - x^2 - x + 1", ""),
    (OP_POLY_RATROOTS, "2x^2 - x", ""),
    (OP_POLY_FACTOR, "x^2 - 1", ""),
    (OP_POLY_FACTOR, "x^2 + x + 1", ""),
    (OP_POLY_FACTOR, "x^4 + 4", ""),
    (OP_POLY_FACTOR, "x^4 + 1", ""),
    (OP_POLY_REALROOTS, "x^2 - 2", ""),
    (OP_POLY_REALROOTS, "x^3 - x", ""),
    (OP_POLY_REALROOTS, "0", ""),
    // refused: a degree no table can be laid out for
    (OP_POLY_REALROOTS, "x^4294967295 - 1", ""),
    (OP_POLY_MUL, "x^4294967295 - 1", "x"),
    // the checker reads these the same way (matrices by their number of rows: 2 here, the cells in row order)
    (OP_RREF, "0 2 1 3", ""),
    (OP_DET, "2 1 4 3", ""),
    (OP_INV, "2 1 4 3", ""),
    (OP_MAT_SOLVE, "1 2 2 4", "1 2"),
    (OP_GCD, "12", "18"),
    (OP_RAT_ADD, "1/2", "1/3"),
    (OP_POW, "3", "4"),
];

/// A solved trace, with one value of every kind added to its arena for a forged index to point at.
fn traced(op: u16, f: &str, g: &str) -> (Solved, Vec<u32>) {
    let mut s = if (OP_MAT_ADD..=OP_MAT_SOLVE).contains(&op) {
        let mut s = Solved { arena: arena_new(), trace: trace_new(), calls: calls_new(), args: [NO_VALUE; 3], expr: String::new() };
        for (k, text) in [f, g].into_iter().enumerate().filter(|x| !x.1.is_empty()) {
            let ids: Vec<u32> = text.split(' ').map(|t| push_text(&mut s.arena, t).unwrap()).collect();
            s.args[k] = push_mat(&mut s.arena, 2, ids.len() as u32 / 2, &ids);
        }
        call(op, s.args, &mut s.arena, &mut s.trace, &mut s.calls, &limits_for(op));
        s
    } else {
        solve(op, f, g, &limits_for(op))
    };
    assert_ne!(check_trace(&s.arena, &s.trace, &s.calls), V_WRONG, "{op} {f}");
    let a = &mut s.arena;
    let mut v: Vec<u32> = ["0", "1", "-7", "3/4", "123456789012345678901234567890"].iter().map(|t| push_text(a, t).unwrap()).collect();
    v.extend(["0", "5", "x", "(1/2)x^2 - 1/3", "x^9 - 3", "2x^64 + x + 1", "x^65 - 1", "x^4294967295 - 1"].iter().map(|t| parse_poly(a, t).unwrap()));
    let (one, half) = (v[1], v[3]);
    v.push(push_mat(a, 1, 2, &[one, half]));
    v.push(push_mat(a, 2, 2, &[one, one, one, one]));
    v.push(push_mat(a, 0, 0, &[]));
    let items = [v[7], v[8], half];
    v.push(push_list(a, &items));
    v.push(push_list(a, &[]));
    let (minus, huge, f) = (v[2], v[4], v[7]);
    v.push(push_list(a, &[one]));
    v.push(push_list(a, &[minus]));
    v.push(push_list(a, &[huge]));
    v.push(push_list(a, &[f]));
    (s, v)
}

/// The verdict, or where the checker panicked.
fn judged(s: &Solved) -> Result<u8, ()> {
    catch_unwind(AssertUnwindSafe(|| {
        nested_verdicts(&s.arena, &s.trace);
        check_trace(&s.arena, &s.trace, &s.calls)
    }))
    .map_err(|_| ())
}

/// The rows to change: the first two and the last of each row kind (a call's by its opcode).
fn sample(t: &Trace) -> Vec<usize> {
    let mut seen: std::collections::BTreeMap<(u16, u32), Vec<usize>> = Default::default();
    for i in 0..t.kind.len() {
        let op = if t.kind[i] == K_CALL { t.ins[i][0] } else { 0 };
        seen.entry((t.kind[i], op)).or_default().push(i);
    }
    let mut out: Vec<usize> = seen.values().flat_map(|r| [r[0], r[1 % r.len()], r[r.len() - 1]]).collect();
    out.sort();
    out.dedup();
    out
}

/// Sets field `f` of row `i`: 0 parent, 1-3 ins, 4-5 outs, 6 pos.
fn set(t: &mut Trace, i: usize, f: usize, x: u32) {
    match f {
        0 => t.parent[i] = x,
        1..=3 => t.ins[i][f - 1] = x,
        4 | 5 => t.outs[i][f - 4] = x,
        _ => t.pos[i] = x,
    }
}

#[test]
fn no_number_in_a_trace_row_makes_the_checker_panic() {
    let mut bad = 0;
    for (op, f, g) in INPUTS {
        let (mut s, kinds) = traced(op, f, g);
        let rows = s.trace.kind.len() as u32;
        let len = s.arena.kind.len() as u32;
        let whole = s.trace.clone();
        for i in sample(&whole) {
            for field in 0..7 {
                let mut xs = vec![0, 1, 2, i as u32, i as u32 + 1, rows - 1, rows, rows + 5, len, u32::MAX - 1, u32::MAX];
                if field > 0 {
                    xs.extend(&kinds);
                }
                if field == 1 && whole.kind[i] == K_CALL {
                    xs.extend(0..40);
                    xs.extend([65_537, 65_536 + OP_POLY_GCD as u32]);
                }
                for x in xs {
                    set(&mut s.trace, i, field, x);
                    let v = judged(&s);
                    if v.is_err() {
                        bad += 1;
                        println!("{op} {f}: row {i} kind {} field {field} = {x}", whole.kind[i]);
                    }
                    // a row comes after its parent, or has none
                    if field == 0 && x != NO_PARENT && x >= i as u32 {
                        assert_eq!(v, Ok(V_WRONG), "{op} {f}: row {i} under row {x}");
                    }
                }
                s.trace = whole.clone();
            }
        }
    }
    assert_eq!(bad, 0);
}

#[test]
fn no_number_in_the_calls_table_makes_the_checker_panic() {
    let mut bad = 0;
    for (op, f, g) in INPUTS {
        let (mut s, kinds) = traced(op, f, g);
        let whole = s.calls.clone();
        let (rows, len) = (s.trace.kind.len() as u32, s.arena.kind.len() as u32);
        let mut xs = vec![0, 1, 2, rows - 1, rows, len, u32::MAX - 1, u32::MAX];
        xs.extend(&kinds);
        for opcode in (0..40).chain([u16::MAX]) {
            for field in 0..10 {
                for &x in &xs {
                    s.calls.opcode[0] = opcode;
                    match field {
                        0..=2 => s.calls.args[0][field] = x,
                        3 => s.calls.result[0] = x,
                        4..=7 => s.calls.aux[0][field - 4] = x,
                        8 => s.calls.first_step[0] = x,
                        _ => s.calls.step_count[0] = x,
                    }
                    if judged(&s).is_err() {
                        bad += 1;
                        println!("{op} {f}: as {opcode}, field {field} = {x}");
                    }
                    s.calls = whole.clone();
                }
            }
        }
    }
    assert_eq!(bad, 0);
}

/// Several numbers changed at once. `INDEX_ROUNDS` sets how many times (per input).
#[test]
fn no_mix_of_changes_makes_the_checker_panic() {
    let rounds: u32 = std::env::var("INDEX_ROUNDS").ok().and_then(|x| x.parse().ok()).unwrap_or(300);
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 20) as usize % n
    };
    let mut bad = 0;
    for (op, f, g) in INPUTS {
        let (mut s, kinds) = traced(op, f, g);
        let whole = s.trace.clone();
        let (rows, len) = (whole.kind.len(), s.arena.kind.len());
        let picked = sample(&whole);
        for _ in 0..rounds {
            let mut done = Vec::new();
            for _ in 0..2 + next(3) {
                let i = picked[next(picked.len())];
                let field = next(7);
                let x = match next(4) {
                    0 => kinds[next(kinds.len())],
                    1 => next(len) as u32,
                    2 => next(36) as u32,
                    _ => next(rows) as u32,
                };
                // a parent the checker would read: an earlier row
                let x = if field == 0 { next(i.max(1)) as u32 } else { x };
                set(&mut s.trace, i, field, x);
                done.push((i, field, x));
                if next(4) == 0 {
                    s.trace.kind[i] = next(56) as u16;
                }
            }
            if judged(&s).is_err() {
                bad += 1;
                println!("{op} {f}: {done:?}");
            }
            s.trace = whole.clone();
        }
    }
    assert_eq!(bad, 0);
}

/// A rejected split point moved under a later interval was never read.
#[test]
fn a_row_cannot_hide_under_a_later_one() {
    let s = solve(OP_POLY_REALROOTS, "x^3 - 6x^2 + 11x - 6", "", &limits_for(OP_POLY_REALROOTS));
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS);
    let t = &s.trace;
    let mut tried = 0;
    for i in (0..t.kind.len()).filter(|&i| t.kind[i] == K_SPLIT_POINT) {
        for j in (i + 1..t.kind.len()).filter(|&j| t.kind[j] == K_ROOT_INTERVAL) {
            let mut b = t.clone();
            b.parent[i] = j as u32;
            assert_eq!(check_trace(&s.arena, &b, &s.calls), V_WRONG, "row {i} under row {j}");
            tried += 1;
        }
    }
    assert!(tried > 0);
}

/// The rows only a long recombination writes: S₄ (√2 + √3 + √5 + √7), whose candidates are dropped by the coefficient bound.
#[test]
fn the_recombination_rows_are_swept_too() {
    let f = "x^16 - 136x^14 + 6476x^12 - 141912x^10 + 1513334x^8 - 7453176x^6 + 13950764x^4 - 5596840x^2 + 46225";
    let (mut s, kinds) = traced(OP_POLY_FACTOR, f, "");
    let whole = s.trace.clone();
    let find = |k: u16| whole.kind.iter().position(|&x| x == k).unwrap_or_else(|| panic!("no row of kind {k}"));
    let mut bad = 0;
    for i in [find(K_COEFF_BOUND), find(K_RECOMBINE), find(K_FACTOR_PRIME)] {
        for field in 0..7 {
            for &x in kinds.iter().chain(&[0, 1, 17, i as u32 - 1, i as u32, whole.kind.len() as u32, u32::MAX - 1, u32::MAX]) {
                set(&mut s.trace, i, field, x);
                if judged(&s).is_err() {
                    bad += 1;
                    println!("row {i} kind {} field {field} = {x}", whole.kind[i]);
                }
            }
            s.trace = whole.clone();
        }
    }
    assert_eq!(bad, 0);
}

/// x^4294967295 · x is not 1: the exponents' sum wrapped, and the checker passed it.
#[test]
fn exponents_do_not_wrap() {
    let mut a = arena_new();
    let v: Vec<u32> = ["x^4294967295", "x", "1"].iter().map(|t| parse_poly(&mut a, t).unwrap()).collect();
    assert_eq!(check_call(OP_POLY_MUL, [v[0], v[1], NO_VALUE], v[2], [NO_VALUE; 4], ERR_NONE, &a), V_WRONG);
    assert_eq!(check_call(OP_POLY_EXQUO, [v[2], v[1], NO_VALUE], v[0], [NO_VALUE; 4], ERR_NONE, &a), V_WRONG);
}
