//! The checker proves integer, fraction and matrix answers
//! exactly, and the answer a trace prints is the answer that was checked.

use riftmaths::check::*;
use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::gen::{generate, generate_expr, generate_matrix, SPLIT_ALL};
use riftmaths::matrix::{SOLVE_INFINITE, SOLVE_UNIQUE};
use riftmaths::run::{limits_for, solve, solve_matrix_problem, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

/// The product of the checker's three fixed primes, about 2.3·10^36. An answer off by a multiple of it used to pass.
const M: u128 = ((1u128 << 61) - 1) * 1_000_000_007 * 998_244_353;

/// 10^n mod M.
fn ten_mod(n: u32) -> String {
    (0..n).fold(1u128, |x, _| x * 10 % M).to_string()
}

/// r + 1000·M, 40 digits: past the range of an i128 (r below 1000).
fn long(r: u32) -> String {
    format!("{M}{r:03}")
}

fn judge(op: u16, args: [&str; 2], res: &str, aux: &[&str]) -> u8 {
    let mut a = arena_new();
    let mut v = |t: &str| push_text(&mut a, t).unwrap();
    let (x, y, r) = (v(args[0]), v(args[1]), v(res));
    let mut ax = [NO_VALUE; 4];
    for (i, t) in aux.iter().enumerate() {
        ax[i] = v(t);
    }
    check_call(op, [x, y, NO_VALUE], r, ax, ERR_NONE, &a)
}

#[test]
fn a_forged_integer_or_fraction_is_refused() {
    let m = |k: u128, r: u128| (k * M + r).to_string();
    let cases: Vec<(u16, [&str; 2], String, Vec<String>, String, Vec<String>)> = vec![
        // opcode, arguments, the right answer (and its aux), the forged one
        (OP_DIVMOD, ["7", "2"], "3".into(), vec!["1".into()], m(1, 3), vec!["1".into()]),
        (OP_POW, ["2", "3"], "8".into(), vec![], m(1, 8), vec![]),
        (OP_RAT_ADD, ["1/2", "1/3"], "5/6".into(), vec![], format!("{}/6", m(6, 5)), vec![]),
        (OP_RAT_SUB, ["1/2", "1/3"], "1/6".into(), vec![], format!("{}/6", m(6, 1)), vec![]),
        (OP_RAT_MUL, ["1/2", "1/3"], "1/6".into(), vec![], format!("{}/6", m(6, 1)), vec![]),
        (OP_RAT_DIV, ["1/2", "1/3"], "3/2".into(), vec![], format!("{}/2", m(2, 3)), vec![]),
        (OP_RAT_REDUCE, ["6", "4"], "3/2".into(), vec![], format!("{}/2", m(2, 3)), vec![]),
        (OP_MUL, ["1000000000000000000000000000000"; 2], format!("1{}", "0".repeat(60)), vec![], ten_mod(60), vec![]),
        (OP_ADD, ["2", "2"], "4".into(), vec![], long(4), vec![]),
        (OP_SUB, ["5", "3"], "2".into(), vec![], long(2), vec![]),
        (OP_MUL, ["2", "3"], "6".into(), vec![], long(6), vec![]),
        (OP_GCD, ["12", "18"], "6".into(), ["2", "3", "-1", "1"].map(String::from).into(), long(6), ["2", "3", "-1", "1"].map(String::from).into()),
        (OP_GCD, ["12", "18"], "6".into(), ["2", "3", "-1", "1"].map(String::from).into(), "6".into(), [m(1, 2).as_str(), "3", "-1", "1"].map(String::from).into()),
    ];
    for (op, args, right, aux, forged, faux) in &cases {
        let s = |v: &Vec<String>| v.clone();
        let (aux, faux) = (s(aux), s(faux));
        let of = |v: &[String]| -> Vec<&'static str> { v.iter().map(|x| &*Box::leak(x.clone().into_boxed_str())).collect() };
        assert_eq!(judge(*op, *args, right, &of(&aux)), V_PASS, "{op} {args:?} = {right}");
        assert_eq!(judge(*op, *args, forged, &of(&faux)), V_WRONG, "{op} {args:?} = {forged}");
    }
    // 4^e = 1 modulo every fixed prime
    assert_eq!(judge(OP_POW, ["4", "7611613229669679104"], "1", &[]), V_WRONG);
    // an unreduced fraction past an i128: both parts times 7
    let (n, d) = ("7".repeat(45), format!("7{}", "0".repeat(44)));
    assert_eq!(judge(OP_RAT_REDUCE, [&n, &d], &format!("{n}/{d}"), &[]), V_WRONG);
}

#[test]
fn a_forged_expression_value_is_refused() {
    let mut a = arena_new();
    let right = push_text(&mut a, &format!("1{}", "0".repeat(60))).unwrap();
    let forged = push_text(&mut a, &ten_mod(60)).unwrap();
    let text = "10^30 * 10^30";
    assert_eq!(check_expr(text, right, ERR_NONE, &a), V_PASS);
    assert_eq!(check_expr(text, forged, ERR_NONE, &a), V_WRONG);
    let forged = push_text(&mut a, &long(4)).unwrap();
    assert_eq!(check_expr("2 + 2", forged, ERR_NONE, &a), V_WRONG);
}

#[test]
fn a_forged_matrix_is_refused() {
    let mut a = arena_new();
    let mut mat = |cells: &[&str], rows: u32| {
        let ids: Vec<u32> = cells.iter().map(|t| push_text(&mut a, t).unwrap()).collect();
        push_mat(&mut a, rows, ids.len() as u32 / rows, &ids)
    };
    let off = |r: u128| (M + r).to_string();
    let half = format!("{}/2", 2 * M + 1);
    let two = mat(&["2"], 1);
    let four = mat(&["4"], 1);
    let row = mat(&["2", "4"], 1);
    let (sum, half, unit) = (mat(&[&off(4)], 1), mat(&[&half], 1), mat(&["1", &off(2)], 1));
    let x1 = mat(&[&off(2)], 1);
    let (x2, x2f) = (mat(&["2", "0"], 2), mat(&[&off(2), "0"], 2));
    let (nb, nbf) = (mat(&["-2", "1"], 2), mat(&[&off(0), "1"], 2));
    let mut int = |t: String| push_text(&mut a, &t).unwrap();
    let (one, uniq, inf) = (int("1".into()), int(SOLVE_UNIQUE.to_string()), int(SOLVE_INFINITE.to_string()));
    let na = NO_VALUE;
    let j = |op, args: [u32; 2], r, aux: [u32; 2]| check_call(op, [args[0], args[1], na], r, [aux[0], aux[1], na, na], ERR_NONE, &a);
    assert_eq!(j(OP_MAT_ADD, [two, two], four, [na, na]), V_PASS);
    assert_eq!(j(OP_MAT_ADD, [two, two], sum, [na, na]), V_WRONG);
    assert_eq!(j(OP_MAT_MUL, [two, two], four, [na, na]), V_PASS);
    assert_eq!(j(OP_MAT_MUL, [two, two], sum, [na, na]), V_WRONG);
    assert_eq!(j(OP_INV, [two, na], half, [na, na]), V_WRONG);
    assert_eq!(j(OP_RREF, [row, na], unit, [one, na]), V_WRONG);
    assert_eq!(j(OP_MAT_SOLVE, [two, four], two, [uniq, na]), V_PASS);
    assert_eq!(j(OP_MAT_SOLVE, [two, four], x1, [uniq, na]), V_WRONG);
    assert_eq!(j(OP_MAT_SOLVE, [row, four], x2, [inf, nb]), V_PASS);
    assert_eq!(j(OP_MAT_SOLVE, [row, four], x2f, [inf, nb]), V_WRONG);
    assert_eq!(j(OP_MAT_SOLVE, [row, four], x2, [inf, nbf]), V_WRONG);
}

/// Past the 64-prime budget a determinant or a deficient rank is labelled residue-checked, and a refused inverse unchecked.
#[test]
fn past_the_prime_budget_a_pass_is_labelled() {
    let mut a = arena_new();
    let (big, zero, one) = (push_text(&mut a, &"7".repeat(1_300)).unwrap(), push_text(&mut a, "0").unwrap(), push_text(&mut a, "1").unwrap());
    let (m1, m2) = (push_mat(&mut a, 1, 1, &[big]), push_mat(&mut a, 2, 2, &[big; 4]));
    let j = |op, m, r, status| check_call(op, [m, NO_VALUE, NO_VALUE], r, [NO_VALUE; 4], status, &a);
    assert_eq!(j(OP_DET, m1, big, ERR_NONE), V_RESIDUE_CHECKED);
    assert_eq!(j(OP_DET, m1, one, ERR_NONE), V_WRONG);
    assert_eq!(j(OP_DET, m2, zero, ERR_NONE), V_RESIDUE_CHECKED);
    assert_eq!(j(OP_RANK, m1, one, ERR_NONE), V_PASS);
    assert_eq!(j(OP_RANK, m2, one, ERR_NONE), V_RESIDUE_CHECKED);
    assert_eq!(j(OP_INV, m2, NO_VALUE, ERR_DIV_BY_ZERO), V_ERROR_UNCHECKED);
}

/// What a trace prints is its call row, so the row must say what the call record says.
#[test]
fn a_printed_answer_is_the_checked_one() {
    for (op, f, g) in [
        (OP_POLY_ADD, "x + 1", "x"),
        (OP_POLY_GCD, "x^2 - 1", "x + 1"),
        (OP_POLY_FACTOR, "x^2 - 1", ""),
        (OP_ADD, "2", "2"),
        (OP_DIVMOD, "7", "2"),
        (OP_EVAL_EXPR, "2 + 2", ""),
        (OP_DIVMOD, "7", "0"),
    ] {
        let mut s = solve(op, f, g, &limits_for(op));
        let other = push_text(&mut s.arena, "7").unwrap();
        let ok = |t: &Trace, c: &Calls| check_trace(&s.arena, t, c);
        assert_ne!(ok(&s.trace, &s.calls), V_WRONG, "{op}");
        let change = |f: &dyn Fn(&mut Trace)| {
            let mut t = s.trace.clone();
            f(&mut t);
            ok(&t, &s.calls)
        };
        assert_eq!(change(&|t| t.outs[0][0] = other), V_WRONG, "{op}: the answer");
        assert_eq!(change(&|t| t.outs[0][1] = other), V_WRONG, "{op}: the second part");
        assert_eq!(change(&|t| t.ins[0][0] = OP_MUL as u32), V_WRONG, "{op}: the operation");
        assert_eq!(change(&|t| t.ins[0][1] = other), V_WRONG, "{op}: the first argument");
        // an answer turned into an error, or an error into another
        let first_error = |t: &mut Trace| {
            t.parent.push(0);
            t.kind.push(K_ERROR);
            t.ins.push([ERR_TOO_LARGE as u32, NO_VALUE, NO_VALUE]);
            t.outs.push([NO_VALUE; 2]);
            t.pos.push(0);
            let n = t.kind.len();
            if let Some(e) = (1..n).find(|&i| t.parent[i] == 0 && t.kind[i] == K_ERROR) {
                t.ins[e][0] = ERR_TOO_LARGE as u32;
            }
        };
        assert_eq!(change(&first_error), V_WRONG, "{op}: an error row");
        // a second call line with no record behind it
        assert_eq!(
            change(&|t| {
                t.parent.push(NO_PARENT);
                t.kind.push(K_CALL);
                t.ins.push([OP_ADD as u32, other, other]);
                t.outs.push([other, NO_VALUE]);
                t.pos.push(0);
            }),
            V_WRONG,
            "{op}: a line of its own"
        );
    }
}

/// The accepted last subset of x⁴ + 4 relabelled as dropped.
#[test]
fn a_recombination_label_cannot_be_changed() {
    let s = solve(OP_POLY_FACTOR, "x^4 + 4", "", &limits_for(OP_POLY_FACTOR));
    let rec: Vec<usize> = (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == K_RECOMBINE).collect();
    assert!(!rec.is_empty());
    for i in rec {
        for label in 0..6 {
            for keep in [true, false] {
                let mut t = s.trace.clone();
                t.ins[i][2] = label;
                if !keep {
                    t.outs[i][0] = NO_VALUE;
                }
                if t != s.trace {
                    assert_eq!(check_trace(&s.arena, &t, &s.calls), V_WRONG, "row {i}: {} as {label}", s.trace.ins[i][2]);
                }
            }
        }
    }
}

/// An argument must be a well-formed number. No answer to `005`, `1/0` or a zero stored as a digit is a pass.
#[test]
fn a_malformed_argument_is_refused() {
    let mut a = arena_new();
    let mut v = |t: &str| push_text(&mut a, t).unwrap();
    let (n0, n1, n17, n2, n7) = (v("0"), v("1"), v("17"), v("2"), v("7"));
    let (f17, padded, digit0, digit200, over0) = (v("17/3"), v("500"), v("1"), v("3"), v("1/2"));
    let digit = |a: &Arena, x: u32| a.off[x as usize] as usize;
    let at = digit(&a, padded);
    a.digits[at..at + 3].reverse(); // 005
    let at = digit(&a, digit0);
    a.digits[at] = 0;
    let at = digit(&a, digit200);
    a.digits[at] = 200;
    let den = a.den[over0 as usize];
    let at = digit(&a, den);
    a.digits[at] = 0;
    let (m0, m17) = (push_mat(&mut a, 1, 1, &[over0]), push_mat(&mut a, 1, 1, &[n17]));
    let p0 = push_poly(&mut a, 1, &[over0], &[0]);
    let na = NO_VALUE;
    for (op, x, y, r, aux) in [
        (OP_DIVMOD, n17, padded, n2, n7),
        (OP_DIVMOD, n0, digit0, n17, n0),
        (OP_RAT_REDUCE, n0, digit0, f17, na),
        (OP_RAT_ADD, over0, over0, f17, na),
        (OP_RAT_SUB, over0, over0, f17, na),
        (OP_RAT_DIV, over0, over0, f17, na),
        (OP_RAT_MUL, over0, n0, f17, na),
        (OP_MAT_ADD, m0, m0, m17, na),
        (OP_MAT_TRANSPOSE, m0, na, m0, na),
        (OP_POW, digit0, digit0, n0, na),
        (OP_POW, n2, digit200, n1, na),
        (OP_POLY_ADD, p0, p0, p0, na),
    ] {
        assert_eq!(check_call(op, [x, y, na], r, [aux, na, na, na], ERR_NONE, &a), V_WRONG, "{op}");
    }
}

/// A trace's text is not at hand, so its expression is unchecked, never passed.
#[test]
fn an_expression_in_a_trace_is_unchecked() {
    let s = solve(OP_EVAL_EXPR, "2 + 2", "", &limits_for(OP_EVAL_EXPR));
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_ERROR_UNCHECKED);
    assert_eq!(verdict(&s), V_PASS);
}

/// A nested `GCD` row is checked too.
#[test]
fn a_nested_gcd_row_is_checked() {
    let mut s = solve(OP_RAT_ADD, "1/6", "1/3", &DEFAULT_LIMITS);
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS);
    let other = push_text(&mut s.arena, "17").unwrap();
    let i = (1..s.trace.kind.len()).find(|&i| s.trace.kind[i] == K_CALL && s.trace.ins[i][0] == OP_GCD as u32).unwrap();
    for k in 0..2 {
        let mut t = s.trace.clone();
        t.outs[i][k] = other;
        assert_eq!(check_trace(&s.arena, &t, &s.calls), V_WRONG, "part {k}");
    }
}

/// The free variables are the engine's, exactly, not modulo one prime.
#[test]
fn a_null_space_names_the_engines_free_variables() {
    let mut a = arena_new();
    let p = ((1u64 << 61) - 1).to_string();
    let mut v = |t: &str| push_text(&mut a, t).unwrap();
    let (zero, one, five, lead, minus, inf) = (v("0"), v("1"), v("5"), v(&p), v(&format!("-{p}")), v(&SOLVE_INFINITE.to_string()));
    let (am, bm) = (push_mat(&mut a, 1, 2, &[lead, one]), push_mat(&mut a, 1, 1, &[five]));
    let (x, nb) = (push_mat(&mut a, 2, 1, &[zero, five]), push_mat(&mut a, 2, 1, &[one, minus]));
    let na = NO_VALUE;
    assert_eq!(check_call(OP_MAT_SOLVE, [am, bm, na], x, [inf, nb, na, na], ERR_NONE, &a), V_WRONG);
}

/// However large the numbers, the checker stops, and what it stopped at is unchecked, never proved.
#[test]
fn the_checkers_work_is_bounded() {
    let mut a = arena_new();
    let timed = |what: &str, want: u8, f: &dyn Fn() -> u8| {
        let t0 = std::time::Instant::now();
        assert_eq!(f(), want, "{what}");
        println!("{what}: {:.2} s", t0.elapsed().as_secs_f64());
        // generous: a debug build on a shared machine
        assert!(t0.elapsed().as_secs() < 120, "{what}");
    };
    let na = NO_VALUE;
    // honest: 32 x 32 fractions of 400 digits times a column of zeros (29 s before)
    let cells: Vec<u32> = (0..1024u32).map(|i| push_text(&mut a, &format!("1/{}{:04}", "7".repeat(396), 2 * i + 1)).unwrap()).collect();
    let zero = push_text(&mut a, "0").unwrap();
    let (big, zeros) = (push_mat(&mut a, 32, 32, &cells), push_mat(&mut a, 32, 1, &[zero; 32]));
    // the same matrix times itself, claimed to be itself
    let one = push_text(&mut a, "1").unwrap();
    let ones = push_mat(&mut a, 32, 1, &[one; 32]);
    // a claimed zero determinant of a 300 x 300 identity
    let id: Vec<u32> = (0..90_000).map(|i| if i % 301 == 0 { one } else { zero }).collect();
    let id = push_mat(&mut a, 300, 300, &id);
    // one long fraction
    let long = push_text(&mut a, &format!("{}/{}", "7".repeat(400_000), "3".repeat(399_999))).unwrap();
    let c = |op, x, y, r| check_call(op, [x, y, na], r, [na; 4], ERR_NONE, &a);
    timed("zeros", V_PASS, &|| c(OP_MAT_MUL, big, zeros, zeros));
    timed("fractions", V_ERROR_UNCHECKED, &|| c(OP_MAT_MUL, big, ones, ones));
    timed("determinant", V_WRONG, &|| c(OP_DET, id, na, zero));
    timed("a long fraction", V_ERROR_UNCHECKED, &|| c(OP_RAT_ADD, long, long, long));
    let mut t = trace_new();
    let mut k = calls_new();
    t.parent.push(NO_PARENT);
    t.kind.push(K_CALL);
    t.ins.push([OP_DET as u32, id, na]);
    t.outs.push([zero, na]);
    t.pos.push(0);
    k.opcode.push(OP_DET);
    k.args.push([id, na, na]);
    k.result.push(zero);
    k.aux.push([na; 4]);
    k.status.push(ERR_NONE);
    k.first_step.push(0);
    k.step_count.push(1);
    timed("determinant trace", V_WRONG, &|| check_trace(&a, &t, &k));
}

#[test]
#[ignore]
fn time_the_checker() {
    let time = |name: &str, all: Vec<Solved>| {
        let rows: usize = all.iter().map(|s| s.trace.kind.len()).sum();
        let mut best = f64::MAX;
        let mut tally = [0usize; 7];
        for _ in 0..3 {
            let t0 = std::time::Instant::now();
            tally = [0; 7];
            for s in &all {
                tally[check_trace(&s.arena, &s.trace, &s.calls).max(verdict(s)) as usize] += 1;
            }
            best = best.min(t0.elapsed().as_secs_f64() * 1e3);
        }
        println!("{name}: {} traces, {rows} rows, {best:.0} ms, verdicts {tally:?}", all.len());
    };
    let p = generate(1, 10_000, SPLIT_ALL);
    time("integers and fractions", (0..10_000).map(|i| solve(p.family[i], &p.a_text[i], &p.b_text[i], &limits_for(p.family[i]))).collect());
    let p = generate_expr(1, 500, SPLIT_ALL);
    time("expressions", (0..500).map(|i| solve(OP_EVAL_EXPR, &p.a_text[i], "", &limits_for(OP_EVAL_EXPR))).collect());
    let p = generate_matrix(1, 2_000);
    time("matrices up to 6 x 6", (0..2_000).map(|i| solve_matrix_problem(&p, i, &DEFAULT_LIMITS)).collect());
    for n in [6u32, 9] {
        let mut s = Solved { arena: arena_new(), trace: trace_new(), calls: calls_new(), args: [NO_VALUE; 3], expr: String::new() };
        let mut x = 7u64;
        let ids: Vec<u32> = (0..n * n)
            .map(|_| {
                x = x * 6_364_136_223 % 1_000_003;
                push_i128(&mut s.arena, x as i128 % 199 - 99)
            })
            .collect();
        s.args[0] = push_mat(&mut s.arena, n, n, &ids);
        call(OP_INV, s.args, &mut s.arena, &mut s.trace, &mut s.calls, &DEFAULT_LIMITS);
        time(&format!("the inverse of a {n} x {n}"), vec![s]);
    }
    time("2^3000 and 3^1000", vec![solve(OP_POW, "2", "3000", &DEFAULT_LIMITS), solve(OP_POW, "3", "1000", &DEFAULT_LIMITS)]);
    let f = "-5186037988937938521x^4 - 36832296224086726001x^3 - 81660904423103591240x^2 - 42370001970567036266x + 31569918820077921850";
    time("real roots, 20 digits", vec![solve(OP_POLY_REALROOTS, f, "", &DEFAULT_LIMITS)]);
    let f = "-(21293/34356)x^4 + (20797/65897)x^3 + (40239/66403)x^2 + (11844/67453)x - 41052/85543";
    time("real roots, fractions", vec![solve(OP_POLY_REALROOTS, f, "", &DEFAULT_LIMITS)]);
    time("factors", vec![solve(OP_POLY_FACTOR, "x^6 - 1", "", &DEFAULT_LIMITS)]);
}
