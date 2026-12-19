//! `POLY_REALROOTS`, every distinct real root in its own open rational interval. The corrupted traces and answers are judged by the checker, which uses no Sturm sequence for
//! the answer. Inputs past the caps run in `poly::realroots`' own tests.

use riftmaths::check::{check_call, check_trace, V_ERROR_CONFIRMED, V_PASS, V_WRONG};
use riftmaths::engine::{Limits, DEFAULT_LIMITS};
use riftmaths::poly::{parse_poly, realroots_cap};
use riftmaths::run::{answer_text, limits_for, solve, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

fn run(f: &str) -> Solved {
    solve(OP_POLY_REALROOTS, f, "", &limits_for(OP_POLY_REALROOTS))
}

/// A rational as (numerator, positive denominator).
fn rat(a: &Arena, v: u32) -> (i128, i128) {
    if a.kind[v as usize] == KIND_RAT {
        (to_i128(a, a.num[v as usize]).unwrap(), to_i128(a, a.den[v as usize]).unwrap())
    } else {
        (to_i128(a, v).unwrap(), 1)
    }
}

/// The number of intervals and p, after the call and the whole trace pass.
fn rr(f: &str) -> (usize, String) {
    let s = run(f);
    assert_eq!(s.calls.status[0], ERR_NONE, "{f}: {}", answer_text(&s));
    assert_eq!(verdict(&s), V_PASS, "{f}: {}", answer_text(&s));
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS, "{f}");
    assert!(!s.trace.kind.contains(&K_ERROR), "{f}: an error row");
    (list_items(&s.arena, s.calls.result[0]).len(), value_text(&s.arena, s.calls.aux[0][1]))
}

/// Expanded text of integer coefficients, constant term first.
fn ptext(c: &[i128]) -> String {
    let mut s = String::new();
    for (e, &x) in c.iter().enumerate().rev() {
        if x == 0 {
            continue;
        }
        let sign = if x < 0 { "-" } else { "+" };
        s.push_str(&if s.is_empty() { if x < 0 { "-".into() } else { String::new() } } else { format!(" {sign} ") });
        let m = x.unsigned_abs();
        let coef = if m == 1 && e > 0 { String::new() } else { m.to_string() };
        s.push_str(&match e {
            0 => coef,
            1 => format!("{coef}x"),
            _ => format!("{coef}x^{e}"),
        });
    }
    s
}

fn mul(x: &[i128], y: &[i128]) -> Vec<i128> {
    let mut o = vec![0i128; x.len() + y.len() - 1];
    for (i, a) in x.iter().enumerate() {
        for (j, b) in y.iter().enumerate() {
            o[i + j] += a * b;
        }
    }
    o
}

#[test]
fn the_degenerate_table() {
    let s = run("0");
    assert_eq!(s.calls.status[0], ERR_BAD_ARG);
    assert_eq!(verdict(&s), V_ERROR_CONFIRMED);
    assert_eq!(rr("5"), (0, "1".into()));
    assert_eq!(rr("-3/4"), (0, "1".into()));
    assert_eq!(rr("x"), (1, "x".into()));
    assert_eq!(rr("-5x^3"), (1, "x".into()));
    assert_eq!(rr("6x + 4"), (1, "3x + 2".into()));
}

#[test]
fn hand_worked_cases() {
    assert_eq!(rr("x^2 - 2").0, 2);
    assert_eq!(rr("x^2 + 1").0, 0);
    assert_eq!(rr("x^4 + x^2 + 1").0, 0);
    assert_eq!(rr("x^3 - x"), (3, "x^3 - x".into()));
    assert_eq!(rr("-2x^2 + 4").0, 2);
    assert_eq!(rr("(1/2)x^2 - 1/3").0, 2);
    // a repeated root is one interval: (x − 1)²(x + 2)³ has p = x² + x − 2
    let f = [-1, 1].iter().copied().collect::<Vec<i128>>();
    let g = vec![2i128, 1];
    let h = mul(&mul(&f, &f), &mul(&g, &mul(&g, &g)));
    assert_eq!(rr(&ptext(&h)), (2, "x^2 + x - 2".into()));
    // the signed sequence: without its sign rule these count 0 (true 2) and 3 (true 1)
    assert_eq!(rr("x^4 + x - 1").0, 2);
    assert_eq!(rr("-x^5 + x^4 - 1").0, 1);
    assert_eq!(rr("-x^4 + x - 1").0, 0);
    assert_eq!(answer_text(&run("x^2 + 1")), "no real root");
}

#[test]
fn known_roots_are_each_in_exactly_one_interval() {
    // (q, p) of each root p/q with multiplicity 1 or 2, and quadratics with no real root
    let cases: [&[(i128, i128)]; 10] = [
        &[(1, 1), (1, 2), (1, 3), (1, 4), (1, 5)],
        &[(1, 1), (1, 10), (1, 100), (1, 1000)],
        &[(1, 0), (1, 1), (1, -1), (1, 10), (1, -10)],
        &[(2, 1), (2, 3), (3, 1), (5, -7)],
        &[(1, 3), (1, 3), (1, -4)],
        &[(10, 1), (10, 11), (1, 1)],
        &[(4, 1), (4, 3), (2, 1)],
        &[(1, 100), (1, 101)],
        &[(7, 22), (113, 355)],
        &[(1, -1), (1, -10), (1, -11), (2, -1)],
    ];
    for roots in cases {
        for extra in [vec![1i128], vec![2, 1, 1]] {
            let mut f = extra;
            for &(q, p) in roots {
                f = mul(&f, &[-p, q]);
            }
            let text = ptext(&f);
            if f.len() as u32 - 1 > realroots_cap(f.iter().map(|x| x.unsigned_abs().to_string().len()).max().unwrap() as u32, false) {
                continue;
            }
            let s = run(&text);
            assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS, "{text}");
            let lo: Vec<_> = list_items(&s.arena, s.calls.result[0]).iter().map(|&v| rat(&s.arena, v)).collect();
            let hi: Vec<_> = list_items(&s.arena, s.calls.aux[0][0]).iter().map(|&v| rat(&s.arena, v)).collect();
            let mut distinct: Vec<(i128, i128)> = roots.to_vec();
            distinct.sort();
            distinct.dedup();
            assert_eq!(lo.len(), distinct.len(), "{text}");
            for (q, p) in distinct {
                let n = lo.iter().zip(&hi).filter(|(l, h)| l.0 * q < p * l.1 && p * h.1 < h.0 * q).count();
                assert_eq!(n, 1, "{text}: root {p}/{q}");
            }
        }
    }
}

/// The checker's verdict on a hand-written answer.
fn judge(f: &str, lo: &[&str], hi: &[&str], p: &str) -> u8 {
    let mut a = arena_new();
    let fx = parse_poly(&mut a, f).unwrap();
    let l: Vec<u32> = lo.iter().map(|t| push_text(&mut a, t).unwrap()).collect();
    let h: Vec<u32> = hi.iter().map(|t| push_text(&mut a, t).unwrap()).collect();
    let (l, h) = (push_list(&mut a, &l), push_list(&mut a, &h));
    let p = parse_poly(&mut a, p).unwrap();
    check_call(OP_POLY_REALROOTS, [fx, NO_VALUE, NO_VALUE], l, [h, p, NO_VALUE, NO_VALUE], ERR_NONE, &a)
}

#[test]
fn wrong_answers_are_wrong() {
    let f = "x^3 - 5x^2 + 6x";
    let j = |lo: &[&str], hi: &[&str]| judge(f, lo, hi, f);
    assert_eq!(j(&["-1", "1", "5/2"], &["1", "5/2", "4"]), V_PASS);
    // the check's attack on: ends out of order (a_i < b_i is required)
    assert_eq!(j(&["1", "1/2", "-3/2"], &["-3", "-2", "1/2"]), V_WRONG);
    assert_eq!(j(&["1", "1", "5/2"], &["-1", "5/2", "4"]), V_WRONG, "one interval's ends swapped");
    assert_eq!(j(&["-1", "1", "5/2"], &["1", "5/2"]), V_WRONG, "lists of different lengths");
    assert_eq!(j(&["-1", "1"], &["1", "5/2"]), V_WRONG, "an interval dropped");
    assert_eq!(j(&["-1", "1", "5/2", "5"], &["1", "5/2", "4", "6"]), V_WRONG, "an interval added");
    assert_eq!(j(&["-1"], &["4"]), V_WRONG, "one interval over three roots");
    assert_eq!(j(&["-1", "1", "2"], &["1", "5/2", "4"]), V_WRONG, "overlapping, an end at a root");
    assert_eq!(j(&["0", "1", "5/2"], &["1", "5/2", "4"]), V_WRONG, "an end at a root");
    assert_eq!(j(&["-1", "1", "9/4"], &["1", "5/2", "4"]), V_WRONG, "overlapping");
    assert_eq!(judge(f, &["-1", "1", "5/2"], &["1", "5/2", "4"], "x^2 - 5x + 6"), V_WRONG, "p a proper factor");
    assert_eq!(judge(f, &["1", "5/2"], &["5/2", "4"], "x^2 - 5x + 6"), V_WRONG, "p a proper factor, with its own roots");
    // p replaced by f: the count would never end on a repeated root, so the identity is tested first
    assert_eq!(judge("9x^2 - 6x + 1", &["0"], &["1"], "9x^2 - 6x + 1"), V_WRONG);
    assert_eq!(judge("9x^2 - 6x + 1", &["0"], &["1"], "3x - 1"), V_PASS);
    assert_eq!(judge("x^2 + 1", &[], &[], "x^2 + 1"), V_PASS);
    assert_eq!(judge("x^2 - 2", &[], &[], "x^2 - 2"), V_WRONG);
}

#[test]
fn refusals_are_restated_by_the_checker() {
    for (digits, coef) in [(5u32, "99991"), (10, "9999999967"), (20, "99999999999999999989")] {
        for rational in [false, true] {
            let cap = realroots_cap(digits, rational);
            for n in [cap, cap + 1] {
                let f = if rational { format!("x^{n} - 1/{coef}") } else { format!("x^{n} - {coef}") };
                let mut a = arena_new();
                let fx = parse_poly(&mut a, &f).unwrap();
                let fake = check_call(OP_POLY_REALROOTS, [fx, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a);
                let s = run(&f);
                assert_eq!(s.calls.status[0], if n > cap { ERR_TOO_LARGE } else { ERR_NONE }, "{f}");
                assert_eq!(fake == V_WRONG, n <= cap, "{f}: a fabricated refusal");
            }
        }
    }
}

#[test]
fn corrupted_traces_are_wrong() {
    // x³ − x: a zero root, both signs, and splits. x⁴ − 10x² + 1: four roots, two a side
    for f in ["x^4 - 10x^2 + 1", "x^3 - x", "x^4 - 5x^3 + 5x^2 + 5x - 6"] {
        let s = run(f);
        assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS, "{f}");
        let rows = |k: u16| -> Vec<usize> { (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == k).collect() };
        let wrong = |what: &str, edit: &dyn Fn(&mut Solved)| {
            let mut b = s.clone();
            edit(&mut b);
            assert_eq!(check_trace(&b.arena, &b.trace, &b.calls), V_WRONG, "{f}: {what}");
        };
        for &i in &rows(K_STURM_SEQ) {
            wrong("a term replaced", &|b| b.trace.outs[i][0] = b.trace.ins[0][1]);
            if s.trace.pos[i] > 0 {
                wrong("sigma", &|b| b.trace.ins[i][1] = 3 - b.trace.ins[i][1]);
                wrong("beta", &|b| b.trace.outs[i][1] = push_text(&mut b.arena, "977").unwrap());
                // a term scaled by −1
                if s.trace.outs[i][0] != NO_VALUE {
                    wrong("a term's sign", &|b| {
                        let v = b.trace.outs[i][0];
                        let (cs, es) = (poly_coefs(&b.arena, v).to_vec(), poly_exps(&b.arena, v).to_vec());
                        let neg: Vec<u32> = cs
                            .iter()
                            .map(|&c| {
                                let (sg, m) = (sign_of(&b.arena, c), digits_of(&b.arena, c).to_vec());
                                push_int(&mut b.arena, -sg, &m)
                            })
                            .collect();
                        b.trace.outs[i][0] = push_poly(&mut b.arena, 1, &neg, &es);
                    });
                }
            }
        }
        for &i in &rows(K_STURM_SIGN) {
            wrong("a sign", &|b| b.trace.outs[i][0] = (b.trace.outs[i][0] + 1) % 3);
        }
        for &i in &rows(K_STURM_VAR) {
            wrong("a V", &|b| b.trace.outs[i][0] = b.trace.outs[i][0].wrapping_add(1));
        }
        for &i in &rows(K_ROOT_BOUND) {
            wrong("a bound", &|b| b.trace.outs[i][1] += 1);
            wrong("another p", &|b| b.trace.ins[i][0] = b.trace.outs[rows(K_STURM_SEQ)[0]][1]);
        }
        for &i in &rows(K_ROOT_INTERVAL) {
            wrong("a count", &|b| b.trace.ins[i][2] += 1);
            wrong("an interval unfinished in a finished call", &|b| b.trace.pos[i] = 0);
            wrong("an interval missing", &|b| b.trace.kind[i] = K_CONST);
        }
        for &i in &rows(K_SPLIT_POINT) {
            wrong("a split point not the interval's", &|b| b.trace.ins[i][0] = push_text(&mut b.arena, "1234567").unwrap());
            wrong("a split's outcome", &|b| b.trace.outs[i][0] = 3 - b.trace.outs[i][0]);
        }
        // a valid but different answer: the first interval's left end moved a little outwards or inwards
        wrong("a different valid answer", &|b| {
            let items = list_items(&b.arena, b.calls.result[0]).to_vec();
            let (n, d) = rat(&b.arena, items[0]);
            let t = push_text(&mut b.arena, &format!("{}/{}", n * 1_000_003 - d, d * 1_000_003)).unwrap();
            let mut it = items.clone();
            it[0] = t;
            let l = push_list(&mut b.arena, &it);
            assert_eq!(
                check_call(OP_POLY_REALROOTS, b.args, l, b.calls.aux[0], ERR_NONE, &b.arena),
                V_PASS,
                "the different answer is itself right"
            );
            b.calls.result[0] = l;
            b.trace.outs[0][0] = l;
        });
    }
}

#[test]
fn a_step_capped_run_is_never_wrong() {
    // x^3 − x: a root at a power of ten, so a rejected split point; a repeated root; a run of Newton steps
    for f in ["x^3 - x", "x^3 - 3x + 2", "x^3 - 111x^2 + 1110x - 1000", "10000x^2 - 14142x + 5000"] {
        let full = run(f);
        assert_eq!(full.calls.status[0], ERR_NONE, "{f}");
        let n = full.trace.kind.len();
        let mut wrong = Vec::new();
        for cap in 1..n {
            let lim = Limits { max_steps: cap as u32, ..DEFAULT_LIMITS };
            let s = solve(OP_POLY_REALROOTS, f, "", &lim);
            if s.calls.status[0] == ERR_NONE || check_trace(&s.arena, &s.trace, &s.calls) == V_WRONG {
                wrong.push(cap);
            }
        }
        assert!(wrong.is_empty(), "{f}: {} of {n} cuts: {:?}", wrong.len(), &wrong[..wrong.len().min(20)]);
    }
}

#[test]
fn replay_is_identical() {
    for f in ["x^4 - 10x^2 + 1", "x^3 - 3x + 2"] {
        let (x, y) = (run(f), run(f));
        assert_eq!(trace_id(&x.arena, &x.trace, &x.calls), trace_id(&y.arena, &y.trace, &y.calls));
    }
}
