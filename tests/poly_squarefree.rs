//! `KIND_LIST` and `POLY_SQFREE`. Hand-worked cases, the degenerate table,
//! Yun's trace, refusals, replay, the cap boundary, and the checker on hand-corrupted answers.

use riftmaths::check::{check_call, check_trace, nested_verdicts, V_DIVISOR_CHECKED, V_ERROR_CONFIRMED, V_ERROR_UNCHECKED, V_PASS, V_WRONG};
use riftmaths::engine::Limits;
use riftmaths::poly::parse_poly;
use riftmaths::run::{answer_text, limits_for, solve, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::{serialise, trace_id, K_CALL, K_YUN_STEP, NO_VALUE};
use riftmaths::value::*;

fn run(f: &str) -> Solved {
    solve(OP_POLY_SQFREE, f, "", &limits_for(OP_POLY_SQFREE))
}

/// (the list, the content) as text, after asserting the call and the whole trace pass the checker.
fn sq(f: &str) -> (String, String) {
    let s = run(f);
    assert_eq!(s.calls.status[0], ERR_NONE, "{f}: {}", answer_text(&s));
    assert_eq!(verdict(&s), V_PASS, "{f}: {}", answer_text(&s));
    // the outer certificate is a proof; a trace with nested GCDs is at best divisor-checked
    let nested_gcd = (0..s.trace.kind.len())
        .any(|i| s.trace.kind[i] == K_CALL && s.trace.ins[i][0] == OP_POLY_GCD as u32 && s.trace.parent[i] != riftmaths::trace::NO_PARENT);
    let want = if nested_gcd { V_DIVISOR_CHECKED } else { V_PASS };
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), want, "{f}");
    (value_text(&s.arena, s.calls.result[0]), value_text(&s.arena, s.calls.aux[0][0]))
}

/// The checker's verdict on a hand-written answer (a list of polynomial texts and a content) for the real f.
fn judge(f: &str, items: &[&str], c: &str) -> u8 {
    let mut a = arena_new();
    let fx = parse_poly(&mut a, f).unwrap();
    let ids: Vec<u32> = items.iter().map(|t| parse_poly(&mut a, t).unwrap()).collect();
    let l = push_list(&mut a, &ids);
    let cx = push_text(&mut a, c).unwrap();
    check_call(OP_POLY_SQFREE, [fx, NO_VALUE, NO_VALUE], l, [cx, NO_VALUE, NO_VALUE, NO_VALUE], ERR_NONE, &a)
}

fn pair(l: &str, c: &str) -> (String, String) {
    (l.to_string(), c.to_string())
}

#[test]
fn a_list_is_refused_in_every_argument_slot_of_every_opcode() {
    // A list is never an argument
    for op in 1..TOOLS.len() as u16 {
        let tool = &TOOLS[op as usize];
        if tool.arg_kinds.contains(&ARG_EXPR) {
            continue;
        }
        for slot in 0..tool.arity as usize {
            let mut a = arena_new();
            let one = push_text(&mut a, "1").unwrap();
            let l = push_list(&mut a, &[one]);
            let mut args = [NO_VALUE; 3];
            for (i, arg) in args.iter_mut().enumerate().take(tool.arity as usize) {
                *arg = if i == slot {
                    l
                } else {
                    match tool.arg_kinds[i] {
                        KIND_RAT => push_text(&mut a, "1/2").unwrap(),
                        KIND_MAT => {
                            let c = push_text(&mut a, "2").unwrap();
                            push_mat(&mut a, 1, 1, &[c])
                        }
                        KIND_POLY => parse_poly(&mut a, "x + 1").unwrap(),
                        _ => push_text(&mut a, "3").unwrap(),
                    }
                };
            }
            let (mut t, mut calls) = (riftmaths::trace::trace_new(), riftmaths::trace::calls_new());
            riftmaths::engine::call(op, args, &mut a, &mut t, &mut calls, &riftmaths::engine::DEFAULT_LIMITS);
            assert_eq!(calls.status[0], ERR_BAD_ARG, "{} slot {slot}", tool.name);
        }
    }
}

#[test]
fn a_list_is_written_and_serialised() {
    let mut a = arena_new();
    let e = push_list(&mut a, &[]);
    let p = parse_poly(&mut a, "x + 1").unwrap();
    let one = parse_poly(&mut a, "1").unwrap();
    let x = parse_poly(&mut a, "x").unwrap();
    let q = parse_poly(&mut a, "x^2 + 1").unwrap();
    let l1 = push_list(&mut a, &[p]);
    let l3 = push_list(&mut a, &[one, x, q]);
    assert_eq!(value_text(&a, e), "[]");
    assert_eq!(value_text(&a, l1), "[x + 1]");
    assert_eq!(value_text(&a, l3), "[1, x, x^2 + 1]");
    let text = String::from_utf8(serialise(&a, &riftmaths::trace::trace_new(), &riftmaths::trace::calls_new())).unwrap();
    assert!(text.contains(&format!("v {e} list 0\n")), "{text}");
    assert!(text.contains(&format!("v {l3} list 3 {one} {x} {q}\n")), "{text}");
}

#[test]
fn the_degenerate_table() {
    let s = run("0");
    assert_eq!(s.calls.status[0], ERR_BAD_ARG);
    assert_eq!(verdict(&s), V_ERROR_CONFIRMED);
    assert_eq!(sq("5"), pair("[]", "5"));
    assert_eq!(sq("-3/4"), pair("[]", "-3/4"));
    assert_eq!(sq("x^2 - 2"), pair("[x^2 - 2]", "1"));
    assert_eq!(sq("5x^3"), pair("[1, 1, x]", "5"));
    assert_eq!(sq("3x + 6"), pair("[x + 2]", "3"));
}

#[test]
fn hand_worked_cases() {
    assert_eq!(sq("x^5 + x^4 - 5x^3 - x^2 + 8x - 4"), pair("[1, x + 2, x - 1]", "1")); // (x − 1)³(x + 2)²
    assert_eq!(sq("2x^3 - 2x^2 - 2x + 2"), pair("[x + 1, x - 1]", "2")); // 2(x − 1)²(x + 1)
    assert_eq!(sq("-x^2 + 2x - 1"), pair("[1, x - 1]", "-1")); // the sign in c
    assert_eq!(sq("(1/2)x^2 - x + 1/2"), pair("[1, x - 1]", "1/2")); // rational
    assert_eq!(sq("x^6 + 3x^4 + 3x^2 + 1"), pair("[1, 1, x^2 + 1]", "1")); // (x² + 1)³: middle factors 1
    assert_eq!(answer_text(&run("x^5 + x^4 - 5x^3 - x^2 + 8x - 4")), "squarefree 1 · (x + 2)^2 · (x - 1)^3");
    assert_eq!(answer_text(&run("5")), "squarefree 5");
    // a one-term factor is not parenthesised
    assert_eq!(answer_text(&run("5x^3")), "squarefree 5 · x^3");
}

#[test]
fn yuns_rows_on_a_degree_six_product() {
    // (x − 1)(x − 2)²(x − 3)³; rows (i, deg c, deg d, a_i): (1, 3, 2, x − 1), (2, 2, 1, x − 2), (3, 1, zero, x − 3)
    let f = "x^6 - 14x^5 + 80x^4 - 238x^3 + 387x^2 - 324x + 108";
    assert_eq!(sq(f), pair("[x - 1, x - 2, x - 3]", "1"));
    let s = run(f);
    let rows: Vec<usize> = (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == K_YUN_STEP).collect();
    let got: Vec<(u32, u32, u32, String)> =
        rows.iter().map(|&i| (s.trace.ins[i][0], s.trace.ins[i][1], s.trace.ins[i][2], value_text(&s.arena, s.trace.outs[i][0]))).collect();
    assert_eq!(
        got,
        vec![(1, 3, 2, "x - 1".into()), (2, 2, 1, "x - 2".into()), (3, 1, NO_VALUE, "x - 3".into())]
    );
    assert_eq!(rows.iter().map(|&i| s.trace.pos[i]).collect::<Vec<_>>(), vec![1, 2, 3]);
}

#[test]
fn yuns_common_scalar() {
    // on: the gcd's primitive part differs from the monic gcd by a scalar, and d₁ has a non-unit content
    assert_eq!(sq("6x^3 - 6x^2 - 6x + 6"), pair("[x + 1, x - 1]", "6")); // 6(x − 1)²(x + 1)
    let f = "108x^3 - 18x^2 - 24x + 6"; // 6(3x − 1)²(2x + 1)
    assert_eq!(sq(f), pair("[2x + 1, 3x - 1]", "6"));
    // the nested monic gcd(p, p′) is x − 1/3, and its primitive part 3x − 1
    let s = run(f);
    let gcds: Vec<String> = (0..s.trace.kind.len())
        .filter(|&i| s.trace.kind[i] == K_CALL && s.trace.ins[i][0] == OP_POLY_GCD as u32)
        .map(|i| value_text(&s.arena, s.trace.outs[i][0]))
        .collect();
    assert_eq!(gcds.first().map(String::as_str), Some("x - 1/3"));
}

#[test]
fn replay_is_identical() {
    for f in ["x^5 + x^4 - 5x^3 - x^2 + 8x - 4", "(1/2)x^2 - x + 1/2", "5x^3"] {
        let (s1, s2) = (run(f), run(f));
        assert_eq!(trace_id(&s1.arena, &s1.trace, &s1.calls), trace_id(&s2.arena, &s2.trace, &s2.calls), "{f}");
    }
}

#[test]
fn refusals() {
    // a step stop is unchecked
    let s = solve(OP_POLY_SQFREE, "x^5 + x^4 - 5x^3 - x^2 + 8x - 4", "", &Limits { max_steps: 40, ..limits_for(OP_POLY_SQFREE) });
    assert_eq!(s.calls.status[0], ERR_STEP_CAP);
    assert_eq!(verdict(&s), V_ERROR_UNCHECKED);
    // on: inside Yun a nested EXQUO refusal is an engine fault, so an outer BadArg on a nonzero, well-formed f
    // is wrong; on f = 0 it is confirmed
    let mut a = arena_new();
    let f = parse_poly(&mut a, "x^2 - 1").unwrap();
    let z = parse_poly(&mut a, "0").unwrap();
    assert_eq!(check_call(OP_POLY_SQFREE, [f, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &a), V_WRONG);
    assert_eq!(check_call(OP_POLY_SQFREE, [z, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_BAD_ARG, &a), V_ERROR_CONFIRMED);
}

#[test]
fn the_checker_against_hand_corrupted_answers() {
    let f = "x^3 - x^2 - x + 1"; // (x − 1)²(x + 1)
    assert_eq!(judge(f, &["x + 1", "x - 1"], "1"), V_PASS);
    // a non-square-free a₁ (the identity holds)
    assert_eq!(judge(f, &["x^3 - x^2 - x + 1"], "1"), V_WRONG);
    // a₁ and a₂ sharing a factor: (x − 1)·(x − 1)² = (x − 1)³
    assert_eq!(judge("x^3 - 3x^2 + 3x - 1", &["x - 1", "x - 1"], "1"), V_WRONG);
    assert_eq!(judge("x^3 - 3x^2 + 3x - 1", &["1", "1", "x - 1"], "1"), V_PASS);
    // a non-primitive a_i, and an a_i with lc < 0
    assert_eq!(judge("2x^3 - 2x^2 - 2x + 2", &["2x + 2", "x - 1"], "1"), V_WRONG);
    assert_eq!(judge(f, &["-x - 1", "x - 1"], "-1"), V_WRONG);
    // a trailing 1
    assert_eq!(judge(f, &["x + 1", "x - 1", "1"], "1"), V_WRONG);
    // a factor at the wrong multiplicity (the degrees add up, the identity fails)
    assert_eq!(judge(f, &["x - 1", "x + 1"], "1"), V_WRONG);
    // c with the wrong sign
    assert_eq!(judge(f, &["x + 1", "x - 1"], "-1"), V_WRONG);
    // an empty list for a nonconstant f, and a nonempty one for a constant
    assert_eq!(judge(f, &[], "1"), V_WRONG);
    assert_eq!(judge("5", &["x"], "5"), V_WRONG);
    // on: a forged length (multiplicity 1001) fails the degree sum before any residue is formed
    let mut long: Vec<&str> = vec!["1"; 1000];
    long.push("x");
    assert_eq!(judge("x^2 - 1", &long, "1"), V_WRONG);
    // the result is not a list
    let mut a = arena_new();
    let fx = parse_poly(&mut a, f).unwrap();
    let c = push_text(&mut a, "1").unwrap();
    assert_eq!(check_call(OP_POLY_SQFREE, [fx, NO_VALUE, NO_VALUE], fx, [c, NO_VALUE, NO_VALUE, NO_VALUE], ERR_NONE, &a), V_WRONG);
}

#[test]
fn the_engine_and_the_checker_agree_at_the_sqfree_cap_boundary() {
    // At the cap the engine computes and the checker calls a TooLarge wrong; one degree over,
    // the engine refuses and the checker does not call it wrong. Sparse arguments keep the calls cheap.
    use riftmaths::engine::DEFAULT_LIMITS;
    use riftmaths::poly::sqfree_cap;
    use riftmaths::trace::{calls_new, trace_new};
    for d in [5u32, 10, 20] {
        let c = format!("1{}", "0".repeat(d as usize - 1));
        for rat in [false, true] {
            let cap = sqfree_cap(d, rat);
            for n in [cap, cap + 1] {
                let f_text = if rat { format!("x^{n} + {c}/7") } else { format!("x^{n} + {c}") };
                let f_text = if n == 1 { f_text.replace("x^1 ", "x ") } else { f_text };
                let mut a = arena_new();
                let f = parse_poly(&mut a, &f_text).unwrap_or_else(|e| panic!("{f_text}: {e}"));
                let fabricated = check_call(OP_POLY_SQFREE, [f, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a);
                let (mut t, mut calls) = (trace_new(), calls_new());
                riftmaths::engine::call(OP_POLY_SQFREE, [f, NO_VALUE, NO_VALUE], &mut a, &mut t, &mut calls, &DEFAULT_LIMITS);
                let status = *calls.status.last().unwrap();
                let at = format!("{d} digits, rational {rat}, degree {n}: {f_text}");
                if n > cap {
                    assert_eq!(status, ERR_TOO_LARGE, "the engine should refuse: {at}");
                    assert_ne!(fabricated, V_WRONG, "the checker should accept the refusal: {at}");
                } else {
                    assert_ne!(status, ERR_TOO_LARGE, "the engine should compute: {at}");
                    assert_eq!(fabricated, V_WRONG, "the checker should reject the refusal: {at}");
                }
            }
        }
    }
}

#[test]
fn a_nested_gcd_past_its_cap_does_not_open_a_top_level_one() {
    // SQFREE's nested GCDs run past GCD's cap through `exec_nested`; a top-level GCD above its cap is still
    // refused, before and after
    use riftmaths::poly::gcd_cap;
    let n = gcd_cap(5, false) + 1;
    let f = format!("x^{n} + 10000");
    let g = format!("x^{} + 3", n - 1);
    let s = solve(OP_POLY_GCD, &f, &g, &limits_for(OP_POLY_GCD));
    assert_eq!(s.calls.status[0], ERR_TOO_LARGE, "before");
    assert_eq!(sq("x^5 + x^4 - 5x^3 - x^2 + 8x - 4").0, "[1, x + 2, x - 1]");
    let s = solve(OP_POLY_GCD, &f, &g, &limits_for(OP_POLY_GCD));
    assert_eq!(s.calls.status[0], ERR_TOO_LARGE, "after");
}

#[test]
fn a_nested_gcd_is_divisor_checked_never_proved() {
    // A nested POLY_GCD row shows only a monic divisor of f, so it is reported as
    // divisor-checked, not as a pass, even when its h is wrong
    let s = run("108x^3 - 18x^2 - 24x + 6"); // 6(3x − 1)²(2x + 1)
    assert_eq!(verdict(&s), V_PASS);
    let gcds: Vec<u8> = nested_verdicts(&s.arena, &s.trace).into_iter().filter(|&(op, _)| op == OP_POLY_GCD).map(|(_, v)| v).collect();
    assert!(!gcds.is_empty());
    assert!(gcds.iter().all(|&v| v == V_DIVISOR_CHECKED), "{gcds:?}");
    // a hand-made trace: the first nested GCD returns the monic proper divisor 1 with u = f (a gcd missing its factor x − 1/3)
    let mut s2 = run("108x^3 - 18x^2 - 24x + 6");
    let i = (0..s2.trace.kind.len())
        .find(|&i| s2.trace.kind[i] == K_CALL && s2.trace.ins[i][0] == OP_POLY_GCD as u32 && s2.trace.parent[i] != riftmaths::trace::NO_PARENT)
        .unwrap();
    let one = parse_poly(&mut s2.arena, "1").unwrap();
    let f = s2.trace.ins[i][1];
    s2.trace.outs[i] = [one, f];
    let v = nested_verdicts(&s2.arena, &s2.trace);
    assert!(v.iter().filter(|&&(op, _)| op == OP_POLY_GCD).all(|&(_, x)| x != V_PASS), "{v:?}");
    assert_ne!(check_trace(&s2.arena, &s2.trace, &s2.calls), V_PASS);
    // the outer answer is still judged by its own certificate
    assert_eq!(verdict(&s2), V_PASS);
}
