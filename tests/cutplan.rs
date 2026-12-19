//! The exact cut plan.
//! `cut_plan` runs through the traced engine, `check_plan_status` recomputes it in q128, and `plan_q` is the
//! q128-only reference. The 10,000-case sweep compares all of them with a brute-force loop over q.
//! Every constant was worked by hand; the comment beside it is that arithmetic.
//!
//! Lengths are arena indices of exact mm (typed literals pushed with `push_text`). `count` is a plain
//! integer. Result types of cut_plan are matched, never unwrapped, so PlanError needs no Debug.

use std::cmp::Ordering;

use riftmaths::cutplan::{check_plan, check_plan_status, cut_plan, plan_q, Check, CutInput, CutPlan, PlanError};
use riftmaths::engine::{Limits, DEFAULT_LIMITS};
use riftmaths::q128::{self, Q};
use riftmaths::tools::ToolError;
use riftmaths::trace::{calls_new, trace_id_hex, trace_new, Calls, Trace, K_CUT_PLAN};
use riftmaths::units::to_q;
use riftmaths::value::{arena_new, push_text, Arena};

// ------------------------------------------------------------------ helpers

/// A finished run: the tables, the input over them, and the plan.
struct Run {
    a: Arena,
    t: Trace,
    c: Calls,
    input: CutInput,
    plan: CutPlan,
}

fn lit(a: &mut Arena, s: &str) -> u32 {
    push_text(a, s).expect("literal accepted by push_text")
}

/// An arena value read back as Q.
fn val(r: &Run, v: u32) -> Q {
    to_q(&r.a, v).expect("value fits i128")
}

fn fr(n: i128, d: i128) -> Q {
    q128::q(n, d)
}

fn whole(n: i128) -> Q {
    q128::qi(n)
}

/// Pushes the typed lengths and returns the input over them. `min` None = keep/scrap not decided.
fn build_input(a: &mut Arena, piece: &str, count: u32, stock: &str, kerf: &str, end: &str, min: Option<&str>) -> CutInput {
    let piece = lit(a, piece);
    let stock = lit(a, stock);
    let kerf = lit(a, kerf);
    let end_allowance = lit(a, end);
    let min_offcut = min.map(|m| lit(a, m));
    CutInput { piece, count, stock, kerf, end_allowance, min_offcut }
}

/// Runs cut_plan on fresh tables and returns the raw result (for the refusal tests).
fn attempt(piece: &str, count: u32, stock: &str, kerf: &str, end: &str, min: Option<&str>) -> Result<CutPlan, PlanError> {
    let mut a = arena_new();
    let mut t = trace_new();
    let mut c = calls_new();
    let input = build_input(&mut a, piece, count, stock, kerf, end, min);
    cut_plan(&mut a, &mut t, &mut c, &input, &DEFAULT_LIMITS)
}

/// Runs a valid input and keeps everything; a refusal here is a test failure.
fn run(piece: &str, count: u32, stock: &str, kerf: &str, end: &str, min: Option<&str>) -> Run {
    let mut a = arena_new();
    let mut t = trace_new();
    let mut c = calls_new();
    let input = build_input(&mut a, piece, count, stock, kerf, end, min);
    let plan = match cut_plan(&mut a, &mut t, &mut c, &input, &DEFAULT_LIMITS) {
        Ok(p) => p,
        Err(_) => panic!("cut_plan refused a valid input: {piece} {count} {stock} {kerf} {end} {min:?}"),
    };
    Run { a, t, c, input, plan }
}

/// The worked example: L = 1524, n = 3, S = 6096, k = 127/40, t = 0, u = 300.
fn worked() -> Run {
    run("1524", 3, "6096", "127/40", "0", Some("300"))
}

fn count_kind(t: &Trace, kind: u16) -> usize {
    t.kind.iter().filter(|&&k| k == kind).count()
}

/// The five step columns of a trace are written together, one row at a time, so they have one length.
fn columns_equal(t: &Trace) -> bool {
    let n = t.kind.len();
    t.parent.len() == n && t.ins.len() == n && t.outs.len() == n && t.pos.len() == n
}

// ------------------------------------------------------------------ worked example

#[test]
fn worked_example_constants_are_what_the_docs_say() {
    // r = 6096 - 4572 - 2 x 127/40 = 1524 - 127/20 = 30353/20 (1517.65)
    let rem = q128::sub(q128::sub(whole(6096), whole(4572)), q128::mul(whole(2), fr(127, 40)));
    assert_eq!(rem, fr(30353, 20));
    // offcut = r - k = 30353/20 - 127/40 = 60706/40 - 127/40 = 60579/40 (1514.475)
    assert_eq!(q128::sub(rem, fr(127, 40)), fr(60579, 40));
    // 4 x 1524 + 3 x 127/40 = 6096 + 381/40 = 244221/40 (6105.525) > 6096
    let four = q128::add(whole(4 * 1524), q128::mul(whole(3), fr(127, 40)));
    assert_eq!(four, fr(244221, 40));
    assert_eq!(q128::cmp(four, whole(6096)), Ordering::Greater);
}

#[test]
fn worked_example_one_bar_three_pieces() {
    let r = worked();
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (3, 1), "m = 3, B = 1");
    assert_eq!(p.groups.len(), 1, "one group when B = 1");
    let g = &p.groups[0];
    assert_eq!((g.bars, g.pieces, g.cuts), (1, 3, 3));
    assert_eq!(val(&r, g.remainder), fr(30353, 20));
    assert_eq!(val(&r, g.offcut), fr(60579, 40));
    assert_eq!(g.offcut_kept, Some(true), "60579/40 >= 300");
    assert!(!g.last_cut_consumes_remainder);
    assert_eq!(val(&r, p.kept), fr(60579, 40));
    assert_eq!(val(&r, p.undecided), whole(0), "the keep/scrap rule is decided, so nothing is undecided");
    assert_eq!(p.total_cuts, 3);
    // waste = 6096 - 4572 - 60579/40 = 381/40 = 3 kerfs
    assert_eq!(val(&r, p.waste), fr(381, 40));
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn worked_example_four_pieces_is_two_bars() {
    let r = run("1524", 4, "6096", "127/40", "0", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (3, 2), "m = 3, B = ceil(4/3) = 2");
    assert_eq!(p.groups.len(), 2);
    let (full, last) = (&p.groups[0], &p.groups[1]);
    assert_eq!((full.bars, full.pieces, full.cuts), (1, 3, 3));
    assert_eq!(val(&r, full.offcut), fr(60579, 40));
    // last bar: one piece, r = 6096 - 1524 = 4572, offcut 4572 - 127/40 = 182753/40
    assert_eq!((last.bars, last.pieces, last.cuts), (1, 1, 1));
    assert_eq!(val(&r, last.remainder), whole(4572));
    assert_eq!(val(&r, last.offcut), fr(182753, 40));
    assert_eq!(last.offcut_kept, Some(true));
    assert_eq!(p.total_cuts, 4);
    // kept = (60579 + 182753)/40 = 243332/40 = 60833/10; waste = 12192 - 6096 - 60833/10 = 127/10 = 4 kerfs
    assert_eq!(val(&r, p.kept), fr(60833, 10));
    assert_eq!(val(&r, p.waste), fr(127, 10));
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn count_not_divisible_by_m_leaves_a_short_last_bar() {
    // n = 5: bars carry 3 and 2 pieces. Last group r = 6096 - 3048 - 127/40 = 121793/40.
    let r = run("1524", 5, "6096", "127/40", "0", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (3, 2));
    let (full, last) = (&p.groups[0], &p.groups[1]);
    assert_eq!((full.bars, full.pieces), (1, 3));
    assert_eq!((last.bars, last.pieces, last.cuts), (1, 2, 2));
    assert_eq!(val(&r, last.remainder), fr(121793, 40));
    // offcut = 121793/40 - 127/40 = 121666/40 = 60833/20
    assert_eq!(val(&r, last.offcut), fr(60833, 20));
    assert_eq!(p.total_cuts, 5);
    // kept = 60579/40 + 121666/40 = 182245/40; waste = 12192 - 7620 - 182245/40 = 635/40 = 127/8 = 5 kerfs
    assert_eq!(val(&r, p.waste), fr(127, 8));
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn whole_bars_merge_into_one_group() {
    // n = 6 = 2m: the last bar also carries m pieces, so the two groups merge into (2 bars, 3 pieces).
    let r = run("1524", 6, "6096", "127/40", "0", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (3, 2));
    assert_eq!(p.groups.len(), 1);
    assert_eq!((p.groups[0].bars, p.groups[0].pieces, p.groups[0].cuts), (2, 3, 3));
    assert_eq!(p.total_cuts, 6);
    // waste = 12192 - 9144 - 2 x 60579/40 = 3048 - 60579/20 = 381/20 = 6 kerfs
    assert_eq!(val(&r, p.waste), fr(381, 20));
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn single_bar_with_fewer_pieces_than_m() {
    // n = 2 < m = 3: one bar, and its group carries n pieces; r uses that group's q = 2.
    // r = 6096 - 3048 - 127/40 = 121793/40; offcut = 60833/20; waste = 6.35 = 127/20 = 2 kerfs.
    let r = run("1524", 2, "6096", "127/40", "0", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (3, 1));
    assert_eq!(p.groups.len(), 1);
    let g = &p.groups[0];
    assert_eq!((g.bars, g.pieces, g.cuts), (1, 2, 2));
    assert_eq!(val(&r, g.remainder), fr(121793, 40));
    assert_eq!(val(&r, g.offcut), fr(60833, 20));
    assert_eq!(p.total_cuts, 2);
    assert_eq!(val(&r, p.waste), fr(127, 20));
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn end_allowance_lowers_pieces_per_bar() {
    // t = 1600: S - t = 4496. 3L + 2k = 4578.35 > 4496, so m drops to 2 (2L + k = 3051.175 <= 4496).
    let r = run("1524", 3, "6096", "127/40", "1600", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (2, 2));
    assert_eq!(p.groups.len(), 2);
    let (full, last) = (&p.groups[0], &p.groups[1]);
    assert_eq!((full.bars, full.pieces, full.cuts), (1, 2, 2));
    // r = 4496 - 3048 - 127/40 = 57793/40 (1444.825); offcut = 28833/20 (1441.65)
    assert_eq!(val(&r, full.remainder), fr(57793, 40));
    assert_eq!(val(&r, full.offcut), fr(28833, 20));
    // last bar: one piece, r = 4496 - 1524 = 2972; offcut = 118753/40 (2968.825)
    assert_eq!((last.bars, last.pieces, last.cuts), (1, 1, 1));
    assert_eq!(val(&r, last.remainder), whole(2972));
    assert_eq!(val(&r, last.offcut), fr(118753, 40));
    assert_eq!(p.total_cuts, 3);
    // waste = material - in - kept = 12192 - 4572 - 176419/40 = 128381/40 = 2 x 1600 + 3 kerfs
    assert_eq!(val(&r, p.waste), fr(128381, 40));
    assert!(check_plan(&r.a, &r.input, p));
}

// ------------------------------------------------------------------ edge cases

#[test]
fn zero_remainder_gives_q_minus_one_cuts_and_no_offcut() {
    // S = 3L + 2k exactly: 3002 = 3 x 1000 + 2 x 1
    let r = run("1000", 3, "3002", "1", "0", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (3, 1));
    let g = &p.groups[0];
    assert_eq!((g.bars, g.pieces, g.cuts), (1, 3, 2));
    assert_eq!(val(&r, g.remainder), whole(0));
    assert_eq!(val(&r, g.offcut), whole(0));
    assert_eq!(g.offcut_kept, None, "no offcut, so nothing to keep or scrap");
    assert!(!g.last_cut_consumes_remainder);
    assert_eq!(val(&r, p.kept), whole(0));
    assert_eq!(val(&r, p.waste), whole(2), "two kerfs");
    assert_eq!(p.total_cuts, 2);
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn remainder_within_one_kerf_is_consumed_by_the_last_cut() {
    // S - 2L - k = 5 with 0 < 5 <= 10: two cuts, the second consumes the remainder, no offcut.
    let r = run("1000", 2, "2015", "10", "0", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (2, 1));
    let g = &p.groups[0];
    assert_eq!((g.bars, g.pieces, g.cuts), (1, 2, 2));
    assert_eq!(val(&r, g.remainder), whole(5));
    assert_eq!(val(&r, g.offcut), whole(0));
    assert_eq!(g.offcut_kept, None);
    assert!(g.last_cut_consumes_remainder);
    // waste = (q-1)k + r = 10 + 5 = 15
    assert_eq!(val(&r, p.waste), whole(15));
    assert_eq!(p.total_cuts, 2);
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn remainder_equal_to_kerf_is_still_consumed() {
    // S - 2L - k = 10 = k: the 0 < r <= k branch, not the r > k branch.
    let r = run("1000", 2, "2020", "10", "0", Some("300"));
    let p = &r.plan;
    let g = &p.groups[0];
    assert_eq!((g.bars, g.pieces, g.cuts), (1, 2, 2));
    assert_eq!(val(&r, g.remainder), whole(10));
    assert_eq!(val(&r, g.offcut), whole(0));
    assert!(g.last_cut_consumes_remainder);
    assert_eq!(val(&r, p.waste), whole(20));
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn offcut_is_kept_exactly_when_at_least_the_minimum() {
    // S = 2030: r = 20, k = 10, offcut = 10. u = 10 keeps it (>= is inclusive); u = 11 scraps it.
    let kept = run("1000", 2, "2030", "10", "0", Some("10"));
    assert_eq!(kept.plan.groups[0].offcut_kept, Some(true));
    assert_eq!(val(&kept, kept.plan.kept), whole(10));

    let scrapped = run("1000", 2, "2030", "10", "0", Some("11"));
    assert_eq!(scrapped.plan.groups[0].offcut_kept, Some(false));
    assert_eq!(val(&scrapped, scrapped.plan.kept), whole(0));
    // waste = 2030 - 2000 = 30 = 2 kerfs + the scrapped offcut 10
    assert_eq!(val(&scrapped, scrapped.plan.waste), whole(30));
    assert!(check_plan(&scrapped.a, &scrapped.input, &scrapped.plan));
}

#[test]
fn undecided_minimum_offcut_is_never_guessed_and_never_waste() {
    // min_offcut None: the offcut is still computed, but kept is 0, the flag is None, and the offcut is
    // undecided. Waste is the kerf losses only: 6096 - 4572 - 60579/40 = 381/40 = 3 kerfs.
    let r = run("1524", 3, "6096", "127/40", "0", None);
    let g = &r.plan.groups[0];
    assert_eq!(g.offcut_kept, None);
    assert_eq!(val(&r, g.offcut), fr(60579, 40));
    assert_eq!(val(&r, r.plan.kept), whole(0));
    assert_eq!(val(&r, r.plan.undecided), fr(60579, 40), "the offcut is undecided, not waste");
    assert_eq!(val(&r, r.plan.waste), fr(381, 40), "kerf losses only (3 x 127/40)");
    assert!(check_plan(&r.a, &r.input, &r.plan));
}

#[test]
fn undecided_offcuts_sum_over_every_bar() {
    // n = 4, min None: undecided = 60579/40 + 182753/40 = 60833/10; waste = 12192 - 6096 - 60833/10 = 127/10 = 4 kerfs
    let r = run("1524", 4, "6096", "127/40", "0", None);
    assert_eq!(val(&r, r.plan.undecided), fr(60833, 10));
    assert_eq!(val(&r, r.plan.kept), whole(0));
    assert_eq!(val(&r, r.plan.waste), fr(127, 10));
    assert!(check_plan(&r.a, &r.input, &r.plan));
}

#[test]
fn piece_exactly_fitting_after_end_allowance_is_one_bar() {
    // L = S - t = 980: m = 1, r = 1000 - 20 - 980 = 0, no cuts; waste is the end allowance.
    let r = run("980", 1, "1000", "10", "20", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (1, 1));
    let g = &p.groups[0];
    assert_eq!((g.bars, g.pieces, g.cuts), (1, 1, 0));
    assert_eq!(val(&r, g.remainder), whole(0));
    assert_eq!(p.total_cuts, 0);
    assert_eq!(val(&r, p.waste), whole(20));
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn piece_longer_than_stock_is_refused() {
    let mut a = arena_new();
    let mut t = trace_new();
    let mut c = calls_new();
    let input = build_input(&mut a, "3000", 1, "2000", "0", "0", None);
    let r = cut_plan(&mut a, &mut t, &mut c, &input, &DEFAULT_LIMITS);
    assert!(matches!(r, Err(PlanError::PieceTooLong)));
    // the header step is recorded before the refusal
    assert_eq!(count_kind(&t, K_CUT_PLAN), 1);
}

#[test]
fn piece_one_mm_past_stock_less_allowance_is_refused() {
    // L = S - t + 1 = 981 with S = 1000, t = 20: m = 0, the boundary above the exact fit.
    assert!(matches!(attempt("981", 1, "1000", "10", "20", None), Err(PlanError::PieceTooLong)));
}

#[test]
fn an_end_allowance_that_uses_the_whole_bar_is_no_usable_stock() {
    // t = S: S - t = 0, and t > S: S - t < 0. Both are refused before the piece is looked at.
    assert!(matches!(attempt("1000", 1, "1000", "10", "1000", None), Err(PlanError::NoUsableStock)));
    assert!(matches!(attempt("1000", 1, "1000", "10", "1200", None), Err(PlanError::NoUsableStock)));
}

#[test]
fn no_usable_stock_is_decided_before_piece_too_long() {
    // the piece (5000) is also longer than the stock, but the allowance uses the whole bar: NoUsableStock wins
    assert!(matches!(attempt("5000", 1, "1000", "0", "1200", None), Err(PlanError::NoUsableStock)));
}

#[test]
fn zero_kerf_is_allowed() {
    // k = 0: m = floor(6096 / 1524) = 4; the one bar carries n = 3 pieces; r = 1524 is the offcut.
    let r = run("1524", 3, "6096", "0", "0", Some("300"));
    let p = &r.plan;
    assert_eq!((p.per_bar, p.bars), (4, 1));
    let g = &p.groups[0];
    assert_eq!((g.bars, g.pieces, g.cuts), (1, 3, 3));
    assert_eq!(val(&r, g.remainder), whole(1524));
    assert_eq!(val(&r, g.offcut), whole(1524));
    assert_eq!(g.offcut_kept, Some(true));
    assert_eq!(val(&r, p.waste), whole(0));
    assert!(check_plan(&r.a, &r.input, p));
}

#[test]
fn non_positive_lengths_and_allowances_are_refused() {
    assert!(matches!(attempt("0", 1, "6096", "0", "0", None), Err(PlanError::NonPositive(_))));
    assert!(matches!(attempt("-1524", 1, "6096", "0", "0", None), Err(PlanError::NonPositive(_))));
    assert!(matches!(attempt("1524", 1, "0", "0", "0", None), Err(PlanError::NonPositive(_))));
    assert!(matches!(attempt("1524", 1, "-6096", "0", "0", None), Err(PlanError::NonPositive(_))));
    assert!(matches!(attempt("1524", 1, "6096", "-1", "0", None), Err(PlanError::NonPositive(_))));
    assert!(matches!(attempt("1524", 1, "6096", "0", "-1", None), Err(PlanError::NonPositive(_))));
    assert!(matches!(attempt("1524", 1, "6096", "0", "0", Some("-1")), Err(PlanError::NonPositive(_))));
}

#[test]
fn zero_count_is_refused() {
    assert!(matches!(attempt("1524", 0, "6096", "127/40", "0", None), Err(PlanError::CountZero)));
}

#[test]
fn step_cap_is_reported_as_a_tool_error() {
    // Three steps is far below what one RAT_SUB needs: the engine's step-cap stop comes back as a tool error,
    // and cutplan passes that error through.
    let mut a = arena_new();
    let mut t = trace_new();
    let mut c = calls_new();
    let input = build_input(&mut a, "1524", 3, "6096", "127/40", "0", Some("300"));
    let tiny = Limits { max_digits: 10_000, max_steps: 3 };
    let r = cut_plan(&mut a, &mut t, &mut c, &input, &tiny);
    assert!(matches!(r, Err(PlanError::Tool(ToolError::StepCap))));
}

// ------------------------------------------------------------------ trace rows, columns and determinism

#[test]
fn header_step_is_written_once_and_calls_are_in_range() {
    let r = worked();
    assert_eq!(count_kind(&r.t, K_CUT_PLAN), 1, "one K_CUT_PLAN header per plan");
    assert!(r.plan.call_first <= r.plan.call_last);
    assert!((r.plan.call_last as usize) < r.c.opcode.len(), "call range lies in the calls table");
}

#[test]
fn header_slots_are_arena_indices_with_the_count_as_an_integer() {
    let r = worked();
    let i = r.t.kind.iter().position(|&k| k == K_CUT_PLAN).expect("a header row");
    assert_eq!(to_q(&r.a, r.t.ins[i][0]), Some(whole(3)), "ins[0] is the arena integer 3");
    assert_eq!(r.t.ins[i][1], r.input.piece, "ins[1] is the piece");
    assert_eq!(r.t.ins[i][2], r.input.stock, "ins[2] is the stock");
    assert_eq!(r.t.outs[i][0], r.input.kerf, "outs[0] is the kerf");
    assert_eq!(r.t.outs[i][1], r.input.end_allowance, "outs[1] is the end allowance");
}

#[test]
fn trace_columns_have_equal_length_on_every_exit() {
    // success
    assert!(columns_equal(&worked().t));
    // PieceTooLong, after the header
    let mut a = arena_new();
    let mut t = trace_new();
    let mut c = calls_new();
    let input = build_input(&mut a, "3000", 1, "2000", "0", "0", None);
    assert!(matches!(cut_plan(&mut a, &mut t, &mut c, &input, &DEFAULT_LIMITS), Err(PlanError::PieceTooLong)));
    assert!(columns_equal(&t), "PieceTooLong");
    // NoUsableStock, after the header
    let mut a = arena_new();
    let mut t = trace_new();
    let mut c = calls_new();
    let input = build_input(&mut a, "1000", 1, "1000", "10", "1000", None);
    assert!(matches!(cut_plan(&mut a, &mut t, &mut c, &input, &DEFAULT_LIMITS), Err(PlanError::NoUsableStock)));
    assert!(columns_equal(&t), "NoUsableStock");
    // the step cap, part way through the calls
    let mut a = arena_new();
    let mut t = trace_new();
    let mut c = calls_new();
    let input = build_input(&mut a, "1524", 3, "6096", "127/40", "0", Some("300"));
    let tiny = Limits { max_digits: 10_000, max_steps: 3 };
    assert!(cut_plan(&mut a, &mut t, &mut c, &input, &tiny).is_err());
    assert!(columns_equal(&t), "step cap");
}

#[test]
fn trace_id_is_stable_and_moves_with_kerf() {
    let x = run("1524", 3, "6096", "127/40", "0", Some("300"));
    let y = run("1524", 3, "6096", "127/40", "0", Some("300"));
    let z = run("1524", 3, "6096", "1/8", "0", Some("300"));
    let id = |r: &Run| trace_id_hex(&r.a, &r.t, &r.c);
    assert_eq!(id(&x), id(&y), "same plan, same trace ID");
    assert_ne!(id(&x), id(&z), "a different kerf changes the trace ID");
}

// ------------------------------------------------------------------ check_plan and check_plan_status (independent)

/// Runs `f` on a fresh worked-example run and asks check_plan_status about the result.
fn status_after(f: impl FnOnce(&mut Run)) -> Check {
    let mut r = worked();
    f(&mut r);
    check_plan_status(&r.a, &r.input, &r.plan)
}

#[test]
fn check_plan_accepts_the_untouched_plan() {
    assert_eq!(status_after(|_| {}), Check::Pass);
    let r = worked();
    assert!(check_plan(&r.a, &r.input, &r.plan));
}

#[test]
fn check_plan_rejects_tampered_counts() {
    assert_eq!(status_after(|r| r.plan.per_bar += 1), Check::Fail);
    // per_bar - 1 breaks maximality: (m+1)L + mk > S - t must hold
    assert_eq!(status_after(|r| r.plan.per_bar -= 1), Check::Fail);
    assert_eq!(status_after(|r| r.plan.bars += 1), Check::Fail);
    assert_eq!(status_after(|r| r.plan.total_cuts += 1), Check::Fail);
    assert_eq!(status_after(|r| r.plan.groups[0].cuts += 1), Check::Fail);
    // pieces summed over bars must equal n
    assert_eq!(status_after(|r| r.plan.groups[0].pieces += 1), Check::Fail);
    assert_eq!(status_after(|r| r.plan.groups[0].bars += 1), Check::Fail);
}

#[test]
fn check_plan_rejects_tampered_lengths_and_flags() {
    assert_eq!(status_after(|r| r.plan.waste = r.input.piece), Check::Fail);
    assert_eq!(status_after(|r| r.plan.kept = r.input.kerf), Check::Fail);
    assert_eq!(status_after(|r| r.plan.undecided = r.input.piece), Check::Fail, "undecided is checked too");
    // a changed offcut index: the stock's index holds 6096, not 60579/40
    assert_eq!(status_after(|r| r.plan.groups[0].offcut = r.input.stock), Check::Fail);
    assert_eq!(status_after(|r| r.plan.groups[0].remainder = r.input.kerf), Check::Fail);
    assert_eq!(status_after(|r| r.plan.groups[0].offcut_kept = Some(false)), Check::Fail);
    assert_eq!(status_after(|r| r.plan.groups[0].offcut_kept = None), Check::Fail);
    assert_eq!(status_after(|r| r.plan.groups[0].last_cut_consumes_remainder = true), Check::Fail);
}

#[test]
fn check_plan_rejects_tampered_material_and_in_pieces() {
    // the worked example has one bar, so material = 6096 = the stock's value: a different index with another value
    assert_eq!(status_after(|r| r.plan.material = r.input.piece), Check::Fail);
    assert_eq!(status_after(|r| r.plan.in_pieces = r.input.stock), Check::Fail);
    assert_eq!(status_after(|r| r.plan.in_pieces = r.input.kerf), Check::Fail);
}

#[test]
fn checker_fails_on_inputs_outside_the_sign_rules() {
    let mut r = worked();
    r.input.kerf = lit(&mut r.a, "-127/40");
    assert_eq!(check_plan_status(&r.a, &r.input, &r.plan), Check::Fail, "k < 0");
    let mut r = worked();
    r.input.piece = lit(&mut r.a, "0");
    assert_eq!(check_plan_status(&r.a, &r.input, &r.plan), Check::Fail, "L = 0");
    let mut r = worked();
    r.input.min_offcut = Some(lit(&mut r.a, "-300"));
    assert_eq!(check_plan_status(&r.a, &r.input, &r.plan), Check::Fail, "u < 0");
}

#[test]
fn plan_q_returns_none_outside_the_rules() {
    let (l, s, k, z) = (whole(1524), whole(6096), fr(127, 40), whole(0));
    assert!(plan_q(l, 3, s, k, z, None).is_some(), "the valid inputs plan");
    assert!(plan_q(whole(0), 3, s, k, z, None).is_none(), "L > 0");
    assert!(plan_q(l, 3, whole(-6096), k, z, None).is_none(), "S > 0");
    assert!(plan_q(l, 3, s, whole(-1), z, None).is_none(), "k >= 0");
    assert!(plan_q(l, 3, s, k, whole(-1), None).is_none(), "t >= 0");
    assert!(plan_q(l, 3, s, k, z, Some(whole(-1))).is_none(), "u >= 0");
    assert!(plan_q(l, 0, s, k, z, None).is_none(), "count >= 1");
    assert!(plan_q(l, 3, s, k, whole(6096), None).is_none(), "S - t <= 0");
    assert!(plan_q(l, 3, s, k, whole(7000), None).is_none(), "S - t < 0");
}

/// The same worked plan with denominators near 1e20: S = 609599999999999999932951/99999999999999999989
/// (6096 mm) and L = 152399999999999999983239/99999999999999999989 (1524 mm). Each value fits i128, but the
/// products the checker forms (about 1e47) do not.
fn big_run() -> Run {
    run(
        "152399999999999999983239/99999999999999999989",
        3,
        "609599999999999999932951/99999999999999999989",
        "127/40",
        "0",
        Some("300"),
    )
}

#[test]
fn check_plan_status_is_unchecked_when_products_overflow_and_does_not_panic() {
    let r = big_run();
    assert_eq!(check_plan_status(&r.a, &r.input, &r.plan), Check::Unchecked);
    assert!(!check_plan(&r.a, &r.input, &r.plan), "unchecked is not a pass");
    // the engine's plan is exact and its values fit i128 here; only the checker's products do not
    assert!(to_q(&r.a, r.plan.material).is_some());
    let big = |s: &str| q128::parse(s).expect("literal");
    let none = plan_q(
        big("152399999999999999983239/99999999999999999989"),
        3,
        big("609599999999999999932951/99999999999999999989"),
        fr(127, 40),
        whole(0),
        Some(whole(300)),
    );
    assert!(none.is_none(), "plan_q has no q128 plan when a product overflows");
}

#[test]
fn a_value_past_i128_is_unchecked_not_a_panic() {
    // 10^40 has 41 digits: the checker cannot read it, so the status is Unchecked
    let mut r = worked();
    let huge = lit(&mut r.a, &format!("1{}", "0".repeat(40)));
    r.input.stock = huge;
    assert_eq!(check_plan_status(&r.a, &r.input, &r.plan), Check::Unchecked);
}

// ------------------------------------------------------------------ brute force (10,000 seeded cases)

/// Splitmix64, our own copy (the test takes no dependency on the crate's RNG).
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Uniform integer in lo..=hi.
fn pick(s: &mut u64, lo: i128, hi: i128) -> i128 {
    lo + (splitmix64(s) % ((hi - lo + 1) as u64)) as i128
}

/// The denominators of every rational in the sweep (lengths, kerf, allowance and minimum offcut).
const DENS: [i128; 10] = [1, 2, 4, 5, 8, 10, 16, 20, 40, 80];

/// One seeded case. Rationals are (numerator, denominator).
#[derive(Clone, Copy, Debug)]
struct Case {
    s: (i128, i128),
    l: (i128, i128),
    k: (i128, i128),
    t: (i128, i128),
    u: Option<(i128, i128)>,
    n: u32,
}

/// S in [100, 20000] mm, L in [1, S], k in [0, 200], t in [0, 50] with one draw in 50 at or just past S
/// (refused as NoUsableStock or PieceTooLong), u in [0, 1000] or None (one draw in 8: keep/scrap undecided),
/// n in [1, 200]. Every rational has a denominator from DENS.
fn draw_case(s: &mut u64) -> Case {
    let ds = DENS[pick(s, 0, 9) as usize];
    let sn = pick(s, 100 * ds, 20_000 * ds);
    let dl = DENS[pick(s, 0, 9) as usize];
    let ln = pick(s, dl, sn * dl / ds); // L = ln/dl, from 1 up to S
    let dk = DENS[pick(s, 0, 9) as usize];
    let kn = pick(s, 0, 200 * dk);
    let dt = DENS[pick(s, 0, 9) as usize];
    let t = if pick(s, 0, 49) == 0 {
        (sn * dt / ds + pick(s, 0, 3 * dt), dt) // at or just past S
    } else {
        (pick(s, 0, 50 * dt), dt)
    };
    let du = DENS[pick(s, 0, 9) as usize];
    let u = if pick(s, 0, 7) == 0 { None } else { Some((pick(s, 0, 1000 * du), du)) };
    let n = pick(s, 1, 200) as u32;
    Case { s: (sn, ds), l: (ln, dl), k: (kn, dk), t, u, n }
}

fn frac_text(x: (i128, i128)) -> String {
    format!("{}/{}", x.0, x.1)
}

/// The CutInput for a case, pushed into `a`.
fn case_input(a: &mut Arena, c: &Case) -> CutInput {
    CutInput {
        piece: lit(a, &frac_text(c.l)),
        count: c.n,
        stock: lit(a, &frac_text(c.s)),
        kerf: lit(a, &frac_text(c.k)),
        end_allowance: lit(a, &frac_text(c.t)),
        min_offcut: c.u.map(|u| lit(a, &frac_text(u))),
    }
}

struct RefGroup {
    bars: i128,
    pieces: i128,
    cuts: i128,
    r: Q,
    offcut: Q,
    kept: Option<bool>,
    consumes: bool,
}

struct Reference {
    per_bar: i128,
    bars: i128,
    groups: Vec<RefGroup>,
    total_cuts: i128,
    kept: Q,
    undecided: Q,
    waste: Q,
}

/// What the brute-force model (`reference`) says a case must do.
enum Expect {
    NoStock,
    TooLong,
    Plan(Reference),
}

/// The plan by definition, looping q upward from 1. No engine and no plan_q.
fn reference(l: Q, n: i128, s: Q, k: Q, t: Q, u: Option<Q>) -> Expect {
    let zero = whole(0);
    let avail = q128::sub(s, t);
    if avail.num <= 0 {
        return Expect::NoStock;
    }
    // m = largest q with qL + (q-1)k <= S - t
    let mut m: i128 = 0;
    loop {
        let q = m + 1;
        let need = q128::add(q128::mul(whole(q), l), q128::mul(whole(q - 1), k));
        if q128::cmp(need, avail) == Ordering::Greater {
            break;
        }
        m = q;
    }
    if m == 0 {
        return Expect::TooLong;
    }
    let bars = (n + m - 1) / m;
    let last = n - (bars - 1) * m;
    // groups: (bars, pieces per bar)
    let shape: Vec<(i128, i128)> = if bars == 1 {
        vec![(1, n)]
    } else if last == m {
        vec![(bars, m)]
    } else {
        vec![(bars - 1, m), (1, last)]
    };
    let mut groups = Vec::new();
    let mut total_cuts = 0i128;
    let mut kept = zero;
    let mut undecided = zero;
    for (gb, gp) in shape {
        let r = q128::sub(q128::sub(avail, q128::mul(whole(gp), l)), q128::mul(whole(gp - 1), k));
        let (cuts, offcut, consumes) = if r == zero {
            (gp - 1, zero, false)
        } else if q128::cmp(r, k) != Ordering::Greater {
            (gp, zero, true)
        } else {
            (gp, q128::sub(r, k), false)
        };
        let flag = match u {
            Some(uu) if offcut != zero => Some(q128::cmp(offcut, uu) != Ordering::Less),
            _ => None,
        };
        if flag == Some(true) {
            kept = q128::add(kept, q128::mul(whole(gb), offcut));
        }
        if u.is_none() {
            undecided = q128::add(undecided, q128::mul(whole(gb), offcut));
        }
        total_cuts += gb * cuts;
        groups.push(RefGroup { bars: gb, pieces: gp, cuts, r, offcut, kept: flag, consumes });
    }
    let material = q128::mul(whole(bars), s);
    let in_pieces = q128::mul(whole(n), l);
    let waste = q128::sub(q128::sub(q128::sub(material, in_pieces), kept), undecided);
    Expect::Plan(Reference { per_bar: m, bars, groups, total_cuts, kept, undecided, waste })
}

/// Field-by-field comparison of cut_plan's output with the brute-force model, plus the checker and plan_q.
fn compare_plan(a: &Arena, input: &CutInput, rf: &Reference, p: &CutPlan) -> Result<(), String> {
    let mut bad: Vec<String> = Vec::new();
    if p.per_bar as i128 != rf.per_bar {
        bad.push(format!("per_bar {} != {}", p.per_bar, rf.per_bar));
    }
    if p.bars as i128 != rf.bars {
        bad.push(format!("bars {} != {}", p.bars, rf.bars));
    }
    if p.total_cuts as i128 != rf.total_cuts {
        bad.push(format!("total_cuts {} != {}", p.total_cuts, rf.total_cuts));
    }
    if to_q(a, p.kept) != Some(rf.kept) {
        bad.push(format!("kept {:?} != {:?}", to_q(a, p.kept), rf.kept));
    }
    if to_q(a, p.undecided) != Some(rf.undecided) {
        bad.push(format!("undecided {:?} != {:?}", to_q(a, p.undecided), rf.undecided));
    }
    if to_q(a, p.waste) != Some(rf.waste) {
        bad.push(format!("waste {:?} != {:?}", to_q(a, p.waste), rf.waste));
    }
    if p.groups.len() != rf.groups.len() {
        bad.push(format!("{} groups, expected {}", p.groups.len(), rf.groups.len()));
    } else {
        for (g, e) in p.groups.iter().zip(rf.groups.iter()) {
            let shape = (g.bars as i128, g.pieces as i128, g.cuts as i128);
            if shape != (e.bars, e.pieces, e.cuts) {
                bad.push(format!("group (bars, pieces, cuts) {:?} != {:?}", shape, (e.bars, e.pieces, e.cuts)));
            }
            if to_q(a, g.remainder) != Some(e.r) {
                bad.push(format!("remainder {:?} != {:?}", to_q(a, g.remainder), e.r));
            }
            if to_q(a, g.offcut) != Some(e.offcut) {
                bad.push(format!("offcut {:?} != {:?}", to_q(a, g.offcut), e.offcut));
            }
            if g.offcut_kept != e.kept {
                bad.push(format!("offcut_kept {:?} != {:?}", g.offcut_kept, e.kept));
            }
            if g.last_cut_consumes_remainder != e.consumes {
                bad.push(format!("consumes {} != {}", g.last_cut_consumes_remainder, e.consumes));
            }
        }
    }
    let status = check_plan_status(a, input, p);
    if status != Check::Pass {
        bad.push(format!("check_plan_status said {status:?}"));
    }
    // plan_q, the q128-only plan, must agree with the loop as well
    let l = to_q(a, input.piece).expect("piece fits i128");
    let s = to_q(a, input.stock).expect("stock fits i128");
    let k = to_q(a, input.kerf).expect("kerf fits i128");
    let t = to_q(a, input.end_allowance).expect("end allowance fits i128");
    let u = input.min_offcut.map(|x| to_q(a, x).expect("min offcut fits i128"));
    match plan_q(l, input.count as i128, s, k, t, u) {
        None => bad.push("plan_q gave no plan".to_string()),
        Some(qp) => {
            if qp.per_bar != rf.per_bar || qp.bars != rf.bars {
                bad.push("plan_q: per_bar or bars differ".to_string());
            }
            if qp.groups.len() != rf.groups.len() {
                bad.push("plan_q: group count differs".to_string());
            } else {
                for (grp, e) in qp.groups.iter().zip(rf.groups.iter()) {
                    let (gb, gp, gc, gr, go, gk) = *grp;
                    if (gb, gp, gc) != (e.bars, e.pieces, e.cuts) || gr != e.r || go != e.offcut || gk != e.kept {
                        bad.push("plan_q: a group differs".to_string());
                    }
                }
            }
            if qp.kept != rf.kept || qp.undecided != rf.undecided || qp.waste != rf.waste {
                bad.push("plan_q: kept, undecided or waste differs".to_string());
            }
        }
    }
    if bad.is_empty() {
        Ok(())
    } else {
        Err(bad.join("; "))
    }
}

/// How one case came out: refused for the stock, refused for the piece, or planned.
enum Outcome {
    NoStock,
    TooLong,
    Planned(Reference),
}

/// Runs one case through cut_plan and the brute-force model. Err: a mismatch, or a trace whose columns differ.
fn check_one(c: &Case) -> Result<Outcome, String> {
    let mut a = arena_new();
    let mut t = trace_new();
    let mut cl = calls_new();
    let input = case_input(&mut a, c);
    let (l, s, k, t_q) = (fr(c.l.0, c.l.1), fr(c.s.0, c.s.1), fr(c.k.0, c.k.1), fr(c.t.0, c.t.1));
    let u = c.u.map(|x| fr(x.0, x.1));
    let expect = reference(l, c.n as i128, s, k, t_q, u);
    let got = cut_plan(&mut a, &mut t, &mut cl, &input, &DEFAULT_LIMITS);
    if !columns_equal(&t) {
        return Err(format!("{c:?}: trace columns differ in length"));
    }
    match (expect, got) {
        (Expect::NoStock, Err(PlanError::NoUsableStock)) => {
            if plan_q(l, c.n as i128, s, k, t_q, u).is_some() {
                return Err(format!("{c:?}: plan_q planned with no usable stock"));
            }
            Ok(Outcome::NoStock)
        }
        (Expect::TooLong, Err(PlanError::PieceTooLong)) => Ok(Outcome::TooLong),
        (Expect::Plan(rf), Ok(p)) => {
            compare_plan(&a, &input, &rf, &p).map_err(|e| format!("{c:?}: {e}"))?;
            Ok(Outcome::Planned(rf))
        }
        (Expect::NoStock, got) => Err(format!("{c:?}: the brute-force model says S - t <= 0, cut_plan gave {got:?}")),
        (Expect::TooLong, got) => Err(format!("{c:?}: the brute-force model says m = 0, cut_plan gave {got:?}")),
        (Expect::Plan(_), Err(e)) => Err(format!("{c:?}: cut_plan refused a piece that fits: {e:?}")),
    }
}

/// The trace ID of one case's run (the refusal path records steps too).
fn traced_id(c: &Case) -> String {
    let mut a = arena_new();
    let mut t = trace_new();
    let mut cl = calls_new();
    let input = case_input(&mut a, c);
    let _ = cut_plan(&mut a, &mut t, &mut cl, &input, &DEFAULT_LIMITS);
    trace_id_hex(&a, &t, &cl)
}

#[test]
fn brute_force_10000_seeded_cases_agree() {
    let mut rng = 20261103u64;
    let (mut planned, mut too_long, mut no_stock, mut wrong_count) = (0u32, 0u32, 0u32, 0u32);
    let mut wrong: Vec<String> = Vec::new();
    let (mut multi_bar, mut two_groups, mut m_two_up) = (0u32, 0u32, 0u32);
    let (mut kept_yes, mut kept_no) = (0u32, 0u32);
    let (mut undecided_planned, mut u_none) = (0u32, 0u32);
    for i in 0..10_000u32 {
        let case = draw_case(&mut rng);
        if case.u.is_none() {
            u_none += 1;
        }
        match check_one(&case) {
            Ok(Outcome::NoStock) => no_stock += 1,
            Ok(Outcome::TooLong) => too_long += 1,
            Ok(Outcome::Planned(rf)) => {
                planned += 1;
                if rf.bars > 1 {
                    multi_bar += 1;
                }
                if rf.groups.len() == 2 {
                    two_groups += 1;
                }
                if rf.per_bar >= 2 {
                    m_two_up += 1;
                }
                if rf.groups.iter().any(|g| g.kept == Some(true)) {
                    kept_yes += 1;
                }
                if rf.groups.iter().any(|g| g.kept == Some(false)) {
                    kept_no += 1;
                }
                if rf.undecided != whole(0) {
                    undecided_planned += 1;
                }
            }
            Err(msg) => {
                wrong_count += 1;
                if wrong.len() < 5 {
                    wrong.push(format!("case {i}: {msg}"));
                }
            }
        }
    }
    assert_eq!(wrong_count, 0, "mismatches (first five): {wrong:#?}");
    assert_eq!(planned + too_long + no_stock, 10_000, "every case is a plan or a refusal");
    // the sweep reaches the shapes the draw can reach
    assert!(multi_bar > 0 && two_groups > 0 && m_two_up > 0, "bars {multi_bar}, groups {two_groups}, m>=2 {m_two_up}");
    assert!(kept_yes > 0 && kept_no > 0, "kept {kept_yes}, scrapped {kept_no}");
    assert!(undecided_planned > 0 && u_none > 0, "undecided plans {undecided_planned}, u None {u_none}");
    assert!(too_long > 0, "the PieceTooLong branch is exercised");
    assert!(no_stock > 0, "the NoUsableStock branch is exercised");
}

#[test]
fn trace_id_reproduces_across_runs_and_differs_across_seeds() {
    let mut ids: Vec<String> = Vec::new();
    for seed in 1..=200u64 {
        let mut s = seed;
        let c = draw_case(&mut s);
        let (first, second) = (traced_id(&c), traced_id(&c));
        assert_eq!(first, second, "seed {seed}: two runs, two trace IDs");
        ids.push(first);
    }
    ids.sort();
    ids.dedup();
    assert_eq!(ids.len(), 200, "distinct seeds give distinct trace IDs");
}
