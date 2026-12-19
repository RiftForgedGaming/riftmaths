//! Checker soundness against forged answers
//! whose error is a multiple of the three fixed primes, the no-live-prime verdict, the count-and-link check of
//! a matrix call's elimination rows, and the effective dense limit. `linalg.rs` pins the answers and
//! stays as it was; this file adds to it.

use riftmaths::check::*;
use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::gen::splitmix64;
use riftmaths::matrix::{SOLVE_NONE, SOLVE_UNIQUE};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

struct Sess {
    ar: Arena,
    tr: Trace,
    cl: Calls,
}

impl Sess {
    fn new() -> Self {
        Sess { ar: arena_new(), tr: trace_new(), cl: calls_new() }
    }
    fn cell(&mut self, t: &str) -> u32 {
        push_text(&mut self.ar, t).unwrap()
    }
    fn mat(&mut self, rows: &[&[&str]]) -> u32 {
        let mut cells = Vec::new();
        for r in rows {
            for t in r.iter() {
                cells.push(self.cell(t));
            }
        }
        push_mat(&mut self.ar, rows.len() as u32, rows.first().map_or(0, |r| r.len()) as u32, &cells)
    }
    fn go(&mut self, op: u16, args: [u32; 3]) -> usize {
        call(op, args, &mut self.ar, &mut self.tr, &mut self.cl, &DEFAULT_LIMITS) as usize
    }
    fn verdict(&self, c: usize) -> u8 {
        check_call(self.cl.opcode[c], self.cl.args[c], self.cl.result[c], self.cl.aux[c], self.cl.status[c], &self.ar)
    }
}

/// p1 p2 p3, the product of the checker's three fixed primes, as decimal text (37 digits).
fn d3() -> String {
    ((1u128 << 61) - 1).checked_mul(1_000_000_007).and_then(|x| x.checked_mul(998_244_353)).unwrap().to_string()
}

// ------------------------------------------------------------------ 1, 2: exact verdicts

#[test]
fn forged_none_for_a_matrix_with_a_prime_entry_is_rejected() {
    // Reproducer: 998244353 is one of the three primes, so A has rank 0 mod that prime, but not mod
    // the others, and the system [[998244353]] x = [[1]] has the solution 1/998244353
    let mut s = Sess::new();
    let a = s.mat(&[&["998244353"]]);
    let b = s.mat(&[&["1"]]);
    let c = s.go(OP_MAT_SOLVE, [a, b, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_NONE);
    assert_eq!(s.verdict(c), V_PASS);
    let none = s.cell(&SOLVE_NONE.to_string());
    let forged = check_call(OP_MAT_SOLVE, s.cl.args[c], NO_VALUE, [none, NO_VALUE, NO_VALUE, NO_VALUE], ERR_NONE, &s.ar);
    assert_eq!(forged, V_WRONG);
}

#[test]
fn forged_none_for_entries_that_are_multiples_of_all_three_primes_is_rejected_and_a_true_none_passes() {
    let d = d3();
    let mut s = Sess::new();
    let a = s.mat(&[&[&d]]);
    let b = s.mat(&[&["1"]]);
    let c = s.go(OP_MAT_SOLVE, [a, b, NO_VALUE]);
    // the true answer 1/D has the denominator p1 p2 p3: proved since identities are checked exactly
    assert_eq!(s.verdict(c), V_PASS, "the unique solution 1/D");
    let none = s.cell(&SOLVE_NONE.to_string());
    assert_eq!(check_call(OP_MAT_SOLVE, s.cl.args[c], NO_VALUE, [none, NO_VALUE, NO_VALUE, NO_VALUE], ERR_NONE, &s.ar), V_WRONG);
    // a system that really has no solution, with entries that vanish mod every fixed prime
    let a2 = s.mat(&[&[&d, &d], &[&d, &d]]);
    let b2 = s.mat(&[&["1"], &["2"]]);
    let c2 = s.go(OP_MAT_SOLVE, [a2, b2, NO_VALUE]);
    assert_eq!(s.cl.status[c2], ERR_NONE);
    assert_eq!(s.cl.result[c2], NO_VALUE);
    assert_eq!(s.verdict(c2), V_PASS);
}

#[test]
fn forged_rank_and_determinant_off_by_a_multiple_of_the_three_primes_are_rejected() {
    let d = d3();
    let mut s = Sess::new();
    let a = s.mat(&[&[&d]]);
    let r = s.go(OP_RANK, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.verdict(r), V_PASS);
    let zero = s.cell("0");
    assert_eq!(check_call(OP_RANK, s.cl.args[r], zero, s.cl.aux[r], ERR_NONE, &s.ar), V_WRONG, "rank 0 for [[p1 p2 p3]]");
    let dt = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.verdict(dt), V_PASS);
    assert_eq!(check_call(OP_DET, s.cl.args[dt], zero, s.cl.aux[dt], ERR_NONE, &s.ar), V_WRONG, "det 0 for [[p1 p2 p3]]");
    // det [[2,0],[0,3]] = 6; 6 + p1 p2 p3 agrees with it mod all three fixed primes
    let m = s.mat(&[&["2", "0"], &["0", "3"]]);
    let good = s.go(OP_DET, [m, NO_VALUE, NO_VALUE]);
    assert_eq!(s.verdict(good), V_PASS);
    let off: u128 = d.parse::<u128>().unwrap() + 6;
    let forged = s.cell(&off.to_string());
    assert_eq!(check_call(OP_DET, s.cl.args[good], forged, s.cl.aux[good], ERR_NONE, &s.ar), V_WRONG);
    // the same for a refused inverse: [[p1 p2 p3]] is not singular
    let inv = s.go(OP_INV, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.verdict(inv), V_PASS, "the inverse 1/D, checked exactly");
    let singular = check_call(OP_INV, s.cl.args[inv], NO_VALUE, [NO_VALUE; 4], ERR_DIV_BY_ZERO, &s.ar);
    assert_eq!(singular, V_WRONG, "a refused inverse of a non-singular matrix");
}

#[test]
fn rational_determinant_is_exact_too() {
    let d = d3();
    let mut s = Sess::new();
    let frac = format!("1/{d}");
    let m = s.mat(&[&[&frac, "0"], &["0", "3"]]);
    let c = s.go(OP_DET, [m, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_NONE);
    assert_eq!(s.verdict(c), V_PASS);
    // 3/D is the true value; (3 + D)/D agrees mod the three primes' numerators but is another number
    let wrong = s.cell(&format!("{}/{d}", d.parse::<u128>().unwrap() + 3));
    assert_eq!(check_call(OP_DET, s.cl.args[c], wrong, s.cl.aux[c], ERR_NONE, &s.ar), V_WRONG);
}

// ------------------------------------------------------------------ 3: no fixed prime is live

#[test]
fn denominators_no_fixed_prime_can_judge_are_checked_exactly() {
    // every cell has the denominator p1 p2 p3, so every one of the three fixed primes divides it
    let d = d3();
    let frac = format!("1/{d}");
    let mut s = Sess::new();
    let a = s.mat(&[&[&frac]]);
    let b = s.mat(&[&[&frac]]);
    let sum = s.go(OP_MAT_ADD, [a, b, NO_VALUE]);
    assert_eq!(s.cl.status[sum], ERR_NONE);
    assert_eq!(s.verdict(sum), V_PASS);
    let prod = s.go(OP_MAT_MUL, [a, b, NO_VALUE]);
    assert_eq!(s.verdict(prod), V_PASS);
    let inv = s.go(OP_INV, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[inv], ERR_NONE);
    assert_eq!(s.verdict(inv), V_PASS);
    // a forged sum is wrong, of the right shape or not
    let forged = s.mat(&[&["7"]]);
    assert_eq!(check_call(OP_MAT_ADD, s.cl.args[sum], forged, s.cl.aux[sum], ERR_NONE, &s.ar), V_WRONG);
    let tall = s.mat(&[&["7"], &["7"]]);
    assert_eq!(check_call(OP_MAT_ADD, s.cl.args[sum], tall, s.cl.aux[sum], ERR_NONE, &s.ar), V_WRONG);
    assert_eq!(check_trace(&s.ar, &s.tr, &s.cl), V_PASS);
    let det = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.verdict(det), V_PASS);
}

// ------------------------------------------------------------------ 4: the elimination rows

/// A copy of a run without the rows of `kinds`, nor any row below one (parents and the calls table
/// renumbered).
fn drop_rows(tr: &Trace, cl: &Calls, kinds: &[u16]) -> (Trace, Calls) {
    let n = tr.kind.len();
    let mut keep = vec![true; n];
    let mut before = vec![0u32; n + 1];
    let mut newid = vec![NO_PARENT; n];
    let mut out = trace_new();
    for i in 0..n {
        let p = tr.parent[i];
        keep[i] = !(kinds.contains(&tr.kind[i]) || (p != NO_PARENT && !keep[p as usize]));
        before[i + 1] = before[i] + keep[i] as u32;
        if keep[i] {
            newid[i] = out.kind.len() as u32;
            out.parent.push(if p == NO_PARENT { NO_PARENT } else { newid[p as usize] });
            out.kind.push(tr.kind[i]);
            out.ins.push(tr.ins[i]);
            out.outs.push(tr.outs[i]);
            out.pos.push(tr.pos[i]);
        }
    }
    let mut c2 = cl.clone();
    for ci in 0..cl.opcode.len() {
        let (f, e) = (cl.first_step[ci] as usize, (cl.first_step[ci] + cl.step_count[ci]) as usize);
        c2.first_step[ci] = before[f];
        c2.step_count[ci] = before[e] - before[f];
    }
    (out, c2)
}

const G: [&[&str]; 3] = [&["1048", "94", "124"], &["94", "27", "7"], &["124", "7", "40"]];
const S: [&[&str]; 3] = [&["44", "36", "20"], &["1", "1", "7"], &["1", "12", "1"]];
const SING: [&[&str]; 3] = [&["1", "2", "3"], &["2", "4", "6"], &["1", "0", "1"]];

fn sessions() -> Vec<(&'static str, Sess)> {
    let mut v = Vec::new();
    for (name, op) in [("RANK", OP_RANK), ("DET", OP_DET), ("INV", OP_INV), ("RREF", OP_RREF)] {
        let mut s = Sess::new();
        let g = s.mat(&G);
        s.go(op, [g, NO_VALUE, NO_VALUE]);
        v.push((name, s));
    }
    let mut s = Sess::new();
    let (g, sm) = (s.mat(&G), s.mat(&S));
    s.go(OP_MAT_SOLVE, [g, sm, NO_VALUE]);
    v.push(("SOLVE", s));
    let mut s = Sess::new();
    let m = s.mat(&SING);
    s.go(OP_DET, [m, NO_VALUE, NO_VALUE]);
    v.push(("DET singular", s));
    v
}

#[test]
fn a_matrix_call_without_its_elimination_rows_is_rejected() {
    for (name, s) in sessions() {
        assert_eq!(check_trace(&s.ar, &s.tr, &s.cl), V_PASS, "{name}: as recorded");
        let (t2, c2) = drop_rows(&s.tr, &s.cl, &[K_PIVOT]);
        assert_eq!(check_trace(&s.ar, &t2, &c2), V_WRONG, "{name}: pivot rows removed");
        let (t3, c3) = drop_rows(&s.tr, &s.cl, &[K_PIVOT, K_BAREISS_UPDATE, K_ROW_SWAP, K_RREF_SCALE]);
        assert_eq!(check_trace(&s.ar, &t3, &c3), V_WRONG, "{name}: every elimination row removed");
        // the answer itself is still right: only the trace-level check sees the missing rows
        assert_eq!(check_call(c3.opcode[0], c3.args[0], c3.result[0], c3.aux[0], c3.status[0], &s.ar), V_PASS, "{name}");
    }
}

#[test]
fn a_pivot_chain_or_update_link_that_does_not_hold_is_rejected() {
    // an update that names another divisor than the previous pivot
    let (_, mut s) = sessions().remove(2);
    let upd: Vec<usize> = (0..s.tr.kind.len()).filter(|&i| s.tr.kind[i] == K_BAREISS_UPDATE).collect();
    let later = upd[upd.len() - 1];
    let original = s.tr.ins[later][1];
    let two = s.cell("2");
    s.tr.ins[later][1] = two;
    assert_eq!(check_trace(&s.ar, &s.tr, &s.cl), V_WRONG);
    s.tr.ins[later][1] = original;
    assert_eq!(check_trace(&s.ar, &s.tr, &s.cl), V_PASS);
    // a pivot whose "previous pivot" is not the pivot before it
    let piv: Vec<usize> = (0..s.tr.kind.len()).filter(|&i| s.tr.kind[i] == K_PIVOT).collect();
    let seven = s.cell("7");
    s.tr.outs[piv[1]][1] = seven;
    assert_eq!(check_trace(&s.ar, &s.tr, &s.cl), V_WRONG);
}

// ------------------------------------------------------------------ 5: the effective dense limit

/// A dense n x n matrix of random integers in lo..=hi (splitmix64 from seed 1), its INV, the step count.
fn dense_inverse(n: usize, lo: u64, hi: u64) -> (Sess, usize) {
    let mut st = 1u64;
    let mut s = Sess::new();
    let cells: Vec<u32> = (0..n * n).map(|_| push_i128(&mut s.ar, (lo + splitmix64(&mut st) % (hi - lo + 1)) as i128)).collect();
    let m = push_mat(&mut s.ar, n as u32, n as u32, &cells);
    let c = s.go(OP_INV, [m, NO_VALUE, NO_VALUE]);
    (s, c)
}

#[test]
fn dense_inverse_fits_the_step_cap_up_to_16_with_one_digit_entries_and_8_with_four_digit_entries() {
    // measured (release, seed 1): the largest n whose INV fits 4,000,000 steps is 16 for entries 1..=9
    // (3,290,431 steps) and 8 for entries 1000..=9999 (2,713,450); one more is refused as too large. The
    // cap, not MAT_MAX_DIM = 32, is the limit on dense matrices.
    for (n, lo, hi) in [(16usize, 1u64, 9u64), (8, 1000, 9999)] {
        let (s, c) = dense_inverse(n, lo, hi);
        assert_eq!(s.cl.status[c], ERR_NONE, "n = {n}, entries {lo}..={hi}");
        assert!(s.tr.kind.len() < DEFAULT_LIMITS.max_steps as usize);
        assert_eq!(s.verdict(c), V_PASS);
        assert_eq!(check_trace(&s.ar, &s.tr, &s.cl), V_PASS);
        let (s2, c2) = dense_inverse(n + 1, lo, hi);
        // A step-cap stop has its own status (ERR_STEP_CAP; it was once reported as ERR_TOO_LARGE)
        assert_eq!(s2.cl.status[c2], ERR_STEP_CAP, "n = {}, entries {lo}..={hi}", n + 1);
        assert_eq!(s2.verdict(c2), V_ERROR_UNCHECKED);
    }
}

#[test]
fn unique_outcome_code_is_an_integer_value() {
    // the SOLVE code pinned beside the others: SOLVE_UNIQUE is 0
    let mut s = Sess::new();
    let (g, sm) = (s.mat(&G), s.mat(&S));
    let c = s.go(OP_MAT_SOLVE, [g, sm, NO_VALUE]);
    assert_eq!(to_i128(&s.ar, s.cl.aux[c][0]), Some(SOLVE_UNIQUE as i128));
}
