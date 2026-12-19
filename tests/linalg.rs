//! Linear algebra over Q (the matrix opcodes) and `OP_RAT_CMP`, an addition beyond what a caller asked for.
//!
//! Conventions these tests pin:
//! - a matrix is an arena value (`KIND_MAT`): rows, cols and row-major cell indices into the arena;
//! - every matrix op is `call(OP_..., [args],...)` and its result is the result value's index;
//! - a result cell whose denominator is 1 is stored as an integer, as `APPLY` demotes one;
//! - `INV`, `RREF`, `MAT_SOLVE` run fraction-free Bareiss on the integer input: every intermediate is
//! an integer, every division inside is exact (a traced `DIVMOD` with remainder 0), and the
//! rational answer comes from one reduction at the end; no rational opcode runs under a Bareiss
//! update row;
//! - `MAT_SOLVE`'s outcome code is an integer in `aux[0]`; `unique` has the solution as `result`,
//! `infinite` has a particular solution (free variables 0) and `aux[1]` a null-space basis,
//! `none` has `result == NO_VALUE` and success status;
//! - the checker re-verifies matrix results by the product computed from the arena alone (`A·X == B`,
//! `A·A⁻¹ == I`, row space for `RREF`), so it never reads a nested GCD row. `check_trace` skips
//! nested GCD rows (their cofactor and Bezout aux is not kept in the trace) and says so.
//!
//! Reference values were computed outside the crate with exact rationals (Python `fractions`) and are
//! pinned here as text.

use riftmaths::check::*;
use riftmaths::engine::{call, Limits, DEFAULT_LIMITS};
use riftmaths::gen::{generate_matrix, MAT_FAMILIES};
use riftmaths::matrix::{MAT_MAX_DIM, SOLVE_INFINITE, SOLVE_NONE, SOLVE_UNIQUE};
use riftmaths::render::{render_full, render_summary};
use riftmaths::run::{solve_matrix_problem, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

// ------------------------------------------------------------------ helpers

/// One arena, one trace and one calls table, shared across the calls of a test.
struct Sess {
    ar: Arena,
    tr: Trace,
    cl: Calls,
}

/// A matrix row from literal texts ("n" or "n/d").
fn row(x: &[&str]) -> Vec<String> {
    x.iter().map(|s| s.to_string()).collect()
}

impl Sess {
    fn new() -> Self {
        Sess { ar: arena_new(), tr: trace_new(), cl: calls_new() }
    }

    fn cell(&mut self, s: &str) -> u32 {
        push_text(&mut self.ar, s).unwrap_or_else(|| panic!("literal {s}"))
    }

    /// A matrix from rows of texts; an empty slice is the 0 x 0 matrix.
    fn mat(&mut self, rows: &[Vec<String>]) -> u32 {
        let r = rows.len() as u32;
        let c = rows.first().map_or(0, |x| x.len()) as u32;
        let mut cells = Vec::new();
        for x in rows {
            for s in x {
                cells.push(self.cell(s));
            }
        }
        push_mat(&mut self.ar, r, c, &cells)
    }

    /// One call under the default limits; returns its call ID.
    fn go(&mut self, op: u16, args: [u32; 3]) -> usize {
        call(op, args, &mut self.ar, &mut self.tr, &mut self.cl, &DEFAULT_LIMITS) as usize
    }

    /// One call that must succeed; returns its result index.
    fn ok(&mut self, op: u16, args: [u32; 3]) -> u32 {
        let c = self.go(op, args);
        assert_eq!(self.cl.status[c], ERR_NONE, "{} status", tool_name(op));
        self.cl.result[c]
    }

    fn text(&self, v: u32) -> String {
        value_text(&self.ar, v)
    }

    /// The text of a call's result; only for calls that succeeded with a result.
    fn result_text(&self, c: usize) -> String {
        self.text(self.cl.result[c])
    }

    fn verdict(&self, c: usize) -> u8 {
        check_call(self.cl.opcode[c], self.cl.args[c], self.cl.result[c], self.cl.aux[c], self.cl.status[c], &self.ar)
    }

    /// An integer aux slot (for example SOLVE's outcome code or RREF's rank).
    fn aux_int(&self, c: usize, slot: usize) -> i128 {
        to_i128(&self.ar, self.cl.aux[c][slot]).expect("integer aux")
    }

    /// The integer value of a scalar result (RANK, RAT_CMP).
    fn result_int(&self, c: usize) -> i128 {
        to_i128(&self.ar, self.cl.result[c]).expect("integer result")
    }

    /// Replaces one cell of a matrix value, leaving the original untouched.
    fn with_cell(&mut self, m: u32, k: usize, text: &str) -> u32 {
        let (r, c) = mat_dims(&self.ar, m);
        let mut cells = mat_cells(&self.ar, m).to_vec();
        cells[k] = self.cell(text);
        push_mat(&mut self.ar, r, c, &cells)
    }
}

/// The trace-level checker over everything recorded in the run.
fn trace_verdict(s: &Sess) -> u8 {
    check_trace(&s.ar, &s.tr, &s.cl)
}

/// Nested CALL rows (parent is another row) for `op`.
fn nested_calls(tr: &Trace, op: u16) -> Vec<usize> {
    (0..tr.kind.len()).filter(|&i| tr.kind[i] == K_CALL && tr.ins[i][0] == op as u32 && tr.parent[i] != NO_PARENT).collect()
}

/// Every Bareiss update of a run: each entry is an integer, each division under an update is
/// exact (remainder 0), and no rational opcode runs under an update row.
fn assert_bareiss_exact(s: &Sess, what: &str) {
    let updates: Vec<usize> = (0..s.tr.kind.len()).filter(|&i| s.tr.kind[i] == K_BAREISS_UPDATE).collect();
    assert!(!updates.is_empty(), "{what}: an integer elimination has Bareiss updates");
    for &i in &updates {
        let entry = s.tr.outs[i][0];
        assert_eq!(s.ar.kind[entry as usize], KIND_INT, "{what}: update {i} is an integer");
    }
    let children: Vec<usize> = (0..s.tr.kind.len())
        .filter(|&i| s.tr.kind[i] == K_CALL && updates.contains(&(s.tr.parent[i] as usize)))
        .collect();
    for &i in &children {
        let op = s.tr.ins[i][0] as u16;
        assert!(
            matches!(op, OP_MUL | OP_SUB | OP_ADD | OP_DIVMOD),
            "{what}: an update uses only integer opcodes, found {}",
            tool_name(op)
        );
        if op == OP_DIVMOD {
            assert_eq!(sign_of(&s.ar, s.tr.outs[i][1]), 0, "{what}: the division under an update is exact");
        }
    }
    assert!(!children.is_empty(), "{what}: updates have traced arithmetic under them");
}

/// Text of a result: a matrix's cells in row-major order, or the one scalar.
fn answer_cells(ar: &Arena, res: u32) -> Vec<String> {
    if ar.kind[res as usize] == KIND_MAT {
        mat_cells(ar, res).iter().map(|&c| value_text(ar, c)).collect()
    } else {
        vec![value_text(ar, res)]
    }
}

fn g_matrix(s: &mut Sess) -> u32 {
    s.mat(&[row(&["1048", "94", "124"]), row(&["94", "27", "7"]), row(&["124", "7", "40"])])
}

fn s_matrix(s: &mut Sess) -> u32 {
    s.mat(&[row(&["44", "36", "20"]), row(&["1", "1", "7"]), row(&["1", "12", "1"])])
}

/// The 10 x 3 toy state matrix X.
fn x_rows() -> Vec<Vec<String>> {
    let x: [[&str; 3]; 10] = [
        ["12", "0", "0"],
        ["10", "0", "1"],
        ["14", "1", "0"],
        ["8", "0", "0"],
        ["6", "0", "3"],
        ["12", "0", "2"],
        ["10", "1", "3"],
        ["8", "0", "4"],
        ["10", "3", "0"],
        ["10", "4", "1"],
    ];
    x.iter().map(|r| row(r)).collect()
}

/// The one-hot target Y (10 x 3) for classes [0,0,0,0,1,1,1,1,2,2].
fn y_rows() -> Vec<Vec<String>> {
    let cls = [0usize, 0, 0, 0, 1, 1, 1, 1, 2, 2];
    cls.iter()
        .map(|&c| (0..3).map(|w| if w == c { "1".to_string() } else { "0".to_string() }).collect())
        .collect()
}

/// X with a constant 1 appended to every row (the bias feature), 10 x 4.
fn x4_rows() -> Vec<Vec<String>> {
    x_rows()
        .into_iter()
        .map(|mut r| {
            r.push("1".to_string());
            r
        })
        .collect()
}

const G_INV: &str = "[[1031/475080,-241/39590,-269/47508],[-241/39590,1106/19795,36/3959],[-269/47508,36/3959,973/23754]]";
const W3: &str = "[[19891/237540,81/19795,-1157/237540],[-4016/19795,-1072/19795,5512/19795],[-4729/23754,1175/3959,-205/23754]]";
const G4: &str = "[[1048,94,124,100],[94,27,7,9],[124,7,40,14],[100,9,14,10]]";
const S4: &str = "[[44,36,20],[1,1,7],[1,12,1],[4,4,2]]";
const W4: &str = "[[135/15692,443/15692,-289/7846],[-872/3923,-188/3923,1060/3923],[-2195/7846,1266/3923,-337/7846],[3553/3923,-2283/7846,3023/7846]]";
const READ4: &str = "[[3067/15692,17271/15692,-2323/7846]]";
const M4: [[&str; 4]; 4] = [["2", "1", "3", "0"], ["4", "3", "1", "2"], ["1", "0", "2", "5"], ["0", "1", "1", "3"]];

fn m4(s: &mut Sess) -> u32 {
    let rows: Vec<Vec<String>> = M4.iter().map(|r| row(r)).collect();
    s.mat(&rows)
}

/// The 6 x 6 integer stress matrix: entries 1..=1084, nonsingular, det -28146550520000000.
fn six_by_six_rows() -> Vec<Vec<String>> {
    (0..6u64)
        .map(|i| {
            (0..6u64)
                .map(|j| (((i * i + 1) * (j + 3) * 211 + (i + 2) * (j * j + 1) * 149 + 7 * i * j + i + 2 * j) % 1100 + 1).to_string())
                .collect()
        })
        .collect()
}

// ------------------------------------------------------------------ hand cases: determinant, inverse, rank, RREF

#[test]
fn det_2x2_hand_case() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "2"]), row(&["3", "4"])]);
    let c = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_NONE);
    assert_eq!(s.result_text(c), "-2");
    assert_eq!(s.verdict(c), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn inverse_2x2_hand_case() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "2"]), row(&["3", "4"])]);
    let c = s.go(OP_INV, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_NONE);
    assert_eq!(s.result_text(c), "[[-2,1],[3/2,-1/2]]");
    assert_eq!(s.verdict(c), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn three_by_three_hand_case_det_inverse_rank_rref() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["2", "1", "1"]), row(&["1", "3", "2"]), row(&["1", "0", "0"])]);
    let d = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(d), "-1");
    assert_eq!(s.verdict(d), V_PASS);
    let i = s.go(OP_INV, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(i), "[[0,0,1],[-2,1,3],[3,-1,-5]]");
    assert_eq!(s.verdict(i), V_PASS);
    let r = s.go(OP_RANK, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_int(r), 3);
    assert_eq!(s.verdict(r), V_PASS);
    let e = s.go(OP_RREF, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(e), "[[1,0,0],[0,1,0],[0,0,1]]");
    assert_eq!(s.aux_int(e, 0), 3, "RREF aux[0] is the rank");
    assert_eq!(s.verdict(e), V_PASS);
    assert_bareiss_exact(&s, "3x3 hand case");
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn singular_2x2_det_rank_rref_and_refused_inverse() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "2"]), row(&["2", "4"])]);
    let d = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(d), "0");
    assert_eq!(s.verdict(d), V_PASS);
    let r = s.go(OP_RANK, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_int(r), 1);
    assert_eq!(s.verdict(r), V_PASS);
    let e = s.go(OP_RREF, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(e), "[[1,2],[0,0]]");
    assert_eq!(s.aux_int(e, 0), 1);
    assert_eq!(s.verdict(e), V_PASS);
    let i = s.go(OP_INV, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[i], ERR_DIV_BY_ZERO, "a singular inverse is refused as a zero pivot");
    assert_eq!(s.verdict(i), V_ERROR_CONFIRMED);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn rectangular_2x3_rank_rref_transpose_and_shape_refusals() {
    let mut s = Sess::new();
    let r = s.mat(&[row(&["1", "2", "3"]), row(&["4", "5", "6"])]);
    let rk = s.go(OP_RANK, [r, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_int(rk), 2);
    assert_eq!(s.verdict(rk), V_PASS);
    let e = s.go(OP_RREF, [r, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(e), "[[1,0,-1],[0,1,2]]");
    assert_eq!(s.verdict(e), V_PASS);
    let t = s.go(OP_MAT_TRANSPOSE, [r, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(t), "[[1,4],[2,5],[3,6]]");
    assert_eq!(s.verdict(t), V_PASS);
    let rt = s.cl.result[t];
    let p = s.go(OP_MAT_MUL, [r, rt, NO_VALUE]);
    assert_eq!(s.result_text(p), "[[14,32],[32,77]]");
    assert_eq!(s.verdict(p), V_PASS);
    // 2x3 times 2x3 has no product
    let bad = s.go(OP_MAT_MUL, [r, r, NO_VALUE]);
    assert_eq!(s.cl.status[bad], ERR_BAD_ARG);
    assert_eq!(s.verdict(bad), V_ERROR_CONFIRMED);
    // determinant and inverse need a square matrix
    let d = s.go(OP_DET, [r, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[d], ERR_BAD_ARG);
    let i = s.go(OP_INV, [r, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[i], ERR_BAD_ARG);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn zero_3x3_has_rank_zero_det_zero_and_no_inverse() {
    let mut s = Sess::new();
    let z = s.mat(&[row(&["0", "0", "0"]), row(&["0", "0", "0"]), row(&["0", "0", "0"])]);
    let rk = s.go(OP_RANK, [z, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_int(rk), 0);
    assert_eq!(s.verdict(rk), V_PASS);
    let d = s.go(OP_DET, [z, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(d), "0");
    assert_eq!(s.verdict(d), V_PASS);
    let e = s.go(OP_RREF, [z, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(e), "[[0,0,0],[0,0,0],[0,0,0]]");
    assert_eq!(s.aux_int(e, 0), 0);
    assert_eq!(s.verdict(e), V_PASS);
    let i = s.go(OP_INV, [z, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[i], ERR_DIV_BY_ZERO);
    assert_eq!(s.verdict(i), V_ERROR_CONFIRMED);
}

#[test]
fn identity_3x3_and_6x6_many() {
    let mut s = Sess::new();
    let i3 = s.mat(&[row(&["1", "0", "0"]), row(&["0", "1", "0"]), row(&["0", "0", "1"])]);
    let inv = s.go(OP_INV, [i3, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(inv), "[[1,0,0],[0,1,0],[0,0,1]]");
    assert_eq!(s.verdict(inv), V_PASS);
    let d = s.go(OP_DET, [i3, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(d), "1");
    let a3 = s.mat(&[row(&["2", "1", "1"]), row(&["1", "3", "2"]), row(&["1", "0", "0"])]);
    let p = s.go(OP_MAT_MUL, [i3, a3, NO_VALUE]);
    assert_eq!(s.result_text(p), "[[2,1,1],[1,3,2],[1,0,0]]");
    // six by six identity: the largest size the generator draws
    let rows6: Vec<Vec<String>> = (0..6).map(|i| (0..6).map(|j| if i == j { "1".to_string() } else { "0".to_string() }).collect()).collect();
    let i6 = s.mat(&rows6);
    let d6 = s.go(OP_DET, [i6, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(d6), "1");
    let k6 = s.go(OP_RANK, [i6, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_int(k6), 6);
    assert_eq!(s.verdict(k6), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn one_by_one_and_empty_matrices() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["5"])]);
    let i = s.go(OP_INV, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(i), "[[1/5]]");
    assert_eq!(s.verdict(i), V_PASS);
    let d = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(d), "5");
    let z = s.mat(&[row(&["0"])]);
    let zi = s.go(OP_INV, [z, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[zi], ERR_DIV_BY_ZERO);
    // the empty matrix: the convention pinned here is det = 1 (empty product), rank 0, inverse 0 x 0
    let e = s.mat(&[]);
    let de = s.go(OP_DET, [e, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[de], ERR_NONE);
    assert_eq!(s.result_text(de), "1");
    let re = s.go(OP_RANK, [e, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_int(re), 0);
    let ie = s.go(OP_INV, [e, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(ie), "[]");
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn add_and_mul_hand_cases() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "2"]), row(&["3", "4"])]);
    let b = s.mat(&[row(&["0", "-1"]), row(&["1", "1/2"])]);
    let sum = s.go(OP_MAT_ADD, [a, b, NO_VALUE]);
    assert_eq!(s.result_text(sum), "[[1,1],[4,9/2]]");
    assert_eq!(s.verdict(sum), V_PASS);
    let prod = s.go(OP_MAT_MUL, [a, b, NO_VALUE]);
    assert_eq!(s.result_text(prod), "[[2,0],[4,-1]]");
    assert_eq!(s.verdict(prod), V_PASS);
    let short = s.mat(&[row(&["1", "2"])]);
    let bad = s.go(OP_MAT_ADD, [a, short, NO_VALUE]);
    assert_eq!(s.cl.status[bad], ERR_BAD_ARG, "addition needs equal shapes");
    assert_eq!(s.verdict(bad), V_ERROR_CONFIRMED);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn rational_input_rref_clears_denominators_and_reaches_identity() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1/2", "1/3"]), row(&["1", "1"])]);
    let e = s.go(OP_RREF, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[e], ERR_NONE);
    assert_eq!(s.result_text(e), "[[1,0],[0,1]]");
    assert_eq!(s.aux_int(e, 0), 2);
    assert_eq!(s.verdict(e), V_PASS);
    let d = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(d), "1/6");
    assert_eq!(s.verdict(d), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn determinant_changes_sign_under_a_row_swap() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["2", "1", "1"]), row(&["1", "3", "2"]), row(&["1", "0", "0"])]);
    // rows 0 and 2 swapped: one transposition of rows
    let b = s.mat(&[row(&["1", "0", "0"]), row(&["1", "3", "2"]), row(&["2", "1", "1"])]);
    let da = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    let db = s.go(OP_DET, [b, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(da), "-1");
    assert_eq!(s.result_text(db), "1");
    assert_eq!(s.verdict(db), V_PASS);
}

#[test]
fn row_swap_and_pivot_are_trace_steps() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["0", "1"]), row(&["1", "0"])]);
    let e = s.go(OP_RREF, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(e), "[[1,0],[0,1]]");
    assert!(s.tr.kind.iter().any(|&k| k == K_ROW_SWAP), "a zero pivot forces a traced row swap");
    assert_eq!(s.verdict(e), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);

    let mut g = Sess::new();
    let gm = g_matrix(&mut g);
    let ge = g.go(OP_RREF, [gm, NO_VALUE, NO_VALUE]);
    let pivots = g.tr.kind.iter().filter(|&&k| k == K_PIVOT).count();
    assert_eq!(pivots as i128, g.aux_int(ge, 0), "one traced pivot per rank");
}

// ------------------------------------------------------------------ Bareiss: the key property

#[test]
fn bareiss_entries_are_integers_and_every_division_is_exact_for_integer_input() {
    for which in 0..2 {
        let mut s = Sess::new();
        let a = if which == 0 { g_matrix(&mut s) } else { m4(&mut s) };
        let c = s.go(OP_RREF, [a, NO_VALUE, NO_VALUE]);
        assert_eq!(s.cl.status[c], ERR_NONE);
        assert_bareiss_exact(&s, if which == 0 { "RREF of G" } else { "RREF of the 4x4" });
        assert_eq!(trace_verdict(&s), V_PASS);
    }
}

#[test]
fn inverse_and_solve_use_bareiss_with_integer_intermediates() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let inv = s.go(OP_INV, [g, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[inv], ERR_NONE);
    assert_bareiss_exact(&s, "INV of G");
    let mut t = Sess::new();
    let g2 = g_matrix(&mut t);
    let sm = s_matrix(&mut t);
    let sol = t.go(OP_MAT_SOLVE, [g2, sm, NO_VALUE]);
    assert_eq!(t.cl.status[sol], ERR_NONE);
    assert_bareiss_exact(&t, "SOLVE of G S");
}

#[test]
fn six_by_six_integer_matrix_up_to_1084_stays_inside_the_caps() {
    let mut s = Sess::new();
    let rows = six_by_six_rows();
    let a = s.mat(&rows);
    let inv = s.go(OP_INV, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[inv], ERR_NONE, "a 6x6 with entries up to 1084 is inside max_digits and max_steps");
    assert!(s.tr.kind.len() < DEFAULT_LIMITS.max_steps as usize, "the trace stays under the step cap");
    assert_eq!(s.verdict(inv), V_PASS);
    assert_bareiss_exact(&s, "INV of the 6x6");
    let d = s.go(OP_DET, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[d], ERR_NONE);
    assert_eq!(s.result_text(d), "-28146550520000000");
    assert_eq!(s.verdict(d), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);
}

// ------------------------------------------------------------------ a caller's case

#[test]
fn normal_equations_solve_g_w_equals_s_pinned_exactly() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let sm = s_matrix(&mut s);
    let c = s.go(OP_MAT_SOLVE, [g, sm, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_NONE, "3x3 solve inside the caps");
    assert_eq!(s.aux_int(c, 0), SOLVE_UNIQUE as i128);
    assert_eq!(s.result_text(c), W3);
    assert_eq!(s.verdict(c), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn normal_equations_g_times_w_is_s_by_traced_multiply() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let sm = s_matrix(&mut s);
    let w = s.ok(OP_MAT_SOLVE, [g, sm, NO_VALUE]);
    let p = s.go(OP_MAT_MUL, [g, w, NO_VALUE]);
    assert_eq!(s.result_text(p), "[[44,36,20],[1,1,7],[1,12,1]]");
    assert_eq!(s.verdict(p), V_PASS);
}

#[test]
fn normal_equations_inverse_and_determinant_of_g() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let inv = s.go(OP_INV, [g, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(inv), G_INV);
    assert_eq!(s.verdict(inv), V_PASS);
    let gi = s.cl.result[inv];
    let id = s.go(OP_MAT_MUL, [g, gi, NO_VALUE]);
    assert_eq!(s.result_text(id), "[[1,0,0],[0,1,0],[0,0,1]]");
    let d = s.go(OP_DET, [g, NO_VALUE, NO_VALUE]);
    assert_eq!(s.result_text(d), "475080");
    assert_eq!(s.verdict(d), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn normal_equations_gram_matrix_and_cross_moment_from_x_by_transpose_and_mul() {
    let mut s = Sess::new();
    let x = s.mat(&x_rows());
    let xt = s.ok(OP_MAT_TRANSPOSE, [x, NO_VALUE, NO_VALUE]);
    let g = s.go(OP_MAT_MUL, [xt, x, NO_VALUE]);
    assert_eq!(s.result_text(g), "[[1048,94,124],[94,27,7],[124,7,40]]");
    assert_eq!(s.verdict(g), V_PASS);
    let y = s.mat(&y_rows());
    let sm = s.go(OP_MAT_MUL, [xt, y, NO_VALUE]);
    assert_eq!(s.result_text(sm), "[[44,36,20],[1,1,7],[1,12,1]]");
    assert_eq!(s.verdict(sm), V_PASS);
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn normal_equations_bias_variant_four_by_four_solve_and_unit_read_sum() {
    let mut s = Sess::new();
    let x4 = s.mat(&x4_rows());
    let x4t = s.ok(OP_MAT_TRANSPOSE, [x4, NO_VALUE, NO_VALUE]);
    let g4 = s.go(OP_MAT_MUL, [x4t, x4, NO_VALUE]);
    assert_eq!(s.result_text(g4), G4);
    let y = s.mat(&y_rows());
    let s4 = s.go(OP_MAT_MUL, [x4t, y, NO_VALUE]);
    assert_eq!(s.result_text(s4), S4);
    let (gm, sm4) = (s.cl.result[g4], s.cl.result[s4]);
    let w4 = s.go(OP_MAT_SOLVE, [gm, sm4, NO_VALUE]);
    assert_eq!(s.cl.status[w4], ERR_NONE, "4x4 solve inside the caps");
    assert_eq!(s.aux_int(w4, 0), SOLVE_UNIQUE as i128);
    assert_eq!(s.result_text(w4), W4);
    assert_eq!(s.verdict(w4), V_PASS);
    assert_bareiss_exact(&s, "4x4 bias solve");
    // the query (15, 0, 3, 1) read, then its three scores summed by a product with a column of ones
    let q = s.mat(&[row(&["15", "0", "3", "1"])]);
    let w4m = s.cl.result[w4];
    let rd = s.go(OP_MAT_MUL, [q, w4m, NO_VALUE]);
    assert_eq!(s.result_text(rd), READ4);
    let ones = s.mat(&[row(&["1"]), row(&["1"]), row(&["1"])]);
    let rdm = s.cl.result[rd];
    let total = s.go(OP_MAT_MUL, [rdm, ones, NO_VALUE]);
    assert_eq!(s.result_text(total), "[[1]]", "the bias makes the read sum to exactly 1");
    assert_eq!(trace_verdict(&s), V_PASS);
}

// ------------------------------------------------------------------ solve: the three outcomes

#[test]
fn solve_none_is_an_outcome_not_an_error() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "1"]), row(&["1", "1"])]);
    let b = s.mat(&[row(&["1"]), row(&["2"])]);
    let c = s.go(OP_MAT_SOLVE, [a, b, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_NONE);
    assert_eq!(s.cl.result[c], NO_VALUE, "no solution has no result matrix");
    assert_eq!(s.aux_int(c, 0), SOLVE_NONE as i128);
    assert_eq!(s.verdict(c), V_PASS, "the checker confirms the system is inconsistent");
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn solve_infinite_gives_particular_solution_and_null_basis_and_the_family_satisfies_ax_b() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "1"]), row(&["2", "2"])]);
    let b = s.mat(&[row(&["3"]), row(&["6"])]);
    let c = s.go(OP_MAT_SOLVE, [a, b, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_NONE);
    assert_eq!(s.aux_int(c, 0), SOLVE_INFINITE as i128);
    assert_eq!(s.result_text(c), "[[3],[0]]", "particular solution, free variable 0");
    assert_eq!(s.text(s.cl.aux[c][1]), "[[-1],[1]]", "null-space basis, one free variable");
    assert_eq!(s.verdict(c), V_PASS);
    // every member of the family X0 + t N solves the system
    for t in [-2i64, -1, 0, 1, 2, 7] {
        let xt = s.mat(&[vec![(3 - t).to_string()], vec![t.to_string()]]);
        let p = s.go(OP_MAT_MUL, [a, xt, NO_VALUE]);
        assert_eq!(s.result_text(p), "[[3],[6]]", "t = {t}");
    }
    assert_eq!(trace_verdict(&s), V_PASS);
}

#[test]
fn solve_overdetermined_rectangular_unique() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "0"]), row(&["0", "1"]), row(&["1", "1"])]);
    let b = s.mat(&[row(&["1"]), row(&["2"]), row(&["3"])]);
    let c = s.go(OP_MAT_SOLVE, [a, b, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_NONE);
    assert_eq!(s.aux_int(c, 0), SOLVE_UNIQUE as i128);
    assert_eq!(s.result_text(c), "[[1],[2]]");
    assert_eq!(s.verdict(c), V_PASS);
}

#[test]
fn solve_refuses_mismatched_rows() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "1"]), row(&["2", "2"])]);
    let b = s.mat(&[row(&["3"]), row(&["6"]), row(&["0"])]);
    let c = s.go(OP_MAT_SOLVE, [a, b, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_BAD_ARG);
    assert_eq!(s.verdict(c), V_ERROR_CONFIRMED);
}

// ------------------------------------------------------------------ the checker rejects planted wrong answers

#[test]
fn checker_rejects_planted_wrong_solution_cell() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let sm = s_matrix(&mut s);
    let c = s.go(OP_MAT_SOLVE, [g, sm, NO_VALUE]);
    assert_eq!(s.verdict(c), V_PASS);
    let planted = s.with_cell(s.cl.result[c], 0, "19892/237540");
    assert_eq!(check_call(OP_MAT_SOLVE, s.cl.args[c], planted, s.cl.aux[c], ERR_NONE, &s.ar), V_WRONG);
}

#[test]
fn checker_rejects_planted_wrong_inverse_det_and_rank() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "2"]), row(&["3", "4"])]);
    let i = s.go(OP_INV, [a, NO_VALUE, NO_VALUE]);
    let wrong_inv = s.with_cell(s.cl.result[i], 3, "1/2");
    assert_eq!(check_call(OP_INV, s.cl.args[i], wrong_inv, s.cl.aux[i], ERR_NONE, &s.ar), V_WRONG);

    let g = g_matrix(&mut s);
    let d = s.go(OP_DET, [g, NO_VALUE, NO_VALUE]);
    let planted_det = s.cell("475081");
    assert_eq!(check_call(OP_DET, s.cl.args[d], planted_det, s.cl.aux[d], ERR_NONE, &s.ar), V_WRONG);

    let sing = s.mat(&[row(&["1", "2"]), row(&["2", "4"])]);
    let r = s.go(OP_RANK, [sing, NO_VALUE, NO_VALUE]);
    let planted_rank = s.cell("2");
    assert_eq!(check_call(OP_RANK, s.cl.args[r], planted_rank, s.cl.aux[r], ERR_NONE, &s.ar), V_WRONG);
}

#[test]
fn checker_rejects_planted_non_reduced_and_wrong_rref() {
    let mut s = Sess::new();
    let r = s.mat(&[row(&["1", "2", "3"]), row(&["4", "5", "6"])]);
    let e = s.go(OP_RREF, [r, NO_VALUE, NO_VALUE]);
    assert_eq!(s.verdict(e), V_PASS);
    // [[1,2,3],[0,1,2]] has the same row space but is not reduced (a 2 sits above the pivot in column 2)
    let echelon = s.mat(&[row(&["1", "2", "3"]), row(&["0", "1", "2"])]);
    assert_eq!(check_call(OP_RREF, s.cl.args[e], echelon, s.cl.aux[e], ERR_NONE, &s.ar), V_WRONG);
    let one_off = s.with_cell(s.cl.result[e], 2, "-2");
    assert_eq!(check_call(OP_RREF, s.cl.args[e], one_off, s.cl.aux[e], ERR_NONE, &s.ar), V_WRONG);
}

#[test]
fn checker_rejects_planted_wrong_outcome_and_wrong_null_basis() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "1"]), row(&["2", "2"])]);
    let b = s.mat(&[row(&["3"]), row(&["6"])]);
    let c = s.go(OP_MAT_SOLVE, [a, b, NO_VALUE]);
    assert_eq!(s.verdict(c), V_PASS);
    // the consistent system called inconsistent
    let none_code = s.cell(&SOLVE_NONE.to_string());
    let as_none = [none_code, s.cl.aux[c][1], NO_VALUE, NO_VALUE];
    assert_eq!(check_call(OP_MAT_SOLVE, s.cl.args[c], s.cl.result[c], as_none, ERR_NONE, &s.ar), V_WRONG);
    // (1,0) is not in the kernel of [[1,1],[2,2]]
    let bad_null = s.mat(&[row(&["1"]), row(&["0"])]);
    let bad = [s.cl.aux[c][0], bad_null, NO_VALUE, NO_VALUE];
    assert_eq!(check_call(OP_MAT_SOLVE, s.cl.args[c], s.cl.result[c], bad, ERR_NONE, &s.ar), V_WRONG);
}

#[test]
fn checker_rejects_planted_wrong_product_and_transpose() {
    let mut s = Sess::new();
    let a = s.mat(&[row(&["1", "2"]), row(&["3", "4"])]);
    let b = s.mat(&[row(&["0", "-1"]), row(&["1", "1/2"])]);
    let p = s.go(OP_MAT_MUL, [a, b, NO_VALUE]);
    let wrong = s.with_cell(s.cl.result[p], 0, "3");
    assert_eq!(check_call(OP_MAT_MUL, s.cl.args[p], wrong, s.cl.aux[p], ERR_NONE, &s.ar), V_WRONG);
    // the transpose of [[1,2],[3,4]] is [[1,3],[2,4]]; cell 1 is 3, so 2 is wrong
    let t = s.go(OP_MAT_TRANSPOSE, [a, NO_VALUE, NO_VALUE]);
    assert_eq!(s.verdict(t), V_PASS);
    let tr = s.with_cell(s.cl.result[t], 1, "2");
    assert_eq!(check_call(OP_MAT_TRANSPOSE, s.cl.args[t], tr, s.cl.aux[t], ERR_NONE, &s.ar), V_WRONG);
}

#[test]
fn matrix_checks_read_the_arena_not_the_trace() {
    // A point a caller relies on: the product is re-derived from the arena alone. Clearing the whole
    // trace must leave every matrix verdict unchanged, and a planted wrong answer must still fail.
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let sm = s_matrix(&mut s);
    let w = s.go(OP_MAT_SOLVE, [g, sm, NO_VALUE]);
    let gi = s.go(OP_INV, [g, NO_VALUE, NO_VALUE]);
    let (vw, vi) = (s.verdict(w), s.verdict(gi));
    assert_eq!((vw, vi), (V_PASS, V_PASS));
    s.tr = trace_new();
    assert_eq!(s.verdict(w), vw);
    assert_eq!(s.verdict(gi), vi);
    let wrong = s.with_cell(s.cl.result[gi], 0, "1");
    assert_eq!(check_call(OP_INV, s.cl.args[gi], wrong, s.cl.aux[gi], ERR_NONE, &s.ar), V_WRONG);
}

// ------------------------------------------------------------------ OP_RAT_CMP (addition beyond)

#[test]
fn rat_cmp_hand_cases_are_minus_one_zero_or_one() {
    let cases: [(&str, &str, i128); 6] = [("1/2", "1/3", 1), ("-3/7", "-1/2", 1), ("2/4", "1/2", 0), ("-3/7", "-3/7", 0), ("-1/2", "1/3", -1), ("5", "7", -1)];
    for (a, b, want) in cases {
        let mut s = Sess::new();
        let x = s.cell(a);
        let y = s.cell(b);
        let c = s.go(OP_RAT_CMP, [x, y, NO_VALUE]);
        assert_eq!(s.cl.status[c], ERR_NONE, "{a} vs {b}");
        assert_eq!(s.result_int(c), want, "{a} vs {b}");
        assert_eq!(s.verdict(c), V_PASS, "{a} vs {b}");
        assert!(s.cl.step_count[c] > 0, "the comparison is traced");
        assert_eq!(trace_verdict(&s), V_PASS, "{a} vs {b}");
    }
}

#[test]
fn rat_cmp_planted_wrong_results_are_rejected() {
    let mut s = Sess::new();
    let x = s.cell("1/2");
    let y = s.cell("1/3");
    let c = s.go(OP_RAT_CMP, [x, y, NO_VALUE]);
    for wrong in ["0", "-1", "2"] {
        let p = s.cell(wrong);
        assert_eq!(check_call(OP_RAT_CMP, s.cl.args[c], p, s.cl.aux[c], ERR_NONE, &s.ar), V_WRONG, "planted {wrong}");
    }
}

#[test]
fn rat_cmp_is_traced_under_its_call_with_a_cross_product() {
    let mut s = Sess::new();
    let x = s.cell("-3/7");
    let y = s.cell("-1/2");
    let c = s.go(OP_RAT_CMP, [x, y, NO_VALUE]);
    let top = s.cl.first_step[c];
    let child_mul = (0..s.tr.kind.len()).any(|i| s.tr.kind[i] == K_CALL && s.tr.ins[i][0] == OP_MUL as u32 && s.tr.parent[i] == top);
    assert!(child_mul, "the comparison cross-multiplies under its own call");
}

// ------------------------------------------------------------------ the trace checker (a tampered trace is rejected)

#[test]
fn check_trace_rejects_a_tampered_nested_multiply() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let sm = s_matrix(&mut s);
    let c = s.go(OP_MAT_SOLVE, [g, sm, NO_VALUE]);
    assert_eq!(trace_verdict(&s), V_PASS);
    let target = nested_calls(&s.tr, OP_MUL)[0];
    let fake = s.cell("12345");
    s.tr.outs[target][0] = fake;
    assert_eq!(trace_verdict(&s), V_WRONG, "a nested MUL row with a wrong product");
    // the top-level answer is untouched, so only the trace-level check sees the lie
    assert_eq!(s.verdict(c), V_PASS);
}

#[test]
fn check_trace_rejects_a_bareiss_division_with_a_nonzero_remainder() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let c = s.go(OP_RREF, [g, NO_VALUE, NO_VALUE]);
    assert_eq!(trace_verdict(&s), V_PASS);
    let updates: Vec<usize> = (0..s.tr.kind.len()).filter(|&i| s.tr.kind[i] == K_BAREISS_UPDATE).collect();
    let div = (0..s.tr.kind.len())
        .find(|&i| s.tr.kind[i] == K_CALL && s.tr.ins[i][0] == OP_DIVMOD as u32 && updates.contains(&(s.tr.parent[i] as usize)))
        .expect("a division under a Bareiss update");
    let one = s.cell("1");
    s.tr.outs[div][1] = one;
    assert_eq!(trace_verdict(&s), V_WRONG);
    assert_eq!(s.verdict(c), V_PASS);
}

// ------------------------------------------------------------------ determinism and renderer

#[test]
fn trace_ids_are_identical_on_two_runs_and_differ_for_different_input() {
    let run = |which: u8| {
        let mut s = Sess::new();
        let g = g_matrix(&mut s);
        let sm = s_matrix(&mut s);
        let other = if which == 0 { sm } else { g };
        s.go(OP_MAT_SOLVE, [g, other, NO_VALUE]);
        s
    };
    let a = run(0);
    let b = run(0);
    assert_eq!(trace_id(&a.ar, &a.tr, &a.cl), trace_id(&b.ar, &b.tr, &b.cl));
    assert_eq!(a.cl, b.cl);
    let c = run(1);
    assert_ne!(trace_id(&a.ar, &a.tr, &a.cl), trace_id(&c.ar, &c.tr, &c.cl));
}

#[test]
fn renderer_output_is_byte_identical_on_two_runs_and_has_a_template_for_every_step() {
    let run = || {
        let mut s = Sess::new();
        let g = g_matrix(&mut s);
        let sm = s_matrix(&mut s);
        s.go(OP_MAT_SOLVE, [g, sm, NO_VALUE]);
        s.go(OP_RREF, [g, NO_VALUE, NO_VALUE]);
        (render_full(&s.ar, &s.tr), render_summary(&s.ar, &s.tr))
    };
    let (f1, s1) = run();
    let (f2, s2) = run();
    assert_eq!(f1, f2);
    assert_eq!(s1, s2);
    assert!(!f1.contains("step kind"), "every new step kind has a template");
    assert!(s1.lines().next().unwrap_or("").starts_with("MAT_SOLVE("), "summary names the call");
}

// ------------------------------------------------------------------ caps and refusals (the honest limit)

#[test]
fn dimension_cap_refuses_one_past_the_limit_and_accepts_the_limit() {
    let n = MAT_MAX_DIM as usize;
    let mut s = Sess::new();
    let over: Vec<Vec<String>> = (0..n + 1).map(|_| row(&["0"])).collect();
    let big = s.mat(&over);
    let c = s.go(OP_RANK, [big, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[c], ERR_TOO_LARGE, "{} rows is over MAT_MAX_DIM", n + 1);
    assert_eq!(s.verdict(c), V_ERROR_UNCHECKED);
    let mut ones: Vec<Vec<String>> = (0..n).map(|_| row(&["0"])).collect();
    ones[0] = row(&["1"]);
    let at = s.mat(&ones);
    let ok = s.go(OP_RANK, [at, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[ok], ERR_NONE);
    assert_eq!(s.result_int(ok), 1);
    assert_eq!(s.verdict(ok), V_PASS);
}

#[test]
fn step_cap_refuses_a_product_and_still_records_the_call() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let tight = Limits { max_steps: 40, ..DEFAULT_LIMITS };
    let c = call(OP_MAT_MUL, [g, g, NO_VALUE], &mut s.ar, &mut s.tr, &mut s.cl, &tight) as usize;
    // A step-cap stop has its own status.
    assert_eq!(s.cl.status[c], ERR_STEP_CAP);
    assert_eq!(s.verdict(c), V_ERROR_UNCHECKED);
}

#[test]
fn digit_cap_refuses_a_cell_over_max_digits() {
    let mut s = Sess::new();
    let g = g_matrix(&mut s);
    let tight = Limits { max_digits: 3, ..DEFAULT_LIMITS };
    let c = call(OP_MAT_TRANSPOSE, [g, NO_VALUE, NO_VALUE], &mut s.ar, &mut s.tr, &mut s.cl, &tight) as usize;
    assert_eq!(s.cl.status[c], ERR_TOO_LARGE, "1048 has 4 digits, over the cap of 3");
    let loose = Limits { max_digits: 4, ..DEFAULT_LIMITS };
    let d = call(OP_MAT_TRANSPOSE, [g, NO_VALUE, NO_VALUE], &mut s.ar, &mut s.tr, &mut s.cl, &loose) as usize;
    assert_eq!(s.cl.status[d], ERR_NONE);
}

#[test]
fn malformed_matrices_are_bad_arguments_not_panics() {
    let mut s = Sess::new();
    let c0 = s.cell("1");
    let c1 = s.cell("2");
    let c2 = s.cell("3");
    // 2 x 2 declared, 3 cells given
    let ragged = push_mat(&mut s.ar, 2, 2, &[c0, c1, c2]);
    let r = s.go(OP_RANK, [ragged, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[r], ERR_BAD_ARG);
    assert_eq!(s.verdict(r), V_ERROR_CONFIRMED);
    // a cell that is itself a matrix
    let inner = s.mat(&[row(&["1"])]);
    let nested = push_mat(&mut s.ar, 1, 1, &[inner]);
    let n = s.go(OP_RANK, [nested, NO_VALUE, NO_VALUE]);
    assert_eq!(s.cl.status[n], ERR_BAD_ARG);
    assert_eq!(trace_verdict(&s), V_PASS);
}

// ------------------------------------------------------------------ generator: construct the answer first

#[test]
fn generated_problems_pass_the_checker_and_match_their_construction() {
    let p = generate_matrix(1, 1000);
    assert_eq!(p.id.len(), 1000);
    for i in 0..p.id.len() {
        let dims_ok = |r: u32, c: u32| (1..=6).contains(&r) && (1..=6).contains(&c);
        assert!(dims_ok(p.a_rows[i], p.a_cols[i]), "problem {i}: A dims");
        let s: Solved = solve_matrix_problem(&p, i, &DEFAULT_LIMITS);
        assert_eq!(s.calls.status[0], ERR_NONE, "problem {i} (family {}) must not ask for an error", p.family[i]);
        assert_eq!(verdict(&s), V_PASS, "problem {i} checker");
        assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS, "problem {i} trace checker");
        if !p.expected[i].is_empty() {
            assert_eq!(answer_cells(&s.arena, s.calls.result[0]), p.expected[i], "problem {i} answer against construction");
        }
        if p.family[i] == OP_MAT_SOLVE {
            assert_eq!(to_i128(&s.arena, s.calls.aux[0][0]), Some(p.expected_outcome[i] as i128), "problem {i} outcome");
        }
    }
    for f in MAT_FAMILIES {
        assert!(p.family.contains(&f), "family {f} appears among 1000 problems");
    }
    for code in [SOLVE_UNIQUE, SOLVE_NONE, SOLVE_INFINITE] {
        assert!(p.expected_outcome.contains(&code), "outcome class {code} appears among the solve problems");
    }
}

#[test]
fn generator_is_seeded_and_reproducible() {
    let a = generate_matrix(1, 200);
    let b = generate_matrix(1, 200);
    let c = generate_matrix(2, 200);
    assert_eq!(a, b, "same seed, same problems");
    assert_ne!(a, c, "another seed, other problems");
    for i in 0..200 {
        let s1 = solve_matrix_problem(&a, i, &DEFAULT_LIMITS);
        let s2 = solve_matrix_problem(&b, i, &DEFAULT_LIMITS);
        assert_eq!(trace_id(&s1.arena, &s1.trace, &s1.calls), trace_id(&s2.arena, &s2.trace, &s2.calls), "problem {i} trace ID");
    }
}
