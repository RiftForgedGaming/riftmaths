//! Linear algebra over the rationals. A matrix is an arena value (`KIND_MAT`:
//! rows, columns, row-major cell indices; each cell an integer, or a rational that is not an integer).
//!
//! **Fraction-free elimination.** `RREF`, `RANK`, `DET`, `INV` and `MAT_SOLVE` run Bareiss elimination
//! on an *integer* matrix. A rational input is first scaled row by row by the lcm of that row's
//! denominators (a traced `K_RREF_SCALE`), which changes neither the row space, the rank nor the
//! solution set. Every new entry is `(pivot x entry - factor x pivot-row entry) / previous pivot`: the
//! two products and the difference are traced `MUL` and `SUB` calls, the division a traced `DIVMOD`
//! whose remainder is 0 (Bareiss's theorem; if it is ever not 0 the call fails with `BadArg`, an
//! invariant violation, never a wrong number). Every intermediate is an integer; no rational opcode runs
//! under an update row. The rational answer comes from ONE reduction at the end: each entry of an answer
//! is `entry / last pivot`, a traced `RAT_REDUCE`.
//!
//! `RREF`, `INV` and `MAT_SOLVE` use the Gauss-Jordan form of the elimination (every row but the pivot
//! row is updated), after which every pivot row holds the last pivot `P` in its pivot column, so a row
//! divided by `P` is the reduced row. `RANK` and `DET` use the forward form (rows below only).
//!
//! **What is not traced.** Entries that are zero by construction are written without an update row:
//! the pivot column of every other row, and an entry whose two product terms are both zero. The
//! diagonal of an earlier pivot row, `(P_new x P_old - f x 0) / P_old`, is `P_new` and is copied. The
//! checker never reads these: it re-derives every answer from the arguments (`check.rs`).
//!
//! **Conventions**: a result cell with
//! denominator 1 is stored as an integer; `INV` of a singular matrix is `DIV_BY_ZERO`; the 0 x 0 matrix has
//! determinant 1, rank 0 and inverse 0 x 0; `MAT_SOLVE`'s outcome is an integer in `aux[0]`, `unique` and
//! `infinite` return a particular solution (free variables 0), `infinite` also a null-space basis in
//! `aux[1]`, and `none` has no result value and status success.

use crate::engine::{constant, demote, exec, negate, step, Cx, Limits, Out, NA, NA4, R};
use crate::tools::*;
use crate::trace::*;
use crate::value::*;

mod eigen;

/// The most rows, and the most columns, a matrix argument may have. One past it is `TooLarge`.
pub const MAT_MAX_DIM: u32 = 32;

/// `MAT_SOLVE` outcome codes (an integer value in `aux[0]`).
pub const SOLVE_UNIQUE: u8 = 0;
pub const SOLVE_NONE: u8 = 1;
pub const SOLVE_INFINITE: u8 = 2;

/// Mode of a `K_RREF_SCALE` row.
pub const SCALE_CLEAR: u32 = 0;
pub const SCALE_ROW: u32 = 1;
pub const SCALE_NULL: u32 = 2;

// ------------------------------------------------------------------ argument checks

/// A cell the engine accepts: an integer row, or a rational row over two integer rows, denominator > 0.
fn cell_ok(a: &Arena, x: u32) -> bool {
    let n = a.kind.len() as u32;
    if x >= n {
        return false;
    }
    match a.kind[x as usize] {
        KIND_INT => true,
        KIND_RAT => {
            let (nu, de) = rat_parts(a, x);
            nu < n && de < n && a.kind[nu as usize] == KIND_INT && a.kind[de as usize] == KIND_INT && sign_of(a, de) > 0
        }
        _ => false,
    }
}

/// (rows, columns) of a well-formed matrix argument; `BadArg` for anything else.
fn well_formed(a: &Arena, v: u32) -> R<(usize, usize)> {
    if v as usize >= a.kind.len() || a.kind[v as usize] != KIND_MAT {
        return Err(ToolError::BadArg);
    }
    let (r, c) = mat_dims(a, v);
    let cells = mat_cells(a, v);
    if (r as u64) * (c as u64) != cells.len() as u64 || !cells.iter().all(|&x| cell_ok(a, x)) {
        return Err(ToolError::BadArg);
    }
    Ok((r as usize, c as usize))
}

/// The matrix operations' argument checks, in this order: `BadArg` (not a matrix, a
/// malformed one, shapes that do not fit the operation), then `TooLarge` (a dimension over
/// `MAT_MAX_DIM`, or a cell over `max_digits`). A singular `INV` is found while eliminating.
pub(crate) fn validate(a: &Arena, lim: &Limits, op: u16, args: [u32; 3]) -> R<()> {
    let arity = if op == OP_MAT_EIGVECS { 1 } else { TOOLS[op as usize].arity as usize };
    let mut dims = [(0usize, 0usize); 2];
    for i in 0..arity {
        dims[i] = well_formed(a, args[i])?;
    }
    let [(r0, c0), (r1, c1)] = dims;
    let fits = match op {
        OP_MAT_ADD => r0 == r1 && c0 == c1,
        OP_MAT_MUL => c0 == r1,
        OP_MAT_SOLVE => r0 == r1,
        OP_MAT_EIGVECS => r0 == c0 && cell_ok(a, args[1]),
        OP_DET | OP_INV | OP_MAT_CHARPOLY | OP_MAT_EIGVALS => r0 == c0,
        _ => true,
    };
    if !fits {
        return Err(ToolError::BadArg);
    }
    for &(r, c) in &dims[..arity] {
        if r > MAT_MAX_DIM as usize || c > MAT_MAX_DIM as usize {
            return Err(ToolError::TooLarge);
        }
    }
    let value = if op == OP_MAT_EIGVECS { &args[1..2] } else { &[] };
    for cells in (0..arity).map(|i| mat_cells(a, args[i])).chain([value]) {
        for &x in cells {
            let (n, d) = if a.kind[x as usize] == KIND_RAT { (a.num[x as usize], a.den[x as usize]) } else { (x, x) };
            if a.len[n as usize] > lim.max_digits || a.len[d as usize] > lim.max_digits {
                return Err(ToolError::TooLarge);
            }
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ small helpers

fn is_zero(a: &Arena, v: u32) -> bool {
    if a.kind[v as usize] == KIND_RAT {
        sign_of(a, a.num[v as usize]) == 0
    } else {
        sign_of(a, v) == 0
    }
}

fn is_one(a: &Arena, v: u32) -> bool {
    a.kind[v as usize] == KIND_INT && sign_of(a, v) == 1 && digits_of(a, v) == [1u8]
}

fn is_int(a: &Arena, v: u32) -> bool {
    a.kind[v as usize] == KIND_INT
}

/// The matrix argument as (rows, columns, cells); the arguments were validated.
fn view(cx: &Cx, v: u32) -> (usize, usize, Vec<u32>) {
    let (r, c) = mat_dims(cx.a, v);
    (r as usize, c as usize, mat_cells(cx.a, v).to_vec())
}

fn make(cx: &mut Cx, rows: usize, cols: usize, cells: &[u32]) -> u32 {
    push_mat(cx.a, rows as u32, cols as u32, cells)
}

/// `entry / pivot` in lowest terms as a cell: 0 stays the zero row, a pivot of 1 leaves the entry as it
/// is, anything else is one traced `RAT_REDUCE`, demoted to an integer when the denominator is 1.
fn reduce_cell(cx: &mut Cx, parent: u32, num: u32, pivot: u32, zero: u32) -> R<u32> {
    if is_zero(cx.a, num) {
        return Ok(zero);
    }
    if is_one(cx.a, pivot) {
        return Ok(num);
    }
    let r = exec(cx, OP_RAT_REDUCE, [num, pivot, NA], parent)?.0;
    Ok(demote(cx.a, r))
}

// ------------------------------------------------------------------ add, multiply, transpose

fn cell_add(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<u32> {
    if is_int(cx.a, x) && is_int(cx.a, y) {
        Ok(exec(cx, OP_ADD, [x, y, NA], parent)?.0)
    } else {
        let r = exec(cx, OP_RAT_ADD, [x, y, NA], parent)?.0;
        Ok(demote(cx.a, r))
    }
}

fn cell_mul(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<u32> {
    if is_int(cx.a, x) && is_int(cx.a, y) {
        Ok(exec(cx, OP_MUL, [x, y, NA], parent)?.0)
    } else {
        let r = exec(cx, OP_RAT_MUL, [x, y, NA], parent)?.0;
        Ok(demote(cx.a, r))
    }
}

fn mat_add(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<Out> {
    let (r, c, p) = view(cx, x);
    let (_, _, q) = view(cx, y);
    let mut out = Vec::with_capacity(p.len());
    for k in 0..p.len() {
        out.push(cell_add(cx, p[k], q[k], id)?);
    }
    Ok((make(cx, r, c, &out), NA4))
}

/// Each cell is the sum over k of a(i,k) b(k,j): one traced multiply per term, one traced add per
/// further term. An empty inner dimension gives the zero cell.
fn mat_mul(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<Out> {
    let (r, n, p) = view(cx, x);
    let (_, c, q) = view(cx, y);
    let mut out = Vec::with_capacity(r * c);
    for i in 0..r {
        for j in 0..c {
            let mut acc = NA;
            for k in 0..n {
                let t = cell_mul(cx, p[i * n + k], q[k * c + j], id)?;
                acc = if acc == NA { t } else { cell_add(cx, acc, t, id)? };
            }
            if acc == NA {
                acc = constant(cx, id, 0)?;
            }
            out.push(acc);
        }
    }
    Ok((make(cx, r, c, &out), NA4))
}

/// No arithmetic: the result's cell (j, i) is the argument's cell (i, j), the same arena row.
fn mat_transpose(cx: &mut Cx, x: u32) -> R<Out> {
    let (r, c, p) = view(cx, x);
    let mut out = Vec::with_capacity(p.len());
    for j in 0..c {
        for i in 0..r {
            out.push(p[i * c + j]);
        }
    }
    Ok((make(cx, c, r, &out), NA4))
}

// ------------------------------------------------------------------ clearing denominators

/// Integer cells for `cells` (m rows of width `w`), and the factor each row was multiplied by (`None`
/// for 1). A rational cell n/1 becomes n at no cost; a row with a true fraction is scaled by the lcm of
/// its denominators under a `K_RREF_SCALE` row (GCD, DIVMOD, MUL calls), each cell by one exact DIVMOD
/// and one MUL.
fn clear_denominators(cx: &mut Cx, id: u32, cells: &[u32], m: usize, w: usize) -> R<(Vec<u32>, Vec<Option<u32>>)> {
    let mut out = cells.to_vec();
    let mut factors = vec![None; m];
    for i in 0..m {
        for j in 0..w {
            let x = out[i * w + j];
            if cx.a.kind[x as usize] == KIND_RAT && is_one(cx.a, cx.a.den[x as usize]) {
                out[i * w + j] = cx.a.num[x as usize];
            }
        }
        let dens: Vec<u32> =
            (0..w).map(|j| out[i * w + j]).filter(|&x| cx.a.kind[x as usize] == KIND_RAT).map(|x| cx.a.den[x as usize]).collect();
        if dens.is_empty() {
            continue;
        }
        let sc = step(cx, id, K_RREF_SCALE, [i as u32, NA, SCALE_CLEAR], [NA, NA], 0)?;
        let mut l = dens[0];
        for &d in &dens[1..] {
            let g = exec(cx, OP_GCD, [l, d, NA], sc)?.0;
            let q = exec(cx, OP_DIVMOD, [l, g, NA], sc)?.0;
            l = exec(cx, OP_MUL, [q, d, NA], sc)?.0;
        }
        for j in 0..w {
            let x = out[i * w + j];
            if is_zero(cx.a, x) {
                continue;
            }
            out[i * w + j] = if cx.a.kind[x as usize] == KIND_RAT {
                let (nu, de) = (cx.a.num[x as usize], cx.a.den[x as usize]);
                let (q, aux) = exec(cx, OP_DIVMOD, [l, de, NA], sc)?;
                if !is_zero(cx.a, aux[0]) {
                    return Err(ToolError::BadArg);
                }
                exec(cx, OP_MUL, [nu, q, NA], sc)?.0
            } else {
                exec(cx, OP_MUL, [x, l, NA], sc)?.0
            };
        }
        cx.t.ins[sc as usize] = [i as u32, l, SCALE_CLEAR];
        factors[i] = Some(l);
    }
    Ok((out, factors))
}

// ------------------------------------------------------------------ elimination

/// The working matrix: `m` rows of width `w` integer cells, row-major.
struct Work {
    m: usize,
    w: usize,
    c: Vec<u32>,
}

/// What an elimination leaves: the pivot column of each pivot row (row i < rank), the number of row
/// swaps, the last pivot (the previous-pivot value, 1 when there is none), and whether every column
/// that had to have a pivot did.
struct Elim {
    pcol: Vec<usize>,
    swaps: u32,
    last: u32,
    complete: bool,
}

/// One Bareiss entry, under its own `K_BAREISS_UPDATE` row.
#[allow(clippy::too_many_arguments)]
fn update(cx: &mut Cx, id: u32, p: u32, prev: u32, f: u32, x: u32, y: u32, zero: u32, pos: u32) -> R<u32> {
    let up = step(cx, id, K_BAREISS_UPDATE, [NA, NA, NA], [NA, NA], pos)?;
    let t1 = if is_zero(cx.a, x) { zero } else { exec(cx, OP_MUL, [p, x, NA], up)?.0 };
    let num = if is_zero(cx.a, f) || is_zero(cx.a, y) {
        t1
    } else {
        let t2 = exec(cx, OP_MUL, [f, y, NA], up)?.0;
        exec(cx, OP_SUB, [t1, t2, NA], up)?.0
    };
    let entry = if is_one(cx.a, prev) {
        num
    } else {
        let (q, aux) = exec(cx, OP_DIVMOD, [num, prev, NA], up)?;
        if !is_zero(cx.a, aux[0]) {
            return Err(ToolError::BadArg);
        }
        q
    };
    cx.t.ins[up as usize] = [num, prev, p];
    cx.t.outs[up as usize] = [entry, NA];
    Ok(entry)
}

/// Bareiss elimination of the first `n` columns of `wk` (pivots are sought in those columns only; the
/// rest ride along). `jordan` updates every other row, else only the rows below. A column with no pivot
/// is skipped, or with `stop` ends the elimination (`complete` false) at once.
fn eliminate(cx: &mut Cx, id: u32, wk: &mut Work, n: usize, jordan: bool, stop: bool, zero: u32, one: u32) -> R<Elim> {
    let (m, w) = (wk.m, wk.w);
    let mut r = 0usize;
    let mut prev = one;
    let mut pcol: Vec<usize> = Vec::new();
    let mut swaps = 0u32;
    for c in 0..n {
        if r == m {
            break;
        }
        let Some(i) = (r..m).find(|&i| !is_zero(cx.a, wk.c[i * w + c])) else {
            if stop {
                return Ok(Elim { pcol, swaps, last: prev, complete: false });
            }
            continue;
        };
        if i != r {
            for j in 0..w {
                wk.c.swap(i * w + j, r * w + j);
            }
            swaps += 1;
            step(cx, id, K_ROW_SWAP, [r as u32, i as u32, NA], [NA, NA], 0)?;
        }
        let p = wk.c[r * w + c];
        step(cx, id, K_PIVOT, [r as u32, c as u32, NA], [p, prev], 0)?;
        let rows = if jordan { 0..m } else { r + 1..m };
        for i in rows {
            if i == r {
                continue;
            }
            let f = wk.c[i * w + c];
            let j0 = if jordan { 0 } else { c + 1 };
            for j in j0..w {
                if j == c {
                    wk.c[i * w + j] = zero;
                    continue;
                }
                if jordan && i < r && j == pcol[i] {
                    wk.c[i * w + j] = p;
                    continue;
                }
                let (x, y) = (wk.c[i * w + j], wk.c[r * w + j]);
                if is_zero(cx.a, x) && (is_zero(cx.a, f) || is_zero(cx.a, y)) {
                    wk.c[i * w + j] = zero;
                    continue;
                }
                wk.c[i * w + j] = update(cx, id, p, prev, f, x, y, zero, ((i as u32) << 8) | j as u32)?;
            }
        }
        pcol.push(c);
        prev = p;
        r += 1;
    }
    Ok(Elim { pcol, swaps, last: prev, complete: true })
}

/// A pivot row's answer cells: `entries / last pivot`, under one `K_RREF_SCALE` row.
fn read_row(cx: &mut Cx, id: u32, row: usize, mode: u32, entries: &[u32], pivot: u32, zero: u32) -> R<Vec<u32>> {
    let sc = step(cx, id, K_RREF_SCALE, [row as u32, pivot, mode], [NA, NA], 0)?;
    entries.iter().map(|&e| reduce_cell(cx, sc, e, pivot, zero)).collect()
}

fn consts(cx: &mut Cx, id: u32) -> R<(u32, u32)> {
    let zero = constant(cx, id, 0)?;
    let one = constant(cx, id, 1)?;
    Ok((zero, one))
}

fn rank_op(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let (r, c, p) = view(cx, x);
    if r == 0 || c == 0 {
        return Ok((constant(cx, id, 0)?, NA4));
    }
    let (zero, one) = consts(cx, id)?;
    let (cells, _) = clear_denominators(cx, id, &p, r, c)?;
    let mut wk = Work { m: r, w: c, c: cells };
    let e = eliminate(cx, id, &mut wk, c, false, false, zero, one)?;
    Ok((constant(cx, id, e.pcol.len() as u32)?, NA4))
}

/// det = (-1)^swaps x last pivot / (product of the row factors); 0 when a column has no pivot.
fn det_op(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let (n, _, p) = view(cx, x);
    if n == 0 {
        return Ok((constant(cx, id, 1)?, NA4));
    }
    let (zero, one) = consts(cx, id)?;
    let (cells, factors) = clear_denominators(cx, id, &p, n, n)?;
    let mut wk = Work { m: n, w: n, c: cells };
    let e = eliminate(cx, id, &mut wk, n, false, true, zero, one)?;
    if !e.complete {
        return Ok((zero, NA4));
    }
    let mut d = e.last;
    if e.swaps % 2 == 1 {
        d = negate(cx, id, d)?;
    }
    let mut scale = NA;
    for l in factors.into_iter().flatten() {
        scale = if scale == NA { l } else { exec(cx, OP_MUL, [scale, l, NA], id)?.0 };
    }
    if scale != NA {
        let r = exec(cx, OP_RAT_REDUCE, [d, scale, NA], id)?.0;
        d = demote(cx.a, r);
    }
    Ok((d, NA4))
}

/// The reduced row echelon form: Gauss-Jordan Bareiss, then each pivot row divided by the last pivot.
fn rref_op(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let (r, c, p) = view(cx, x);
    let (zero, one) = consts(cx, id)?;
    let (cells, _) = clear_denominators(cx, id, &p, r, c)?;
    let mut wk = Work { m: r, w: c, c: cells };
    let e = eliminate(cx, id, &mut wk, c, true, false, zero, one)?;
    let rank = e.pcol.len();
    let mut out = vec![zero; r * c];
    for (i, &pc) in e.pcol.iter().enumerate() {
        let others: Vec<usize> = (0..c).filter(|j| !e.pcol.contains(j)).collect();
        let entries: Vec<u32> = others.iter().map(|&j| wk.c[i * c + j]).collect();
        let cells = read_row(cx, id, i, SCALE_ROW, &entries, e.last, zero)?;
        out[i * c + pc] = one;
        for (k, &j) in others.iter().enumerate() {
            out[i * c + j] = cells[k];
        }
    }
    let rk = constant(cx, id, rank as u32)?;
    Ok((make(cx, r, c, &out), [rk, NA, NA, NA]))
}

/// A^-1 from the Gauss-Jordan elimination of [A | I] (the identity scaled by the row factors where A was
/// rational): row i of the right block over the last pivot. A column with no pivot is a singular A.
fn inv_op(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let (n, _, p) = view(cx, x);
    if n == 0 {
        return Ok((make(cx, 0, 0, &[]), NA4));
    }
    let (zero, one) = consts(cx, id)?;
    let (cells, factors) = clear_denominators(cx, id, &p, n, n)?;
    let w = 2 * n;
    let mut c = vec![zero; n * w];
    for i in 0..n {
        for j in 0..n {
            c[i * w + j] = cells[i * n + j];
        }
        c[i * w + n + i] = factors[i].unwrap_or(one);
    }
    let mut wk = Work { m: n, w, c };
    let e = eliminate(cx, id, &mut wk, n, true, true, zero, one)?;
    if !e.complete {
        return Err(ToolError::DivByZero);
    }
    let mut out = Vec::with_capacity(n * n);
    for i in 0..n {
        let entries: Vec<u32> = (0..n).map(|j| wk.c[i * w + n + j]).collect();
        out.extend(read_row(cx, id, i, SCALE_ROW, &entries, e.last, zero)?);
    }
    Ok((make(cx, n, n, &out), NA4))
}

/// A X = B by Gauss-Jordan Bareiss of [A | B]. A row of A with no pivot and a non-zero B entry is no
/// solution; otherwise X has the pivot variables from the pivot rows, free variables 0, and a null-space
/// basis, one vector per free variable (1 in its place, minus the reduced entry in each pivot variable).
fn solve_op(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<Out> {
    let (m, n, pa) = view(cx, x);
    let (_, k, pb) = view(cx, y);
    let w = n + k;
    let (zero, one) = consts(cx, id)?;
    let mut raw = Vec::with_capacity(m * w);
    for i in 0..m {
        raw.extend_from_slice(&pa[i * n..(i + 1) * n]);
        raw.extend_from_slice(&pb[i * k..(i + 1) * k]);
    }
    let (cells, _) = clear_denominators(cx, id, &raw, m, w)?;
    let mut wk = Work { m, w, c: cells };
    let e = eliminate(cx, id, &mut wk, n, true, false, zero, one)?;
    let rank = e.pcol.len();
    let inconsistent = (rank..m).any(|i| (n..w).any(|j| !is_zero(cx.a, wk.c[i * w + j])));
    if inconsistent {
        let code = constant(cx, id, SOLVE_NONE as u32)?;
        return Ok((NO_VALUE, [code, NA, NA, NA]));
    }
    let mut sol = vec![zero; n * k];
    for (i, &pc) in e.pcol.iter().enumerate() {
        let entries: Vec<u32> = (0..k).map(|j| wk.c[i * w + n + j]).collect();
        let cells = read_row(cx, id, i, SCALE_ROW, &entries, e.last, zero)?;
        for j in 0..k {
            sol[pc * k + j] = cells[j];
        }
    }
    let free: Vec<usize> = (0..n).filter(|j| !e.pcol.contains(j)).collect();
    let result = make(cx, n, k, &sol);
    if free.is_empty() {
        let code = constant(cx, id, SOLVE_UNIQUE as u32)?;
        return Ok((result, [code, NA, NA, NA]));
    }
    let t = free.len();
    let mut null = vec![zero; n * t];
    for (col, &f) in free.iter().enumerate() {
        null[f * t + col] = one;
        let mut negs = Vec::with_capacity(rank);
        for i in 0..rank {
            let v = wk.c[i * w + f];
            negs.push(if is_zero(cx.a, v) { v } else { negate(cx, id, v)? });
        }
        let cells = read_row(cx, id, col, SCALE_NULL, &negs, e.last, zero)?;
        for (i, &pc) in e.pcol.iter().enumerate() {
            null[pc * t + col] = cells[i];
        }
    }
    let basis = make(cx, n, t, &null);
    let code = constant(cx, id, SOLVE_INFINITE as u32)?;
    Ok((result, [code, basis, NA, NA]))
}

/// The matrix operations of the tool table (the arguments are already validated).
pub(crate) fn run(cx: &mut Cx, op: u16, args: [u32; 3], id: u32) -> R<Out> {
    let (x, y) = (args[0], args[1]);
    match op {
        OP_MAT_ADD => mat_add(cx, x, y, id),
        OP_MAT_MUL => mat_mul(cx, x, y, id),
        OP_MAT_TRANSPOSE => mat_transpose(cx, x),
        OP_RREF => rref_op(cx, x, id),
        OP_RANK => rank_op(cx, x, id),
        OP_DET => det_op(cx, x, id),
        OP_INV => inv_op(cx, x, id),
        OP_MAT_SOLVE => solve_op(cx, x, y, id),
        OP_MAT_CHARPOLY => eigen::charpoly(cx, x, id),
        OP_MAT_EIGVALS => eigen::eigvals(cx, x, id),
        OP_MAT_EIGVECS => eigen::eigvecs(cx, x, y, id),
        _ => Err(ToolError::BadArg),
    }
}
