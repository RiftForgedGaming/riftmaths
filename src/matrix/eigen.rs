//! The characteristic polynomial, rational eigenvalues and eigenvectors. Every step is traced.

use super::*;
use crate::engine::exec_factor;
use crate::poly::POLY_RAT_PART_DIGITS;

/// Faddeev-LeVerrier on B = D·A in whole numbers: N₁ = I; M = B·N, c = −trace(M)/k, N ← M + c·I. The k-th coefficient is c/D^k, and the
/// last N is zero (Cayley-Hamilton); if it were not, the call would fail with `BadArg`, which the checker calls wrong.
pub(super) fn charpoly(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let (n, _, p) = view(cx, x);
    let (zero, one) = consts(cx, id)?;
    let (mut exps, mut coefs) = (vec![n as u32], vec![one]);
    if n > 0 {
        let (b, d) = clear_denominators(cx, id, &p, 1, n * n)?;
        let b = make(cx, n, n, &b);
        let d = d[0].unwrap_or(one);
        let mut cells: Vec<u32> = (0..n * n).map(|i| if i % (n + 1) == 0 { one } else { zero }).collect();
        let mut now = make(cx, n, n, &cells);
        step(cx, id, K_CHAR_STEP, [x, d, NA], [b, now], 0)?;
        let mut power = one;
        for k in 1..=n {
            let m = exec(cx, OP_MAT_MUL, [b, now, NA], id)?.0;
            cells = mat_cells(cx.a, m).to_vec();
            let mut trace = cells[0];
            for i in 1..n {
                trace = exec(cx, OP_ADD, [trace, cells[i * (n + 1)], NA], id)?.0;
            }
            let by = constant(cx, id, k as u32)?;
            let minus = negate(cx, id, trace)?;
            let (c, aux) = exec(cx, OP_DIVMOD, [minus, by, NA], id)?;
            if !is_zero(cx.a, aux[0]) {
                return Err(ToolError::BadArg);
            }
            for i in 0..n {
                cells[i * (n + 1)] = exec(cx, OP_ADD, [cells[i * (n + 1)], c, NA], id)?.0;
            }
            let next = make(cx, n, n, &cells);
            step(cx, id, K_CHAR_STEP, [m, trace, now], [c, next], k as u32)?;
            now = next;
            if !is_one(cx.a, d) {
                power = exec(cx, OP_MUL, [power, d, NA], id)?.0;
            }
            if !is_zero(cx.a, c) {
                let c = reduce_cell(cx, id, c, power, zero)?;
                if cx.a.kind[c as usize] == KIND_RAT {
                    let (nu, de) = rat_parts(cx.a, c);
                    if cx.a.len[nu as usize].max(cx.a.len[de as usize]) > POLY_RAT_PART_DIGITS {
                        return Err(ToolError::TooLarge);
                    }
                }
                exps.push((n - k) as u32);
                coefs.push(c);
            }
        }
        if cells.iter().any(|&c| !is_zero(cx.a, c)) {
            return Err(ToolError::BadArg);
        }
    }
    Ok((push_poly(cx.a, 1, &coefs, &exps), NA4))
}

/// The characteristic polynomial, factored: each linear factor q·x − p is the eigenvalue p/q.
pub(super) fn eigvals(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let poly = exec(cx, OP_MAT_CHARPOLY, [x, NA, NA], id)?.0;
    let (factors, aux) = exec_factor(cx, poly, id)?;
    let (factors, mults) = (list_items(cx.a, factors).to_vec(), list_items(cx.a, aux[0]).to_vec());
    let (mut values, mut rest): (Vec<(u32, u32)>, Vec<(u32, u32)>) = Default::default();
    for (f, m) in factors.into_iter().zip(mults) {
        if poly_exps(cx.a, f)[0] > 1 {
            rest.push((f, m));
            continue;
        }
        let root = match poly_coefs(cx.a, f).to_vec()[..] {
            [q, p] => {
                let p = negate(cx, id, p)?;
                if is_one(cx.a, q) { p } else { push_rat(cx.a, p, q) }
            }
            _ => constant(cx, id, 0)?,
        };
        step(cx, id, K_EIGENVALUE, [f, NA, NA], [root, NA], 0)?;
        let mut at = values.len();
        while at > 0 {
            let order = exec(cx, OP_RAT_CMP, [root, values[at - 1].0, NA], id)?.0;
            if sign_of(cx.a, order) > 0 {
                break;
            }
            at -= 1;
        }
        values.insert(at, (root, m));
    }
    let mut list = |v: Vec<u32>| push_list(cx.a, &v);
    let result = list(values.iter().map(|v| v.0).collect());
    let aux = [list(values.iter().map(|v| v.1).collect()), list(rest.iter().map(|v| v.0).collect()), list(rest.iter().map(|v| v.1).collect()), poly];
    Ok((result, aux))
}

/// The solutions of (A − λI)·v = 0; `BadArg` if there is only v = 0.
pub(super) fn eigvecs(cx: &mut Cx, x: u32, value: u32, id: u32) -> R<Out> {
    let (n, _, mut cells) = view(cx, x);
    let zero = constant(cx, id, 0)?;
    for i in 0..n {
        let c = cells[i * (n + 1)];
        cells[i * (n + 1)] = if is_int(cx.a, c) && is_int(cx.a, value) {
            exec(cx, OP_SUB, [c, value, NA], id)?.0
        } else {
            let r = exec(cx, OP_RAT_SUB, [c, value, NA], id)?.0;
            demote(cx.a, r)
        };
    }
    let shifted = make(cx, n, n, &cells);
    step(cx, id, K_SHIFT, [x, value, NA], [shifted, NA], 0)?;
    let right = make(cx, n, 1, &vec![zero; n]);
    let aux = exec(cx, OP_MAT_SOLVE, [shifted, right, NA], id)?.1;
    if aux[1] == NA {
        return Err(ToolError::BadArg);
    }
    Ok((aux[1], NA4))
}
