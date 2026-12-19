//! The checker of the characteristic polynomial, eigenvalues and eigenvectors. It works the answer out again by its own method and shares only the engine's data types and constants.

use super::*;
use std::collections::BTreeMap;

/// Whether p = det(xI − A): leading coefficient 1, degree n, and equal at x = 0 … n, each modulo enough primes to make it exact.
fn charpoly(a: &Arena, m: &MView, p: &PView) -> u8 {
    let n = m.r;
    if p.es.first() != Some(&(n as u32)) || !cell_one(a, p.cs[0]) {
        return V_WRONG;
    }
    let (had, dens) = bound_bits(a, m);
    let (most, below) = pbits(a, p);
    // with every denominator cleared; x ≤ 32 adds at most 7 bits to a row, and 5n + 6 to the polynomial
    let need = (had + 7 * n as u64 + below).max(most + below + 5 * n as u64 + 6 + dens) + 2;
    let (ps, enough) = exact_primes(a, &[&m.cells, &p.cs], need);
    if ps.is_empty() {
        return V_ERROR_UNCHECKED;
    }
    let same = ps.iter().all(|&q| {
        let cells: Vec<u64> = residues_at(a, &m.cells, q).into_iter().map(|x| sb(0, x, q)).collect();
        let Some(f) = dense_res(a, p, false, q) else { return false };
        (0..=n as u64).all(|x| {
            let mut s = cells.clone();
            (0..n).for_each(|i| s[i * (n + 1)] = ad(s[i * (n + 1)], x, q));
            det_mod(&s, n, q) == f.iter().rev().fold(0, |acc, &c| ad(mm(acc, x, q), c, q))
        })
    });
    agreed(same, enough)
}

/// Whether a factor of degree 2 or more has a rational root. It has none if it has none modulo a prime that keeps its degree, and every
/// irreducible factor has such primes (Jordan's theorem). `None` if neither that nor the root search settles it.
fn has_root(a: &Arena, f: &PView) -> Option<bool> {
    let none = first_odd_primes(168).into_iter().any(|p| {
        let Some(h) = dense_res(a, f, false, p) else { return false };
        spend(3 * p as usize * h.len());
        h.last() != Some(&0) && (0..p).all(|x| h.iter().rev().fold(0, |acc, &c| (acc * x + c) % p) != 0)
    });
    if none { Some(false) } else { rational_root(a, f).filter(|&r| r) }
}

fn eigvals(a: &Arena, m: &MView, res: u32, aux: [u32; 4]) -> u8 {
    let lists = [res, aux[0], aux[1], aux[2]].map(|v| lview(a, v));
    let [Some(values), Some(times), Some(rest), Some(rest_times)] = lists else { return V_WRONG };
    let Some(poly) = pcanon(a, aux[3]) else { return V_WRONG };
    if values.len() != times.len() || rest.len() != rest_times.len() || !values.iter().all(|&x| canon_cell(a, x)) {
        return V_WRONG;
    }
    if values.windows(2).any(|w| cmp_rats(a, w[0], w[1]) != Ordering::Less) {
        return V_WRONG;
    }
    // whole numbers with no common divisor, the leading one above 0, of degree 2 or more, in order
    let mut views = Vec::new();
    for &x in &rest {
        let Some(p) = pcanon(a, x) else { return V_WRONG };
        let whole = p.cs.iter().all(|&y| is_int(a, y));
        if p.es.first().map_or(true, |&d| d < 2) || !whole || a.sign[p.cs[0] as usize] <= 0 || int_content(a, &p) != [1] {
            return V_WRONG;
        }
        views.push(p);
    }
    if views.windows(2).any(|w| cmp_factors(a, &w[0], &w[1]) != Ordering::Less) {
        return V_WRONG;
    }
    let verdict = charpoly(a, m, &poly);
    if verdict == V_WRONG {
        return V_WRONG;
    }
    // the product of all factors, over its leading coefficient, is the polynomial: exactly
    let lines = values.iter().map(|&v| {
        let (n, d) = parts(a, v);
        vec![n.neg(), d]
    });
    let factors: Vec<Vec<Big>> = lines.chain(views.iter().map(|p| pv_dense(a, p))).collect();
    let mut product = vec![Big::of_u64(1)];
    for (f, &t) in factors.iter().zip(times.iter().chain(&rest_times)) {
        let t = if is_int(a, t) && normal(a, t) { as_i128(a, t).unwrap_or(0) } else { 0 };
        if t < 1 || t > m.r as i128 {
            return V_WRONG;
        }
        for _ in 0..t {
            if product.len() + f.len() > m.r + 2 {
                return V_WRONG;
            }
            product = mul_big_poly(&product, f);
        }
    }
    let lead = product[product.len() - 1].clone();
    let mut want = vec![(Big::zero(), Big::of_u64(1)); m.r + 1];
    for (&e, &c) in poly.es.iter().zip(&poly.cs) {
        want[e as usize] = parts(a, c);
    }
    if product.len() != m.r + 1 || product.iter().zip(&want).any(|(x, (n, d))| x.mul(d) != n.mul(&lead)) {
        return V_WRONG;
    }
    // the multiplicities are right, and no other eigenvalue is rational
    let mut open = false;
    for (i, p) in views.iter().enumerate() {
        let apart = std::iter::once(coprime_views(a, p, false, p, true)).chain(views[i + 1..].iter().map(|q| coprime_views(a, p, false, q, false)));
        for fine in apart.map(|t| t.0).chain([has_root(a, p).map(|r| !r)]) {
            match fine {
                Some(true) => {}
                Some(false) => return V_WRONG,
                None => open = true,
            }
        }
    }
    if open { V_ERROR_UNCHECKED } else { verdict }
}

/// The rank of A − λI: the largest modulo any prime of an exact set, and whether that is proved.
fn rank_shifted(a: &Arena, m: &MView, value: u32) -> Option<(usize, bool)> {
    let (n, d) = frac(a, value);
    let bits = bits_of_digits(ds(a, n).len()) + d.map_or(1, |d| bits_of_digits(ds(a, d).len()));
    let (ps, enough) = exact_primes(a, &[&m.cells, &[value]], bound_bits(a, m).0 + (bits + 1) * m.r as u64 + 2);
    let mut best = None;
    for &p in &ps {
        let (mut cells, v) = (residues_at(a, &m.cells, p), cell_res(a, value, p).unwrap_or(0));
        (0..m.r).for_each(|i| cells[i * (m.r + 1)] = sb(cells[i * (m.r + 1)], v, p));
        let rank = rank_mod(&cells, m.r, m.r, p).max(best.unwrap_or(0));
        if rank == m.r {
            return Some((rank, true));
        }
        best = Some(rank);
    }
    best.map(|r| (r, enough))
}

/// Whether λ is not an eigenvalue, where that can be judged.
pub(super) fn no_eigenvalue(a: &Arena, m: &MView, value: u32) -> Option<bool> {
    match rank_shifted(a, m, value)? {
        (rank, _) if rank == m.r => Some(true),
        (_, true) => Some(false),
        _ => None,
    }
}

fn eigvecs(a: &Arena, m: &MView, value: u32, res: u32) -> u8 {
    let Some(v) = canon_view(a, res) else { return V_WRONG };
    let l = parts(a, value);
    if v.r != m.r || v.c == 0 || v.c > m.r || basis_rows(a, &v).is_none() || !product_is(a, m, &v, |i, j| frac_op(b'*', &l, &parts(a, v.cells[i * v.c + j]))) {
        return V_WRONG;
    }
    // the columns are independent; with the rank at least n − t, nothing is missing
    match rank_shifted(a, m, value) {
        Some((rank, _)) if rank + v.c >= m.r => V_PASS,
        Some((_, true)) => V_WRONG,
        _ => V_ERROR_UNCHECKED,
    }
}

pub(super) fn check(op: u16, m: &MView, args: [u32; 3], res: u32, aux: [u32; 4], a: &Arena) -> u8 {
    match op {
        OP_MAT_CHARPOLY => pcanon(a, res).map_or(V_WRONG, |p| charpoly(a, m, &p)),
        OP_MAT_EIGVALS => eigvals(a, m, res, aux),
        _ => eigvecs(a, m, args[1], res),
    }
}

/// What is known of one `MAT_CHARPOLY` call while its rows are read.
struct Char {
    n: usize,
    d: Big,
    b: u32,
    now: u32,
    /// Whether the last N is zero.
    ended: bool,
    c: Vec<Big>,
    product: [u32; 3],
}

fn ok(x: bool) -> Option<()> {
    x.then_some(())
}

/// The cells of an n × n matrix of whole numbers.
fn whole(a: &Arena, v: u32, n: usize) -> Option<Vec<Big>> {
    let m = mview(a, v).filter(|m| m.r == n && m.c == n)?;
    m.cells.iter().map(|&x| is_int(a, x).then(|| Big::of_int(a, x))).collect()
}

fn int(a: &Arena, v: u32) -> Option<Big> {
    (is_int(a, v) && normal(a, v)).then(|| Big::of_int(a, v))
}

/// The rows of kinds 55 to 57, each tied to its call's input. A run stopped early leaves fewer rows, and none of them wrong.
pub(super) fn rows_ok(a: &Arena, t: &Trace) -> bool {
    read_rows(a, t).is_some()
}

fn read_rows(a: &Arena, t: &Trace) -> Option<()> {
    let is = |i: usize, op: u16| t.kind[i] == K_CALL && t.ins[i][0] == op as u32;
    let mut calls: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut chars: BTreeMap<usize, Char> = BTreeMap::new();
    for i in 0..t.kind.len() {
        if [OP_MAT_CHARPOLY, OP_MAT_EIGVALS, OP_MAT_EIGVECS].iter().any(|&op| is(i, op)) {
            calls.insert(i, Vec::new());
        }
        let call = t.parent[i] as usize;
        let ([x, y, z], [r, s]) = (t.ins[i], t.outs[i]);
        let Some(rows) = calls.get_mut(&call) else {
            // the new rows are only ever under these calls
            ok(![K_CHAR_STEP, K_EIGENVALUE, K_SHIFT].contains(&t.kind[i]))?;
            continue;
        };
        rows.push(i);
        match t.kind[i] {
            K_CALL if is(call, OP_MAT_CHARPOLY) && x == OP_MAT_MUL as u32 => chars.get_mut(&call)?.product = [y, z, r],
            K_CHAR_STEP if t.pos[i] == 0 => {
                ok(is(call, OP_MAT_CHARPOLY) && x == t.ins[call][1] && !chars.contains_key(&call))?;
                let m = mview(a, x).filter(|m| m.r == m.c && m.r > 0 && m.r <= MAT_MAX_DIM as usize)?;
                let (scaled, d) = cleared(a, m.cells.iter().copied());
                let one: Vec<Big> = (0..m.r * m.r).map(|i| Big::of_u64((i % (m.r + 1) == 0) as u64)).collect();
                ok(int(a, y)? == d && whole(a, r, m.r)? == scaled && whole(a, s, m.r)? == one)?;
                chars.insert(call, Char { n: m.r, d, b: r, now: s, ended: false, c: Vec::new(), product: [NO_VALUE; 3] });
            }
            K_CHAR_STEP => {
                let c = chars.get_mut(&call)?;
                let (n, k) = (c.n, c.c.len() + 1);
                ok(t.pos[i] as usize == k && k <= n && z == c.now && c.product == [c.b, c.now, x])?;
                let mut cells = whole(a, x, n)?;
                let trace = (0..n).fold(Big::zero(), |acc, i| acc.add(&cells[i * (n + 1)]));
                let value = int(a, r)?;
                (0..n).for_each(|i| cells[i * (n + 1)] = cells[i * (n + 1)].add(&value));
                ok(int(a, y)? == trace && value.mul(&Big::of_u64(k as u64)) == trace.neg() && whole(a, s, n)? == cells)?;
                c.ended = cells.iter().all(|x| x.is_zero());
                c.now = s;
                c.c.push(value);
            }
            K_SHIFT => {
                ok(is(call, OP_MAT_EIGVECS) && [x, y] == t.ins[call][1..] && mcell_ok(a, y))?;
                let (m, v, l) = (mview(a, x)?, mview(a, r)?, parts(a, y));
                ok([m.c, v.r, v.c] == [m.r; 3])?;
                ok((0..m.cells.len()).all(|k| {
                    let old = parts(a, m.cells[k]);
                    let want = if k % (m.r + 1) == 0 { frac_op(b'-', &old, &l) } else { old };
                    let got = parts(a, v.cells[k]);
                    want.0.mul(&got.1) == got.0.mul(&want.1)
                }))?;
            }
            K_EIGENVALUE => {
                // q·root + c = 0
                let f = psmall(a, x).filter(|f| f.es.first() == Some(&1) && f.cs.iter().all(|&c| is_int(a, c)))?;
                ok(is(call, OP_MAT_EIGVALS) && canon_cell(a, r))?;
                let (n, d) = parts(a, r);
                let last = f.cs.get(1).map_or(Big::zero(), |&c| Big::of_int(a, c));
                ok(Big::of_int(a, f.cs[0]).mul(&n).add(&last.mul(&d)).is_zero())?;
            }
            _ => {}
        }
    }
    // a finished call has all its rows, and its answer is theirs
    for (&call, rows) in calls.iter().filter(|c| t.outs[*c.0][0] != NO_VALUE) {
        let (arg, answer) = (t.ins[call][1], t.outs[call][0]);
        let only = |kind: u16, op: u16| {
            let mut found = rows.iter().copied().filter(|&i| t.kind[i] == kind && (kind != K_CALL || is(i, op)));
            found.next().filter(|_| found.next().is_none())
        };
        if is(call, OP_MAT_CHARPOLY) {
            let (m, p) = (mview(a, arg)?, psmall(a, answer)?);
            if m.r == 0 {
                continue;
            }
            let c = chars.get(&call)?;
            ok(c.ended && c.c.len() == m.r)?;
            let mut power = Big::of_u64(1);
            for (k, c_k) in c.c.iter().enumerate() {
                power = power.mul(&c.d);
                let at = p.es.iter().position(|&e| e as usize == m.r - 1 - k);
                let (n, d) = at.map_or((Big::zero(), Big::of_u64(1)), |at| parts(a, p.cs[at]));
                ok(n.mul(&power) == c_k.mul(&d))?;
            }
        } else if is(call, OP_MAT_EIGVALS) {
            let (poly, factor) = (only(K_CALL, OP_MAT_CHARPOLY)?, only(K_CALL, OP_POLY_FACTOR)?);
            ok(t.ins[poly][1] == arg && t.ins[factor][1] == t.outs[poly][0])?;
            let linear = lview(a, t.outs[factor][0])?.into_iter().filter(|&f| psmall(a, f).is_some_and(|f| f.es.first() == Some(&1)));
            let roots: Vec<usize> = rows.iter().copied().filter(|&i| t.kind[i] == K_EIGENVALUE).collect();
            ok(linear.eq(roots.iter().map(|&i| t.ins[i][0])))?;
            let mut values: Vec<u32> = roots.iter().map(|&i| t.outs[i][0]).collect();
            values.sort_by(|&x, &y| cmp_rats(a, x, y));
            ok(values == lview(a, answer)?)?;
        } else {
            let (shift, solve) = (only(K_SHIFT, 0)?, only(K_CALL, OP_MAT_SOLVE)?);
            let right = mview(a, t.ins[solve][2])?;
            ok(t.ins[solve][1] == t.outs[shift][0] && right.c == 1 && right.cells.iter().all(|&x| cell_zero(a, x)))?;
        }
    }
    Some(())
}
