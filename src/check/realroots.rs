//! The checker of `POLY_REALROOTS`. It works the answer out again by its own method and shares only the engine's data types and constants.
//! - **The answer** (`check_realroots`) is proved without any Sturm sequence: p is f's square-free part, each interval's ends have
//! opposite signs, and p has as many real roots as there are intervals, by Descartes' rule of signs with Vincent's bisection.
//! - **The trace** (`rows_ok`): every term, sign, count and interval recomputed exactly; the tree of intervals complete; and its isolated
//! intervals are the answer's. How a split point was chosen is not recomputed: any point strictly inside that is not a root is right.

use super::*;
use std::collections::BTreeMap;

/// The caps by tier, restated.
pub(super) const TIERS_INT: [u32; 3] = [7, 5, 4];
pub(super) const TIERS_RAT: [u32; 3] = [4, 3, 2];

/// pp(f), dense, lowest degree first, lc > 0.
fn pp_dense(a: &Arena, f: &PView) -> Vec<Big> {
    let mut g = vec![Big::zero(); f.es.first().copied().unwrap_or(0) as usize + 1];
    for (e, neg, l) in pp_int_terms(a, f) {
        g[e as usize] = Big { neg, mag: l };
    }
    bp_pp(g)
}

/// The square-free part of a primitive g.
fn radical(g: &[Big]) -> Vec<Big> {
    if g.len() <= 1 {
        return vec![Big::of_u64(1)];
    }
    bp_pp(bp_div_exact(g, &bp_gcd(g, &bp_deriv(g))))
}

fn sign(x: &Big) -> i8 {
    if x.is_zero() {
        0
    } else if x.neg {
        -1
    } else {
        1
    }
}

/// The sign of f at the rational (or integer) row x.
fn sign_at(a: &Arena, f: &[Big], x: u32) -> i8 {
    let (n, d) = frac(a, x);
    let (n, d) = (Big::of_int(a, n), d.map_or(Big::of_u64(1), |d| Big::of_int(a, d)));
    let mut acc = Big::zero();
    let mut w = Big::of_u64(1);
    for c in f.iter().rev() {
        acc = acc.mul(&n).add(&c.mul(&w));
        w = w.mul(&d);
    }
    sign(&acc)
}

/// Sign changes, zeros dropped.
fn changes(v: &[Big]) -> usize {
    let s: Vec<i8> = v.iter().map(sign).filter(|&x| x != 0).collect();
    s.windows(2).filter(|w| w[0] != w[1]).count()
}

/// f(x + 1).
fn shift1(f: &[Big]) -> Vec<Big> {
    let mut v = f.to_vec();
    for i in 0..v.len() {
        for j in (i..v.len() - 1).rev() {
            v[j] = v[j].add(&v[j + 1]);
        }
    }
    v
}

fn times_pow2(x: &Big, k: usize) -> Big {
    let mut mag = x.mag.clone();
    shl_limbs(&mut mag, k as u64);
    trim(&mut mag);
    Big { neg: x.neg, mag }
}

/// The real roots of a square-free f in the open interval (0, 1): Descartes' rule on (x + 1)ⁿ·f(1/(x + 1)), halving while it says 2 or
/// more. It ends because f is square-free (the two-circle theorem). A root at an end gives a zero coefficient, which is not counted.
fn roots_01(f: Vec<Big>) -> usize {
    let mut total = 0;
    let mut stack = vec![f];
    while let Some(f) = stack.pop() {
        let rev: Vec<Big> = f.iter().rev().cloned().collect();
        let v = changes(&shift1(&rev));
        if v < 2 {
            total += v;
            continue;
        }
        // 2ⁿ·f(x/2), and the same moved by 1 for the right half
        let n = f.len() - 1;
        let h: Vec<Big> = f.iter().enumerate().map(|(i, c)| times_pow2(c, n - i)).collect();
        let r = shift1(&h);
        total += r[0].is_zero() as usize; // the middle is a root
        stack.push(h);
        stack.push(r);
    }
    total
}

/// The number of real roots of a square-free f.
fn real_roots(f: &[Big]) -> usize {
    let zero = f[0].is_zero() as usize;
    let f = &f[zero..];
    if f.len() <= 1 {
        return zero;
    }
    // Cauchy: every root has |x| < 1 + M/|lc| < 2^b
    let bits = |x: &Big| x.mag.len() * 32 - x.mag.last().map_or(0, |m| m.leading_zeros() as usize);
    let m = f[..f.len() - 1].iter().map(bits).max().unwrap();
    let b = (m + 2).saturating_sub(bits(&f[f.len() - 1])).max(1);
    let side = |neg: bool| -> usize {
        let g: Vec<Big> = f
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let c = times_pow2(c, b * i);
                if neg && i % 2 == 1 {
                    c.neg()
                } else {
                    c
                }
            })
            .collect();
        roots_01(g)
    };
    zero + side(false) + side(true)
}

/// The answer's certificate. Each step needs the one before: the count ends only on a square-free p.
pub(super) fn check_realroots(a: &Arena, f: &PView, res: u32, aux: [u32; 4]) -> u8 {
    let (Some(lo), Some(hi)) = (lview(a, res), lview(a, aux[0])) else { return V_WRONG };
    let Some(p) = pcanon(a, aux[1]) else { return V_WRONG };
    // 1. the shape, and p the square-free part of f
    if lo.len() != hi.len() || p.cs.is_empty() || !p.cs.iter().all(|&c| is_int(a, c)) {
        return V_WRONG;
    }
    if !lo.iter().chain(&hi).all(|&x| mcell_ok(a, x) && ccanon(a, x)) {
        return V_WRONG;
    }
    let pd = pv_dense(a, &p);
    if pd != radical(&pp_dense(a, f)) {
        return V_WRONG;
    }
    // 2. a_i < b_i ≤ a_{i+1}, and a sign change across each interval
    for i in 0..lo.len() {
        if cmp_rats(a, lo[i], hi[i]) != Ordering::Less || (i > 0 && cmp_rats(a, hi[i - 1], lo[i]) == Ordering::Greater) {
            return V_WRONG;
        }
        if sign_at(a, &pd, lo[i]) * sign_at(a, &pd, hi[i]) != -1 {
            return V_WRONG;
        }
    }
    // 3. no other real root, so exactly one in each
    if real_roots(&pd) == lo.len() {
        V_PASS
    } else {
        V_WRONG
    }
}

// ------------------------------------------------------------------ the trace

/// lc(b)^(d+1)·a mod b, the full pseudo-remainder with its sign (d = deg a − deg b ≥ 0).
fn signed_prem(a: &[Big], b: &[Big]) -> Vec<Big> {
    let (n, lb) = (b.len() - 1, &b[b.len() - 1]);
    let mut r = a.to_vec();
    while r.len() > n {
        let top = r.pop().unwrap().neg();
        for x in r.iter_mut() {
            *x = x.mul(lb);
        }
        let sh = r.len() - n;
        for j in 0..n {
            r[sh + j] = r[sh + j].add(&b[j].mul(&top));
        }
    }
    bp_trim(r)
}

/// An end the walk expects: an arena row, or ±10^e (a start).
#[derive(Clone, Copy)]
enum End {
    Row(u32),
    Pow(i64, bool),
}

impl End {
    fn is(&self, a: &Arena, v: u32) -> bool {
        match *self {
            End::Row(r) => r == v,
            End::Pow(e, neg) => {
                let (n, d) = frac(a, v);
                let ten = |x: u32, k: i64| {
                    let s = ds(a, x);
                    s.len() as i64 == k + 1 && s[k as usize] == 1 && s[..k as usize].iter().all(|&c| c == 0)
                };
                (a.sign[n as usize] < 0) == neg && ten(n, e.max(0)) && d.map_or(e >= 0, |d| ten(d, (-e).max(0)))
            }
        }
    }
}

/// One `POLY_REALROOTS` call's rows.
struct Walk<'a> {
    a: &'a Arena,
    t: &'a Trace,
    /// one past the call's last row
    end: usize,
    /// the call has a result, so nothing may be unfinished
    done: bool,
    seq: Vec<(u32, Vec<Big>)>,
    /// The sign variation at each point seen
    v: BTreeMap<u32, u32>,
}

impl Walk<'_> {
        /// The rows of the kinds directly under row i.
    fn under(&self, i: usize) -> Vec<usize> {
        let t = self.t;
        let mut out = Vec::new();
        for j in i + 1..self.end {
            spend(1);
            if t.parent[j] == NO_PARENT || (t.parent[j] as usize) < i {
                break;
            }
            if t.parent[j] as usize == i && (K_STURM_SEQ..=K_SPLIT_POINT).contains(&t.kind[j]) {
                out.push(j);
            }
        }
        out
    }

    fn poly(&self, v: u32) -> Option<Vec<Big>> {
        let p = psmall(self.a, v)?;
        if p.cs.is_empty() || !p.cs.iter().all(|&c| (c as usize) < self.a.kind.len() && is_int(self.a, c)) {
            return None;
        }
        Some(pv_dense(self.a, &p))
    }

    fn point(&self, v: u32) -> bool {
        (v as usize) < self.a.kind.len() && mcell_ok(self.a, v)
    }

    /// The sequence's rows, in order. `None` is wrong; `Some(false)` unfinished.
    fn sequence(&mut self, rows: &[usize], f: &[Big]) -> Option<bool> {
        let t = self.t;
        for (k, &i) in rows.iter().enumerate() {
            let (ins, outs) = (t.ins[i], t.outs[i]);
            if t.pos[i] as usize != k {
                return None;
            }
            if k == 0 {
                if outs[0] == NO_VALUE {
                    return Some(false);
                }
                let (s0, s1) = (self.poly(outs[0])?, self.poly(outs[1])?);
                if s0 != f || s1 != bp_deriv(f) {
                    return None;
                }
                self.seq = vec![(outs[0], s0), (outs[1], s1)];
                continue;
            }
            let n = self.seq.len();
            if n != k + 1 || self.seq[n - 1].1.len() <= 1 {
                return None;
            }
            let (x, y) = (&self.seq[n - 2].1, &self.seq[n - 1].1);
            let gap = x.len() - y.len();
            let minus = y[y.len() - 1].neg && gap % 2 == 0;
            if ins[0] as usize != gap || ins[1] != if minus { 2 } else { 1 } {
                return None;
            }
            if ins[2] == 0 {
                return Some(false);
            }
            let r = signed_prem(x, y);
            if ins[2] == 2 {
                // a zero remainder ends the sequence
                return if r.is_empty() && k + 1 == rows.len() && outs[0] == NO_VALUE { Some(true) } else { None };
            }
            let next = self.poly(outs[0])?;
            if !self.point(outs[1]) || !is_int(self.a, outs[1]) {
                return None;
            }
            let beta = Big::of_int(self.a, outs[1]);
            let lhs: Vec<Big> = next.iter().map(|c| c.mul(&beta)).collect();
            let rhs: Vec<Big> = if minus { r } else { r.into_iter().map(|c| c.neg()).collect() };
            if ins[2] != 1 || sign(&beta) != 1 || lhs != rhs {
                return None;
            }
            self.seq.push((outs[0], next));
        }
        Some(self.seq.last().is_some_and(|s| s.1.len() <= 1))
    }

    /// A `K_STURM_VAR` row: `None` wrong, `Some(None)` unfinished, `Some(Some(None))` a root, else its sign variation.
    fn variation(&mut self, i: usize) -> Option<Option<Option<u32>>> {
        let t = self.t;
        let (x, out) = (t.ins[i][0], t.outs[i][0]);
        if t.kind[i] != K_STURM_VAR || !self.point(x) {
            return None;
        }
        let rows = self.under(i);
        let (mut last, mut v) = (0i8, 0u32);
        for (k, &j) in rows.iter().enumerate() {
            let code = t.outs[j][0];
            if t.kind[j] != K_STURM_SIGN || k >= self.seq.len() || t.ins[j] != [x, k as u32, self.seq[k].0] {
                return None;
            }
            if code == NO_VALUE {
                return if self.done { None } else { Some(None) };
            }
            let s = sign_at(self.a, &self.seq[k].1, x);
            if code != [2, 0, 1][(s + 1) as usize] {
                return None;
            }
            if k == 0 && s == 0 {
                return if t.pos[i] == 1 && rows.len() == 1 && out == NO_VALUE { Some(Some(None)) } else { None };
            }
            if s != 0 {
                v += (last != 0 && s != last) as u32;
                last = s;
            }
        }
        if out == NO_VALUE && t.pos[i] == 0 {
            return if self.done { None } else { Some(None) };
        }
        if t.pos[i] != 0 || rows.len() != self.seq.len() || out != v {
            return None;
        }
        self.v.insert(x, v);
        Some(Some(Some(v)))
    }

    /// The intervals, walked left to right as a tree. Returns the isolated ones; `None` is wrong.
    fn intervals(&mut self, rows: &[usize], starts: Vec<(End, End)>) -> Option<Vec<(u32, u32)>> {
        let t = self.t;
        let mut stack: Vec<(End, End)> = starts.into_iter().rev().collect();
        let mut found = Vec::new();
        for &i in rows {
            let [x, y, count] = t.ins[i];
            let (l, r) = stack.pop()?;
            if t.kind[i] != K_ROOT_INTERVAL || !self.point(x) || !self.point(y) || !l.is(self.a, x) || !r.is(self.a, y) {
                return None;
            }
            if self.v.get(&x)?.checked_sub(*self.v.get(&y)?) != Some(count) {
                return None;
            }
            // the points tried, in order: rejected ones are roots, the last one is taken
            let mut taken = None;
            for j in self.under(i) {
                if t.kind[j] == K_NEWTON_POINT {
                    continue;
                }
                if t.kind[j] != K_SPLIT_POINT || taken.is_some() {
                    return None;
                }
                let (m, state) = (t.ins[j][0], t.outs[j][0]);
                let ev = self.under(j);
                let v = match ev[..] {
                    [] => None,
                    [e] if t.ins[e][0] == m => self.variation(e)?,
                    _ => return None,
                };
                match (state, v) {
                    (0, _) if !self.done => {}
                    (1, Some(Some(_))) => taken = Some(m),
                    (2, Some(None)) => {}
                    _ => return None,
                }
            }
            match (t.pos[i], count, taken) {
                (0, _, _) if !self.done => {}
                (1, 0, None) => {}
                (2, 1, None) => found.push((x, y)),
                (3, 2.., Some(m)) => {
                    if t.outs[i][0] != m || cmp_rats(self.a, x, m) != Ordering::Less || cmp_rats(self.a, m, y) != Ordering::Less {
                        return None;
                    }
                    stack.push((End::Row(m), r));
                    stack.push((l, End::Row(m)));
                }
                _ => return None,
            }
        }
        if self.done && !stack.is_empty() {
            return None;
        }
        Some(found)
    }

    /// The whole call, `f` = pp(input), `aux` the call record's when it has one.
    fn call(&mut self, r: usize, f: &[Big], aux: Option<[u32; 4]>) -> Option<()> {
        let t = self.t;
        let rows = self.under(r);
        let cut = |k: u16| move |&&i: &&usize| t.kind[i] == k;
        let n_seq = rows.iter().take_while(cut(K_STURM_SEQ)).count();
        let (seq, rest) = rows.split_at(n_seq);
        let answer = |w: &Walk, found: &[(u32, u32)]| -> Option<()> {
            if !w.done {
                return Some(());
            }
            let (lo, hi) = (lview(w.a, t.outs[r][0])?, lview(w.a, t.outs[r][1])?);
            let same = |x: u32, y: u32| mcell_ok(w.a, y) && cmp_rats(w.a, x, y) == Ordering::Equal;
            let ok = lo.len() == found.len() && hi.len() == found.len() && found.iter().enumerate().all(|(i, &(x, y))| same(x, lo[i]) && same(y, hi[i]));
            ok.then_some(())
        };
        if f.len() <= 1 {
            return if rows.is_empty() { answer(self, &[]) } else { None };
        }
        if !self.sequence(seq, f)? || rest.is_empty() {
            return if self.done || !rest.is_empty() { None } else { Some(()) };
        }
        // the bounds, from p's digit counts
        let b = rest[0];
        let p = radical(f);
        if t.kind[b] != K_ROOT_BOUND || self.poly(t.ins[b][0])? != p || aux.is_some_and(|x| self.done && !same_poly(self.a, x[1], t.ins[b][0])) {
            return None;
        }
        let pv = pview(self.a, t.ins[b][0])?;
        let len = |c: u32| ds(self.a, c).len();
        let (first, last) = (pv.cs[0], pv.cs[pv.cs.len() - 1]);
        let bound = |lead: u32, rest: &[u32]| (rest.iter().map(|&c| len(c)).max().unwrap() + 2).saturating_sub(len(lead)).max(1) as u32;
        let many = pv.cs.len() > 1;
        let (l, h) = if many { (bound(last, &pv.cs[..pv.cs.len() - 1]), bound(first, &pv.cs[1..])) } else { (0, 0) };
        if t.outs[b] != [l, h] {
            return None;
        }
        let (l, h) = (-(l as i64), h as i64);
        let mut starts = Vec::new();
        if many {
            starts.push((End::Pow(h, true), End::Pow(l, true)));
        }
        if p[0].is_zero() {
            starts.push((End::Pow(l, true), End::Pow(l, false)));
        }
        if many {
            starts.push((End::Pow(l, false), End::Pow(h, false)));
        }
        // the sign variation at the starts' ends, then the intervals
        let rest = &rest[1..];
        let n_var = rest.iter().take_while(cut(K_STURM_VAR)).count();
        for &i in &rest[..n_var] {
            match self.variation(i)? {
                Some(Some(_)) => {}
                None if !self.done => {}
                _ => return None,
            }
        }
        let found = self.intervals(&rest[n_var..], starts)?;
        answer(self, &found)
    }
}

/// Every `POLY_REALROOTS` call's rows in the trace; a row of the kinds outside such a call is wrong.
pub(super) fn rows_ok(a: &Arena, t: &Trace, c: &Calls) -> bool {
    let rows = t.kind.len();
    let mut i = 0;
    while i < rows {
        if (K_STURM_SEQ..=K_SPLIT_POINT).contains(&t.kind[i]) {
            return false;
        }
        if t.kind[i] != K_CALL || t.ins[i][0] != OP_POLY_REALROOTS as u32 {
            i += 1;
            continue;
        }
        let end = (i + 1..rows).find(|&j| t.parent[j] == NO_PARENT || (t.parent[j] as usize) < i).unwrap_or(rows);
        // a row of these kinds whose parent is not one of them, or the call, belongs to nothing the walk reads
        spend(end - i);
        for j in i + 1..end {
            let want = match t.kind[j] {
                K_STURM_SEQ | K_ROOT_BOUND | K_ROOT_INTERVAL => K_CALL,
                K_STURM_SIGN => K_STURM_VAR,
                K_NEWTON_POINT | K_SPLIT_POINT => K_ROOT_INTERVAL,
                K_STURM_VAR if t.parent[j] as usize != i => K_SPLIT_POINT,
                _ => continue,
            };
            let par = t.parent[j] as usize;
            if t.kind[par] != want || (want == K_CALL && par != i) {
                return false;
            }
        }
        let f = t.ins[i][1];
        if let Some(fv) = psmall(a, f).filter(|f| !f.cs.is_empty()) {
            let aux = (0..c.opcode.len()).find(|&k| c.first_step[k] as usize == i).map(|k| c.aux[k]);
            let done = t.outs[i][0] != NO_VALUE;
            let mut w = Walk { a, t, end, done, seq: Vec::new(), v: BTreeMap::new() };
            if w.call(i, &pp_dense(a, &fv), aux).is_none() {
                return false;
            }
        } else if (i + 1..end).any(|j| (K_STURM_SEQ..=K_SPLIT_POINT).contains(&t.kind[j])) {
            return false; // a refused input has no such rows
        }
        i = end;
    }
    true
}
