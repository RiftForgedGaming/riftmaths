//! `POLY_REALROOTS(f)` over Q, f ≠ 0: every distinct real root of f in an open rational
//! interval of its own. Result: the list of left ends, increasing; `aux[0]` the right ends; `aux[1]` p, the square-free part of f
//! (primitive, lc > 0). No end is a root; multiplicities come from `POLY_SQFREE`, exact rational roots from `POLY_RATROOTS`.
//!
//! 1. **The signed sequence** (Sturm-Habicht): S₀ = pp(f), S₁ = S₀′, S_{i+1} = −σ·prem(S_{i−1}, S_i)/β, σ = sign(lc S_i)^(d+1), β > 0
//! the subresultant divisor. Each term is a positive multiple of minus the remainder, which Sturm's theorem needs.
//! 2. **The starts:** powers of ten from p's digit counts, so that 10^lo < |x| < 10^hi for every root but 0.
//! 3. **The splits** (decimal, because `MUL` skips the zero digits of its second factor: the power of ten always goes second):
//! the second point of an attempt; else a power of ten inside; else an attempt, two points around one Newton step on p′; else
//! the point nearest the middle. `N`, the extra decimals of an attempt, doubles while the roots stay together between its two
//! points and returns to 1 after a failure, which is always followed by a split of another kind. So it ends.
//!
//! The answer is checked without any of this (`check::realroots`), and no choice of split point can make a wrong answer pass.

use super::*;
use crate::engine::sc;
use crate::trace::{K_NEWTON_POINT, K_ROOT_BOUND, K_ROOT_INTERVAL, K_SPLIT_POINT, K_STURM_SEQ, K_STURM_SIGN, K_STURM_VAR};
use std::cmp::Ordering;

/// `POLY_REALROOTS`' largest degree by tier (d ≤ 5, ≤ 10, > 10), with integer arguments and with any rational coefficient.
pub const REALROOTS_CAPS_INT: [u32; 3] = [7, 5, 4];
pub const REALROOTS_CAPS_RAT: [u32; 3] = [4, 3, 2];

pub fn realroots_cap(digits: u32, rational: bool) -> u32 {
    let c = if rational { REALROOTS_CAPS_RAT } else { REALROOTS_CAPS_INT };
    tier(digits, c[0], c[1], c[2])
}

/// A point ±m/10^k: `m` its size's numerator, `s` the signed numerator, `v` the value the rows show, `var` V there.
#[derive(Clone, Copy)]
struct Pt {
    m: u32,
    k: u32,
    s: u32,
    v: u32,
    var: u32,
}

/// An interval on one side of 0, its ends by size (`lo` nearer 0), with the state of its splitting.
struct Side {
    lo: Pt,
    hi: Pt,
    neg: bool,
    /// N, the extra decimals of the next attempt
    grow: u32,
    /// the second point of an attempt under way, as (m, k)
    up: Option<(u32, u32)>,
    /// the last attempt failed: no attempt at this split
    plain: bool,
}

enum Item {
    /// (−10^lo, 10^lo), which holds the root 0
    Zero(Pt, Pt),
    Side(Side),
}

/// How the taken split point was found, which decides the next state.
enum How {
    Other,
    /// the lower point of an attempt; its upper one is (m, k)
    Low(u32, u32),
    /// an attempt's upper point (after the lower one, or alone)
    Up,
}

struct Rr {
    id: u32,
    seq: Vec<u32>,
    /// p′ and p″, formed at the first attempt
    d1: u32,
    d2: u32,
    pows: BTreeMap<u32, u32>,
}

fn len10(cx: &Cx, v: u32) -> u32 {
    cx.a.len[v as usize]
}

/// x·y with the factor of fewer non-zero digits second.
fn smul(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<u32> {
    let nz = |cx: &Cx, v: u32| digits_of(cx.a, v).iter().filter(|&&d| d != 0).count();
    let args = if nz(cx, y) > nz(cx, x) { [y, x, NA] } else { [x, y, NA] };
    Ok(exec(cx, OP_MUL, args, parent)?.0)
}

impl Rr {
    /// 10^e, formed once.
    fn pow10(&mut self, cx: &mut Cx, e: u32, parent: u32) -> R<u32> {
        if let Some(&v) = self.pows.get(&e) {
            return Ok(v);
        }
        let v = if e <= 1 {
            constant(cx, parent, if e == 0 { 1 } else { 10 })?
        } else {
            let below = self.pows.range(1..e).next_back().map(|(&k, &v)| (k, v));
            match below.and_then(|(k, v)| self.pows.get(&(e - k)).map(|&w| (v, w))) {
                Some((x, y)) => exec(cx, OP_MUL, [x, y, NA], parent)?.0,
                None => {
                    let ten = self.pow10(cx, 1, parent)?;
                    let ev = constant(cx, parent, e)?;
                    exec(cx, OP_POW, [ten, ev, NA], parent)?.0
                }
            }
        };
        self.pows.insert(e, v);
        Ok(v)
    }

    /// m·10^e.
    fn up10(&mut self, cx: &mut Cx, m: u32, e: u32, parent: u32) -> R<u32> {
        if e == 0 {
            return Ok(m);
        }
        let t = self.pow10(cx, e, parent)?;
        Ok(exec(cx, OP_MUL, [m, t, NA], parent)?.0)
    }

    /// The order of x = m/10^k against y, both positive or x ≤ 0, by one traced `SUB`.
    fn cmp(&mut self, cx: &mut Cx, x: (u32, u32), y: (u32, u32), parent: u32) -> R<Ordering> {
        let k = x.1.max(y.1);
        let a = self.up10(cx, x.0, k - x.1, parent)?;
        let b = self.up10(cx, y.0, k - y.1, parent)?;
        Ok(int_cmp(cx, a, b, parent)?.cmp(&0))
    }

    fn point(&mut self, cx: &mut Cx, m: u32, k: u32, neg: bool, parent: u32) -> R<Pt> {
        let s = if neg { negate(cx, parent, m)? } else { m };
        let v = if k == 0 {
            s
        } else {
            let d = self.pow10(cx, k, parent)?;
            push_rat(cx.a, s, d)
        };
        Ok(Pt { m, k, s, v, var: NA })
    }

    /// The point ±10^e with its V (a start; no root of p has that size).
    fn start(&mut self, cx: &mut Cx, e: i64, neg: bool) -> R<Pt> {
        let id = self.id;
        let m = self.pow10(cx, e.max(0) as u32, id)?;
        let mut pt = self.point(cx, m, (-e).max(0) as u32, neg, id)?;
        pt.var = self.variation(cx, pt, id)?.ok_or(ToolError::BadArg)?;
        Ok(pt)
    }

    /// 10^(kn)·f(s/10^k), n = deg f, by Horner.
    fn horner(&mut self, cx: &mut Cx, f: u32, s: u32, k: u32, parent: u32) -> R<u32> {
        let terms = view(cx.a, f);
        let n = terms[0].0;
        let mut acc = terms[0].1;
        let mut next = 1usize;
        for e in (0..n).rev() {
            acc = smul(cx, acc, s, parent)?;
            if next < terms.len() && terms[next].0 == e {
                let w = self.up10(cx, terms[next].1, k * (n - e), parent)?;
                acc = exec(cx, OP_ADD, [acc, w, NA], parent)?.0;
                next += 1;
            }
        }
        Ok(acc)
    }

    /// V(x): the sign changes of the sequence at x, zeros dropped (a `K_STURM_VAR` row); `None` when x is a root of f.
    fn variation(&mut self, cx: &mut Cx, x: Pt, parent: u32) -> R<Option<u32>> {
        let row = step(cx, parent, K_STURM_VAR, [x.v, NA, NA], [NA, NA], 0)?;
        let (mut last, mut v) = (0i8, 0u32);
        for i in 0..self.seq.len() {
            let f = self.seq[i];
            let sr = step(cx, row, K_STURM_SIGN, [x.v, i as u32, f], [NA, NA], 0)?;
            let val = if degree(cx.a, f) == 0 { poly_coefs(cx.a, f)[0] } else { self.horner(cx, f, x.s, x.k, sr)? };
            let sg = sign_of(cx.a, val);
            cx.t.outs[sr as usize][0] = sc(sg);
            if i == 0 && sg == 0 {
                cx.t.pos[row as usize] = 1;
                return Ok(None);
            }
            if sg != 0 {
                v += (last != 0 && sg != last) as u32;
                last = sg;
            }
        }
        cx.t.outs[row as usize][0] = v;
        Ok(Some(v))
    }

    /// Tries ±m/10^k as the split point of the interval row (a `K_SPLIT_POINT` row); `None` when it is a root.
    fn try_point(&mut self, cx: &mut Cx, m: u32, k: u32, neg: bool, rule: u32, row: u32) -> R<Option<Pt>> {
        let r = step(cx, row, K_SPLIT_POINT, [NA, rule, NA], [0, NA], 0)?;
        let mut pt = self.point(cx, m, k, neg, r)?;
        cx.t.ins[r as usize][0] = pt.v;
        let v = self.variation(cx, pt, r)?;
        cx.t.outs[r as usize][0] = if v.is_some() { 1 } else { 2 };
        Ok(v.map(|v| {
            pt.var = v;
            pt
        }))
    }

    /// One Newton step on p′ from m₀/10^k₀ (size), rounded to g decimals, a tie upwards: its numerator. `None` when p″ is 0 there.
    fn newton(&mut self, cx: &mut Cx, p: u32, x: (u32, u32), neg: bool, g: u32, row: u32) -> R<Option<u32>> {
        if self.d1 == NA {
            self.d1 = exec_nested(cx, OP_POLY_DERIV, [p, NA, NA], row)?.0;
            self.d2 = exec_nested(cx, OP_POLY_DERIV, [self.d1, NA, NA], row)?.0;
        }
        let r = step(cx, row, K_NEWTON_POINT, [NA, NA, NA], [NA, NA], 0)?;
        let pt = self.point(cx, x.0, x.1, neg, r)?;
        let d1 = self.horner(cx, self.d1, pt.s, pt.k, r)?;
        let d2 = self.horner(cx, self.d2, pt.s, pt.k, r)?;
        cx.t.ins[r as usize] = [pt.v, d1, d2];
        if sign_of(cx.a, d2) == 0 {
            return Ok(None);
        }
        // t = (m₀·p″ ∓ p′)/(10^k₀·p″), the sign by the side of 0
        let a = smul(cx, x.0, d2, r)?;
        let mut num = exec(cx, if neg { OP_ADD } else { OP_SUB }, [a, d1, NA], r)?.0;
        let mut den = d2;
        if sign_of(cx.a, den) < 0 {
            num = negate(cx, r, num)?;
            den = negate(cx, r, den)?;
        }
        let num = self.up10(cx, num, g - x.1, r)?;
        let (mut q, aux) = exec(cx, OP_DIVMOD, [num, den, NA], r)?;
        let twice = exec(cx, OP_ADD, [aux[0], aux[0], NA], r)?.0;
        if int_cmp(cx, twice, den, r)? >= 0 {
            let one = constant(cx, r, 1)?;
            q = exec(cx, OP_ADD, [q, one, NA], r)?.0;
        }
        cx.t.outs[r as usize] = [q, g];
        Ok(Some(q))
    }

    /// The split point of an interval holding two or more roots.
    fn split(&mut self, cx: &mut Cx, p: u32, it: &mut Side, row: u32) -> R<(Pt, How)> {
        let (lo, hi, neg) = (it.lo, it.hi, it.neg);
        // 1. the second point of an attempt
        if let Some((m, k)) = it.up.take() {
            if self.cmp(cx, (m, k), (hi.m, hi.k), row)? == Ordering::Less {
                if let Some(x) = self.try_point(cx, m, k, neg, 1, row)? {
                    return Ok((x, How::Up));
                }
                it.plain = true;
            } else {
                it.grow *= 2; // the interval's own end closes the bracket
            }
        }
        // 2. the powers of ten strictly inside, from the digit counts: the middle exponent, then the nearest others
        let el = len10(cx, lo.m) as i64 - lo.k as i64;
        let mut eh = len10(cx, hi.m) as i64 - 1 - hi.k as i64;
        let hd = digits_of(cx.a, hi.m);
        if hd[hd.len() - 1] == 1 && hd[..hd.len() - 1].iter().all(|&d| d == 0) {
            eh -= 1; // hi is itself a power of ten
        }
        if el <= eh {
            let mid = (el + eh).div_euclid(2);
            let mut es: Vec<i64> = (el..=eh).collect();
            es.sort_by_key(|&e| ((e - mid).abs(), e));
            for e in es {
                let m = self.pow10(cx, e.max(0) as u32, row)?;
                if let Some(x) = self.try_point(cx, m, (-e).max(0) as u32, neg, 2, row)? {
                    return Ok((x, How::Other));
                }
            }
        }
        // K: the least K ≥ 0 with 10^−K at most the width; the point nearest the middle has K + 1 decimals
        let k = lo.k.max(hi.k);
        let a = self.up10(cx, lo.m, k - lo.k, row)?;
        let b = self.up10(cx, hi.m, k - hi.k, row)?;
        let w = exec(cx, OP_SUB, [b, a, NA], row)?.0;
        let sum = exec(cx, OP_ADD, [a, b, NA], row)?.0;
        let wide = (k + 1).saturating_sub(len10(cx, w));
        let mut dec = wide + 1;
        let mut m0 = self.middle(cx, sum, k, dec, row)?;
        // 3. an attempt: the points one unit below and above the rounded Newton step
        if !it.plain {
            let g = wide + it.grow;
            if let Some(m) = self.newton(cx, p, (m0, dec), neg, g, row)? {
                let one = constant(cx, row, 1)?;
                let up = exec(cx, OP_ADD, [m, one, NA], row)?.0;
                if sign_of(cx.a, up) > 0 && self.cmp(cx, (up, g), (lo.m, lo.k), row)? == Ordering::Greater {
                    let dn = exec(cx, OP_SUB, [m, one, NA], row)?.0;
                    let low = sign_of(cx.a, dn) > 0 && self.cmp(cx, (dn, g), (lo.m, lo.k), row)? == Ordering::Greater;
                    let (x, how) = if low { (dn, How::Low(up, g)) } else { (up, How::Up) };
                    if self.cmp(cx, (x, g), (hi.m, hi.k), row)? == Ordering::Less {
                        if let Some(x) = self.try_point(cx, x, g, neg, 3, row)? {
                            return Ok((x, how));
                        }
                    }
                }
            }
        }
        // 4. the point nearest the middle that is not a root: 8 tries, then one more decimal
        loop {
            for off in [0i32, 1, -1, 2, -2, 3, -3, 4] {
                let m = if off == 0 {
                    m0
                } else {
                    let c = constant(cx, row, off.unsigned_abs())?;
                    exec(cx, if off > 0 { OP_ADD } else { OP_SUB }, [m0, c, NA], row)?.0
                };
                if let Some(x) = self.try_point(cx, m, dec, neg, 4, row)? {
                    return Ok((x, How::Other));
                }
            }
            dec += 1;
            m0 = self.middle(cx, sum, k, dec, row)?;
        }
    }

    /// ⌊sum·10^dec / (2·10^k)⌋.
    fn middle(&mut self, cx: &mut Cx, sum: u32, k: u32, dec: u32, row: u32) -> R<u32> {
        let two = constant(cx, row, 2)?;
        let num = self.up10(cx, sum, dec.saturating_sub(k), row)?;
        let den = self.up10(cx, two, k.saturating_sub(dec), row)?;
        Ok(exec(cx, OP_DIVMOD, [num, den, NA], row)?.0)
    }

    /// An interval end in lowest terms. The trailing zeros go by position; what is left shares only 2s or only 5s with 10^k.
    fn end(&mut self, cx: &mut Cx, x: Pt) -> R<u32> {
        let id = self.id;
        let ds = digits_of(cx.a, x.s).to_vec();
        let z = ds.iter().take_while(|&&d| d == 0).count().min(x.k as usize);
        let sg = sign_of(cx.a, x.s);
        let mut n = if z == 0 { x.s } else { push_int(cx.a, sg, &ds[z..]) };
        let k = x.k - z as u32;
        if k == 0 {
            return Ok(n);
        }
        let mut d = self.pow10(cx, k, id)?;
        let f = match digits_of(cx.a, n)[0] {
            5 => 5u8,
            e if e % 2 == 0 => 2,
            _ => return Ok(push_rat(cx.a, n, d)),
        };
        while digits_of(cx.a, n)[0] % f == 0 && digits_of(cx.a, d)[0] % f == 0 {
            let c = constant(cx, id, f as u32)?;
            n = exec(cx, OP_DIVMOD, [n, c, NA], id)?.0;
            d = exec(cx, OP_DIVMOD, [d, c, NA], id)?.0;
        }
        Ok(push_rat(cx.a, n, d))
    }
}

/// The signed sequence of g = pp(f), one `K_STURM_SEQ` row per term.
fn signed_sequence(cx: &mut Cx, g: u32, id: u32) -> R<Vec<u32>> {
    let row = step(cx, id, K_STURM_SEQ, [NA, NA, NA], [NA, NA], 0)?;
    let d = exec_nested(cx, OP_POLY_DERIV, [g, NA, NA], row)?.0;
    cx.t.outs[row as usize] = [g, d];
    let mut seq = vec![g, d];
    let one = constant(cx, id, 1)?;
    let (mut lc, mut psi) = (one, one);
    loop {
        let (a, b) = (seq[seq.len() - 2], seq[seq.len() - 1]);
        if degree(cx.a, b) == 0 {
            return Ok(seq);
        }
        let gap = degree(cx.a, a) - degree(cx.a, b);
        let lb = poly_coefs(cx.a, b)[0];
        let sigma: i8 = if sign_of(cx.a, lb) < 0 && gap % 2 == 0 { -1 } else { 1 };
        let row = step(cx, id, K_STURM_SEQ, [gap, sc(sigma), 0], [NA, NA], seq.len() as u32 - 1)?;
        let r = exec_nested(cx, OP_POLY_PREM, [a, b, NA], row)?.0;
        if cx.a.len[r as usize] == 0 {
            cx.t.ins[row as usize][2] = 2;
            return Ok(seq);
        }
        // β = lc·ψ^gap > 0
        let beta = if cell_one(cx.a, psi) {
            lc
        } else {
            let e = constant(cx, row, gap)?;
            let pw = exec(cx, OP_POW, [psi, e, NA], row)?.0;
            cell_mul(cx, lc, pw, row)?
        };
        // −σ·r/β
        let next = if cell_one(cx.a, beta) {
            if sigma < 0 {
                r
            } else {
                let mut m = BTreeMap::new();
                for (e, c) in view(cx.a, r) {
                    m.insert(e, negate(cx, row, c)?);
                }
                make(cx, &m)
            }
        } else {
            let by = if sigma < 0 { beta } else { negate(cx, row, beta)? };
            let bp = constant_poly(cx, by);
            exec_nested(cx, OP_POLY_EXQUO, [r, bp, NA], row)?.0
        };
        cx.t.outs[row as usize] = [next, beta];
        cx.t.ins[row as usize][2] = 1;
        seq.push(next);
        if degree(cx.a, next) == 0 {
            return Ok(seq);
        }
        lc = if sign_of(cx.a, lb) < 0 { negate(cx, row, lb)? } else { lb };
        psi = if gap == 1 {
            lc
        } else {
            let e = constant(cx, row, gap)?;
            let num = exec(cx, OP_POW, [lc, e, NA], row)?.0;
            let e1 = constant(cx, row, gap - 1)?;
            let den = exec(cx, OP_POW, [psi, e1, NA], row)?.0;
            let (q, rem) = exec(cx, OP_DIVMOD, [num, den, NA], row)?;
            if sign_of(cx.a, rem[0]) != 0 {
                return Err(ToolError::BadArg);
            }
            q
        };
    }
}

pub(super) fn poly_realroots(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let g = exec_nested(cx, OP_POLY_CONTENT, [x, NA, NA], id)?.0;
    if degree(cx.a, g) == 0 {
        let (l, h) = (push_list(cx.a, &[]), push_list(cx.a, &[]));
        return Ok((l, [h, g, NA, NA]));
    }
    let seq = signed_sequence(cx, g, id)?;
    let last = *seq.last().unwrap();
    let p = if degree(cx.a, last) == 0 {
        g
    } else {
        let rep = exec_nested(cx, OP_POLY_CONTENT, [last, NA, NA], id)?.0;
        exec_nested(cx, OP_POLY_EXQUO, [g, rep, NA], id)?.0
    };
    // the bounds, from digit counts only: 10^lo < |x| < 10^hi for every root x ≠ 0 of p (q = p without a factor x)
    let terms = view(cx.a, p);
    let zero_root = terms[terms.len() - 1].0 > 0;
    let bound = |cx: &Cx, lead: u32, rest: &[(u32, u32)]| -> u32 {
        let m = rest.iter().map(|t| len10(cx, t.1)).max().unwrap();
        (m + 2).saturating_sub(len10(cx, lead)).max(1)
    };
    let n = terms.len();
    let (lo, hi) = if n == 1 { (0, 0) } else { (bound(cx, terms[n - 1].1, &terms[..n - 1]), bound(cx, terms[0].1, &terms[1..])) };
    step(cx, id, K_ROOT_BOUND, [p, NA, NA], [lo, hi], 0)?;
    let mut rr = Rr { id, seq, d1: NA, d2: NA, pows: BTreeMap::new() };
    let mut stack: Vec<Item> = Vec::new();
    let side = |lo: Pt, hi: Pt, neg: bool| Item::Side(Side { lo, hi, neg, grow: 1, up: None, plain: false });
    let (nl, pl) = (-(lo as i64), hi as i64);
    let far_neg = if n > 1 { Some(rr.start(cx, pl, true)?) } else { None };
    let near = (rr.start(cx, nl, true)?, rr.start(cx, nl, false)?);
    if n > 1 {
        let far = rr.start(cx, pl, false)?;
        stack.push(side(near.1, far, false));
    }
    if zero_root {
        stack.push(Item::Zero(near.0, near.1));
    }
    if let Some(f) = far_neg {
        stack.push(side(near.0, f, true));
    }
    let mut found: Vec<(Pt, Pt)> = Vec::new();
    while let Some(item) = stack.pop() {
        let (a, b) = match &item {
            Item::Zero(a, b) => (*a, *b),
            Item::Side(s) if s.neg => (s.hi, s.lo),
            Item::Side(s) => (s.lo, s.hi),
        };
        let count = a.var - b.var;
        let row = step(cx, id, K_ROOT_INTERVAL, [a.v, b.v, count], [NA, NA], 0)?;
        match (count, item) {
            (0, _) => cx.t.pos[row as usize] = 1,
            (1, _) => {
                cx.t.pos[row as usize] = 2;
                found.push((a, b));
            }
            (_, Item::Zero(..)) => return Err(ToolError::BadArg),
            (_, Item::Side(mut s)) => {
                let (x, how) = rr.split(cx, p, &mut s, row)?;
                cx.t.outs[row as usize][0] = x.v;
                cx.t.pos[row as usize] = 3;
                let together = x.var == s.lo.var || x.var == s.hi.var;
                let (g, dbl) = (s.grow, s.grow * 2);
                // the next (N, second point, no attempt) of the half nearer 0 and of the other
                let (near, far) = match how {
                    _ if !together => ((1, None, false), (1, None, false)),
                    How::Other => ((g, None, false), (g, None, false)),
                    How::Low(m, k) => ((1, None, true), (g, Some((m, k)), false)),
                    How::Up => ((dbl, None, false), (1, None, true)),
                };
                let h = |lo, hi, t: (u32, Option<(u32, u32)>, bool)| Item::Side(Side { lo, hi, neg: s.neg, grow: t.0, up: t.1, plain: t.2 });
                let (l, r) = (h(s.lo, x, near), h(x, s.hi, far));
                // the left half is taken first
                if s.neg {
                    stack.push(l);
                    stack.push(r);
                } else {
                    stack.push(r);
                    stack.push(l);
                }
            }
        }
    }
    let (mut ls, mut hs) = (Vec::new(), Vec::new());
    for (a, b) in found {
        ls.push(rr.end(cx, a)?);
        hs.push(rr.end(cx, b)?);
    }
    let (l, h) = (push_list(cx.a, &ls), push_list(cx.a, &hs));
    Ok((l, [h, p, NA, NA]))
}

#[cfg(test)]
mod tests {
    //! Runs past the degree caps (no `validate`): the cap measurement, the closest roots known, and the corrections of both checks.
    use super::*;
    use crate::check::{check_trace, V_PASS, V_WRONG};
    use crate::trace::{calls_new, trace_new, Calls, Trace, K_CALL};

    /// f from its coefficients' texts, constant term first.
    fn poly(a: &mut Arena, cs: &[&str]) -> u32 {
        let t: Vec<(u32, &str)> = cs.iter().enumerate().rev().filter(|c| *c.1 != "0").map(|(e, c)| (e as u32, *c)).collect();
        let vs: Vec<u32> = t.iter().map(|(_, c)| push_text(a, c).unwrap()).collect();
        let es: Vec<u32> = t.iter().map(|(e, _)| *e).collect();
        push_poly(a, 1, &vs, &es)
    }

    struct Ran {
        a: Arena,
        t: Trace,
        c: Calls,
        rows: usize,
        roots: Option<usize>,
    }

    fn run(cs: &[&str]) -> Ran {
        let (mut a, mut t, mut c) = (arena_new(), trace_new(), calls_new());
        let f = poly(&mut a, cs);
        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 10_000, max_steps: 8_000_000 } };
        let id = step(&mut cx, NA, K_CALL, [OP_POLY_REALROOTS as u32, f, NA], [NA, NA], 0).unwrap();
        let r = poly_realroots(&mut cx, f, id);
        let rows = t.kind.len();
        let roots = r.ok().map(|(l, aux)| {
            t.outs[id as usize] = [l, aux[0]];
            c.opcode.push(OP_POLY_REALROOTS);
            c.args.push([f, NA, NA]);
            c.result.push(l);
            c.aux.push(aux);
            c.status.push(0);
            c.first_step.push(0);
            c.step_count.push(rows as u32);
            list_items(&a, l).len()
        });
        Ran { a, t, c, rows, roots }
    }

    /// The closest real roots the checks and the draws found: (coefficients, real roots, whether it is within the caps). Every one is
    /// answered, with every row checked; those within the caps stay at or under 1M rows (the cap rule).
    const CLOSE: &[(&str, usize, bool)] = &[
        // One or two degrees over the caps at 5 and 10 digits
        ("-22517,53901,-9182,-37123,-19711,42175,14909,17135,-60788", 2, false),
        ("2530546685,-323110401,-4592673282,5662707578,-6081258724,-120595337,2924515490", 4, false),
        ("-1617993618088903543,-21780101623564193280,1942808059724326863,94022497121496253227,-74754997960184364950", 4, true),
        ("-32524,-39459,-32751,-74051,-29399,-2839,46264,82174", 3, true),
        ("436436617,-2451702168,855972024,1016664872,1742292518,-1664912247", 3, true),
        ("-6667769188346879318,16736564480102406565,-23941275849599479683,43224144605412280546,-33914510647648035828", 2, true),
        ("25066,-57225,33334,4618,-90264,62939,51589,-38577", 3, true),
                // the worst case of the search itself, whole numbers and fractions
        ("-57670,69681,-61702,36116,-41472,-6739,89149,-47064", 3, true),
        ("6251557067,1322323607,-3464269630,5743205317,6767077441,1448362464", 3, true),
        ("31569918820077921850,-42370001970567036266,-81660904423103591240,-36832296224086726001,-5186037988937938521", 4, true),
        ("31548/91297,-20432/83725,52976/76947,-12985/81877,-87626/97589", 2, true),
        ("3255697639/4418593377,-5837855558/5923298123,-2202003823/2901660263,8646844905/8236768631", 3, true),
        ("-85417895967963811457/41577466609043824797,76775551856825818869/99193558007187040822,-95640068472250434297/84967216267682197076", 0, true),
        // the check's worst: full-length denominators and close roots together
        ("-41052/85543,11844/67453,40239/66403,20797/65897,-21293/34356", 2, true),
        ("-2461765302/8016872153,-9788402462/9732808439,7598660259/7847727188,-1096343863/5301810933", 3, true),
        ("-34345064951160446003/69694443863831854736,81171146641908733744/54905296496425540697,-33033450161502439442/29792382317302666367", 2, true),
    ];

    #[test]
    fn the_closest_roots_known() {
        for &(cs, roots, within) in CLOSE {
            let v: Vec<&str> = cs.split(',').collect();
            let r = run(&v);
            println!("{cs}: {} rows, {:?} roots", r.rows, r.roots);
            assert_eq!(r.roots, Some(roots), "{cs}: against the independent count");
            assert_eq!(check_trace(&r.a, &r.t, &r.c), V_PASS, "{cs}");
            assert!(!within || r.rows <= 1_000_000, "{cs}: {} rows within the caps", r.rows);
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::realroots::tests::table_realroots -- --ignored --nocapture --exact`, with
    /// `REALROOTS_FILE` a file written by a generator script: rows by family, tier and degree, the engine's
    /// count against the file's independent one, and the checker's verdict on every answer.
    #[test]
    #[ignore]
    fn table_realroots() {
        let text = std::fs::read_to_string(std::env::var("REALROOTS_FILE").unwrap()).unwrap();
        let mut worst: BTreeMap<(String, u32, u32, String), (usize, usize, usize, String)> = BTreeMap::new();
        let (mut n, mut bad, mut weaker) = (0usize, 0usize, 0usize);
        for line in text.lines() {
            let f: Vec<&str> = line.split('\t').collect();
            let r = run(&f[4].split(',').collect::<Vec<_>>());
            n += 1;
            let verdict = if r.roots.is_some() { check_trace(&r.a, &r.t, &r.c) } else { V_PASS };
            // past the caps a nested identity can outgrow the checker's primes, which weakens the verdict to residue-checked
            weaker += (verdict != V_PASS && verdict != V_WRONG) as usize;
            if r.roots.is_some_and(|k| k.to_string() != f[5]) || verdict == V_WRONG {
                bad += 1;
                println!("BAD\t{line}\t{:?}\tverdict {verdict}", r.roots);
            }
            let e = worst.entry((f[2].into(), f[1].parse().unwrap(), f[3].parse().unwrap(), f[0].into())).or_insert((0, 0, 0, String::new()));
            e.1 += 1;
            e.2 += (r.rows > 1_000_000) as usize;
            if r.rows > e.0 {
                e.0 = r.rows;
                e.3 = f[4].into();
            }
        }
        println!("kind\tdigits\tdegree\tfamily\tworst_rows\tdraws\tover_1M\tworst input (constant term first)");
        for ((k, d, g, fam), (w, c, o, cs)) in worst {
            println!("{k}\t{d}\t{g}\t{fam}\t{w}\t{c}\t{o}\t{cs}");
        }
        println!("inputs {n}, disagreements {bad}, weaker verdicts {weaker}");
        assert_eq!(bad, 0);
    }
}
