//! Univariate polynomials over Q, traced one coefficient at a time.
//! The caller writes the arguments in canonical form (see below).
//!
//! **The value** is `KIND_POLY` (value.rs): coefficient rows in `cells`, exponent vectors in `exps`, graded-lex
//! descending, no zero term; the zero polynomial has no terms. The module handles one variable.
//!
//! **Arithmetic is traced coefficient by coefficient, as matrix.rs does:** integer `ADD`/`SUB`/`MUL` when both cells
//! are integers, otherwise `RAT_ADD`/`RAT_SUB`/`RAT_MUL`/`RAT_DIV` with a result whose denominator is 1 demoted to an
//! integer, so every result is canonical by construction.
//! - `POLY_ADD` / `POLY_SUB`: a merge by exponent. A term present in only one argument is copied; for `POLY_SUB` a term only in the second argument is negated by a traced subtraction from 0.
//! - `POLY_MUL`: every product of two terms is one traced multiply, and products of equal degree are summed by
//! traced adds in a fixed order (first argument's terms outer, second's inner).
//! - `POLY_DIVMOD`: long division. Each quotient term is one `K_POLY_DIV_STEP` row, the parent of its traced
//! division and the multiply-and-subtract of the divisor's other terms. The leading term cancels by
//! construction and is not traced. Result: the quotient; `aux[0]`: the remainder. The checker does not read
//! `K_POLY_DIV_STEP` rows directly: they are covered by their nested calls (each checked) and by the identity
//! f = q·g + r. A caller that divides repeatedly should use the integer
//! pseudo-division (`POLY_PREM`) instead.
//!
//! **Arguments** must be canonical: one variable, exponents strictly decreasing, every coefficient a
//! non-zero integer or a reduced rational with denominator above 1. A rational part over 38 digits is over the cap
//! (`TooLarge`) rather than judged for reducedness. The checker applies the same rule.
//!
//! **Caps** (measured by `measure` in the test suite: the largest degree whose worst case over
//! the seeded dense, full-digit, mixed-sign draws stays at or under 1,000,000 trace rows, over every divisor degree of
//! the grid). d is the largest coefficient part (numerator or denominator) in the arguments, in digits:
//!
//! | | d ≤ 5 | d ≤ 10 | d > 10 |
//! |---|---|---|---|
//! | `POLY_MUL` result degree, integer coefficients | 64 | 64 | 32 |
//! | `POLY_MUL` result degree, any rational coefficient | 8 | 4 | 2 |
//! | `POLY_DIVMOD` dividend degree, integers, monic divisor | 32 | 32 | 16 |
//! | `POLY_DIVMOD` dividend degree, integers, non-monic divisor | 8 | 4 | 2 |
//! | `POLY_DIVMOD` dividend degree, any rational coefficient | 4 | 2 | 1 |
//!
//! A division whose divisor has the higher degree does no work and is never capped. Every argument degree ≤ 64; every
//! coefficient within `Limits::max_digits`. Over a cap the call is refused with `TooLarge` before any arithmetic; the
//! step cap stays the backstop. Rational arithmetic is traced down to each gcd, which is why its caps are low.
//!
//! **The parser** (`parse_poly`) reads expanded polynomials only and does no arithmetic: terms `c`, `c x`,
//! `c x^k` with an optional `*`, a sign before any term, `c` an integer or `(a/b)` (a bare `a/b` only as the constant
//! term). It refuses `x^0`, `x^1`, a bare `a/bx`, a zero coefficient, two terms of one degree, and a fraction that is
//! not reduced or is an integer.

use std::collections::BTreeMap;

use crate::engine::{constant, demote, exec, exec_nested, negate, step, Cx, Limits, Out, NA, R};
use crate::tools::*;
use crate::trace::{
    K_COEFF_BOUND, K_FACTOR_PRIME, K_HENSEL_STEP, K_MODP_POLY, K_MODP_STEP, K_POLY_DIV_STEP, K_RECOMBINE, K_PREM_STEP, K_ROOT_CANDIDATE, K_SUBRES_STEP, K_YUN_STEP, K_ZERO_ROOT,
};
use crate::value::*;

mod realroots;
mod notation;
pub use notation::{run_text, PolyRun};
pub use realroots::{realroots_cap, REALROOTS_CAPS_INT, REALROOTS_CAPS_RAT};

/// Every argument's degree.
pub const POLY_MAX_DEGREE: u32 = 64;

/// A rational coefficient part longer than this is over the cap rather than judged for reducedness.
pub const POLY_RAT_PART_DIGITS: u32 = 38;

fn tier(digits: u32, c5: u32, c10: u32, c20: u32) -> u32 {
    if digits <= 5 {
        c5
    } else if digits <= 10 {
        c10
    } else {
        c20
    }
}

/// `POLY_MUL`'s largest result degree (deg f + deg g), by the largest coefficient part's digits and whether any
/// coefficient is rational.
pub fn mul_cap(digits: u32, rational: bool) -> u32 {
    if rational {
        tier(digits, 8, 4, 2)
    } else {
        tier(digits, 64, 64, 32)
    }
}

/// `POLY_DIVMOD`'s largest dividend degree, by the largest coefficient part's digits, whether any coefficient is
/// rational, and whether the divisor is monic (leading coefficient the integer 1 or -1).
pub fn div_cap(digits: u32, rational: bool, monic: bool) -> u32 {
    if rational {
        tier(digits, 4, 2, 1)
    } else if monic {
        tier(digits, 32, 32, 16)
    } else {
        tier(digits, 8, 4, 2)
    }
}

/// `POLY_PREM`'s largest dividend degree for integer arguments whose largest coefficient has `digits` digits:
/// measured in the test suite, worst over the divisor grid; the worst divisor is degree 1, where the remainder is scaled most often.
pub fn prem_cap(digits: u32) -> u32 {
    tier(digits, 24, 16, 8)
}

/// `POLY_EXQUO`'s largest dividend degree, measured in the test suite on
/// constructed divisible pairs f = q·g, the full-length path, over the divisor grid; q and g are drawn at the tier's
/// digits, so f has about twice as many, which makes the cap conservative for the tier.
pub fn exquo_cap(digits: u32) -> u32 {
    tier(digits, EXQUO_CAPS[0], EXQUO_CAPS[1], EXQUO_CAPS[2])
}

/// `exquo_cap` by tier (d ≤ 5, ≤ 10, > 10).
pub const EXQUO_CAPS: [u32; 3] = [64, 64, 48];

/// `POLY_GCD`'s largest max(deg f, deg g) by tier (d <= 5, <= 10, > 10), with integer arguments and with any rational
/// coefficient.
/// Measured in the test suite (5 draws per cell; the 20-draw worst at each edge, asserted at 20):
/// family (b), a common factor of degree 1, alone sets the integer caps at
/// every tier, and (f) the rational ones; the unbalanced ones (g) reach 24 / 16 / 10. (b), (c) and (h) build their
/// arguments as products, at about twice the tier's digits, so the integer caps are conservative.
pub const GCD_CAPS_INT: [u32; 3] = [7, 5, 3];
pub const GCD_CAPS_RAT: [u32; 3] = [4, 3, 3];

pub fn gcd_cap(digits: u32, rational: bool) -> u32 {
    let c = if rational { GCD_CAPS_RAT } else { GCD_CAPS_INT };
    tier(digits, c[0], c[1], c[2])
}

/// `POLY_SQFREE`'s largest degree by tier (d <= 5, <= 10, > 10), with integer arguments and with any rational coefficient
/// Measured in the test suite (5 draws per cell; 20 draws at each edge, then asserted at 20): the random dense family (a)
/// sets the integer caps at every tier (875,458 / 502,922 / 814,386 rows at the cap, past 1M one degree over) and (f) the rational ones; the product families follow the family rule.
pub const SQFREE_CAPS_INT: [u32; 3] = [9, 6, 5];
pub const SQFREE_CAPS_RAT: [u32; 3] = [4, 3, 2];

pub fn sqfree_cap(digits: u32, rational: bool) -> u32 {
    let c = if rational { SQFREE_CAPS_RAT } else { SQFREE_CAPS_INT };
    tier(digits, c[0], c[1], c[2])
}

/// `POLY_RATROOTS`' caps, checked in this order: the degree by tier (in `validate`), then inside the
/// call, before any divisor is found, the size of g's two end coefficients (g = pp(f)/x^k), then the candidate count
/// N = 2·d(|a₀|)·d(a_n) before the Cauchy filter. Measured in the test suite.
pub const RATROOTS_CAPS_INT: [u32; 3] = [21, 14, 12];
pub const RATROOTS_CAPS_RAT: [u32; 3] = [21, 14, 12];
/// The size cap: each end coefficient of g has at most this many digits (|a| < 10^D).
pub const RATROOTS_END_DIGITS: u32 = 6;
/// The count cap on N = 2·d(|a₀|)·d(a_n).
pub const RATROOTS_MAX_CANDIDATES: u64 = 256;
/// Whether the g(±1) pre-test runs.
pub const RATROOTS_PRETEST: bool = false;

pub fn ratroots_cap(digits: u32, rational: bool) -> u32 {
    let c = if rational { RATROOTS_CAPS_RAT } else { RATROOTS_CAPS_INT };
    tier(digits, c[0], c[1], c[2])
}

/// `POLY_CONTENT`'s largest degree (measured by `measure::table_content`): 64 with integer coefficients (linear in the
/// terms); with a rational coefficient the lcm of the denominators grows with the terms.
pub fn content_cap(digits: u32, rational: bool) -> u32 {
    if rational {
        tier(digits, 24, 12, 4)
    } else {
        POLY_MAX_DEGREE
    }
}

// ------------------------------------------------------------------ cells

fn is_int(a: &Arena, v: u32) -> bool {
    a.kind[v as usize] == KIND_INT
}

fn cell_zero(a: &Arena, v: u32) -> bool {
    match a.kind[v as usize] {
        KIND_INT => sign_of(a, v) == 0,
        KIND_RAT => sign_of(a, a.num[v as usize]) == 0,
        _ => false,
    }
}

fn cell_one(a: &Arena, v: u32) -> bool {
    is_int(a, v) && sign_of(a, v) == 1 && digits_of(a, v) == [1u8]
}

/// A coefficient the engine accepts: a non-zero integer, or a rational over integer rows with a positive
/// denominator and a non-zero numerator.
fn coef_ok(a: &Arena, x: u32) -> bool {
    let n = a.kind.len() as u32;
    if x >= n {
        return false;
    }
    match a.kind[x as usize] {
        KIND_INT => sign_of(a, x) != 0,
        KIND_RAT => {
            let (nu, de) = (a.num[x as usize], a.den[x as usize]);
            nu < n && de < n && is_int(a, nu) && is_int(a, de) && sign_of(a, de) > 0 && sign_of(a, nu) != 0
        }
        _ => false,
    }
}

fn cell_add(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<u32> {
    if is_int(cx.a, x) && is_int(cx.a, y) {
        Ok(exec(cx, OP_ADD, [x, y, NA], parent)?.0)
    } else {
        let r = exec(cx, OP_RAT_ADD, [x, y, NA], parent)?.0;
        Ok(demote(cx.a, r))
    }
}

fn cell_sub(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<u32> {
    if is_int(cx.a, x) && is_int(cx.a, y) {
        Ok(exec(cx, OP_SUB, [x, y, NA], parent)?.0)
    } else {
        let r = exec(cx, OP_RAT_SUB, [x, y, NA], parent)?.0;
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

/// x / y; a divisor of 1 is not traced.
fn cell_div(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<u32> {
    if cell_one(cx.a, y) {
        return Ok(x);
    }
    let r = exec(cx, OP_RAT_DIV, [x, y, NA], parent)?.0;
    Ok(demote(cx.a, r))
}

// ------------------------------------------------------------------ the value

/// (exponent, coefficient) terms of a univariate polynomial row, highest first.
fn view(a: &Arena, v: u32) -> Vec<(u32, u32)> {
    poly_exps(a, v).iter().copied().zip(poly_coefs(a, v).iter().copied()).collect()
}

fn degree(a: &Arena, v: u32) -> u32 {
    poly_exps(a, v).first().copied().unwrap_or(0)
}

/// Pushes the polynomial with these terms (any order; zero coefficients dropped).
fn make(cx: &mut Cx, terms: &BTreeMap<u32, u32>) -> u32 {
    let mut es = Vec::new();
    let mut cs = Vec::new();
    for (&e, &c) in terms.iter().rev() {
        if !cell_zero(cx.a, c) {
            es.push(e);
            cs.push(c);
        }
    }
    push_poly(cx.a, 1, &cs, &es)
}

/// A rational coefficient within the part-length limit is reduced with a denominator above 1 (a longer one is left to
/// the cap). Integer coefficients are canonical by construction (`push_int` normalises).
fn coef_canonical(a: &Arena, x: u32) -> bool {
    if a.kind[x as usize] != KIND_RAT {
        return true;
    }
    let (nu, de) = (a.num[x as usize], a.den[x as usize]);
    if a.len[nu as usize] > POLY_RAT_PART_DIGITS || a.len[de as usize] > POLY_RAT_PART_DIGITS {
        return true;
    }
    let (Some(n), Some(d)) = (to_i128(a, nu), to_i128(a, de)) else { return true };
    d > 1 && gcd_u128(n.unsigned_abs(), d as u128) == 1
}

/// A well-formed univariate argument: one variable, exponents strictly decreasing, every coefficient accepted and
/// canonical.
fn well_formed(a: &Arena, v: u32) -> bool {
    if v as usize >= a.kind.len() || a.kind[v as usize] != KIND_POLY || a.num[v as usize] != 1 {
        return false;
    }
    let (o, l) = (a.den[v as usize] as usize, a.len[v as usize] as usize);
    let co = a.off[v as usize] as usize;
    if o + l > a.exps.len() || co + l > a.cells.len() {
        return false;
    }
    let es = poly_exps(a, v);
    es.windows(2).all(|w| w[0] > w[1]) && poly_coefs(a, v).iter().all(|&x| coef_ok(a, x) && coef_canonical(a, x))
}

/// The polynomial operations' argument checks, in this order: `BadArg`, then `DivByZero`, then `TooLarge`.
pub(crate) fn validate(a: &Arena, lim: &Limits, op: u16, args: [u32; 3]) -> R<()> {
    validate_caps(a, lim, op, args, true)
}

/// A nested call's checks: the same, without the per-opcode degree caps.
pub(crate) fn validate_shape(a: &Arena, lim: &Limits, op: u16, args: [u32; 3]) -> R<()> {
    validate_caps(a, lim, op, args, false)
}

fn validate_caps(a: &Arena, lim: &Limits, op: u16, args: [u32; 3], caps: bool) -> R<()> {
    let unary = is_unary_poly_op(op);
    let (f, g) = (args[0], args[1]);
    if !well_formed(a, f) || (!unary && !well_formed(a, g)) {
        return Err(ToolError::BadArg);
    }
        // `SQFREE` and `RATROOTS` of the zero polynomial are undefined
    if (OP_POLY_SQFREE..=OP_POLY_REALROOTS).contains(&op) && a.len[f as usize] == 0 {
        return Err(ToolError::BadArg);
    }
        // the integer building blocks take Z[x] only
    let int_only = op == OP_POLY_PREM || op == OP_POLY_EXQUO;
    if int_only && !(all_int(a, f) && all_int(a, g)) {
        return Err(ToolError::BadArg);
    }
    if (op == OP_POLY_DIVMOD || int_only) && a.len[g as usize] == 0 {
        return Err(ToolError::DivByZero);
    }
    let mut digits = 0u32;
    let mut rational = false;
    let vs: &[u32] = if unary { &args[..1] } else { &args[..2] };
    for &v in vs {
        for &x in poly_coefs(a, v) {
            if a.kind[x as usize] == KIND_RAT {
                rational = true;
                let (nu, de) = (a.num[x as usize], a.den[x as usize]);
                if a.len[nu as usize] > POLY_RAT_PART_DIGITS || a.len[de as usize] > POLY_RAT_PART_DIGITS {
                    return Err(ToolError::TooLarge);
                }
                digits = digits.max(a.len[nu as usize]).max(a.len[de as usize]);
            } else {
                digits = digits.max(a.len[x as usize]);
            }
        }
    }
    if digits > lim.max_digits {
        return Err(ToolError::TooLarge);
    }
    let (df, dg) = (degree(a, f), if unary { 0 } else { degree(a, g) });
    let monic = !unary && a.len[g as usize] > 0 && {
        let lead = poly_coefs(a, g)[0];
        is_int(a, lead) && digits_of(a, lead) == [1u8]
    };
    let over = df > POLY_MAX_DEGREE
        || dg > POLY_MAX_DEGREE
        || caps && (op == OP_POLY_GCD && df.max(dg) > gcd_cap(digits, rational))
        || caps && (op == OP_POLY_SQFREE && df > sqfree_cap(digits, rational))
        || caps && (op == OP_POLY_RATROOTS && df > ratroots_cap(digits, rational))
        || caps && (op == OP_POLY_FACTOR && df > factor_cap(digits, rational))
        || caps && (op == OP_POLY_REALROOTS && df > realroots_cap(digits, rational))
        || caps && (op == OP_POLY_MUL && a.len[f as usize] > 0 && a.len[g as usize] > 0 && df + dg > mul_cap(digits, rational))
        || caps && (op == OP_POLY_DIVMOD && df >= dg && df > div_cap(digits, rational, monic))
        || caps && (op == OP_POLY_PREM && df >= dg && df > prem_cap(digits))
        || caps && (op == OP_POLY_EXQUO && df >= dg && df > exquo_cap(digits))
        || caps && (op == OP_POLY_CONTENT && df > content_cap(digits, rational));
    if over {
        return Err(ToolError::TooLarge);
    }
    Ok(())
}

// ------------------------------------------------------------------ operations

fn poly_addsub(cx: &mut Cx, x: u32, y: u32, sub: bool, id: u32) -> R<Out> {
    let (p, q) = (view(cx.a, x), view(cx.a, y));
    let mut out: BTreeMap<u32, u32> = BTreeMap::new();
    let mut zero = NA;
    let (mut i, mut j) = (0usize, 0usize);
    while i < p.len() || j < q.len() {
        let take_p = j >= q.len() || (i < p.len() && p[i].0 > q[j].0);
        let take_q = i >= p.len() || (j < q.len() && q[j].0 > p[i].0);
        if take_p {
            out.insert(p[i].0, p[i].1);
            i += 1;
        } else if take_q {
            let c = if sub {
                if zero == NA {
                    zero = constant(cx, id, 0)?;
                }
                cell_sub(cx, zero, q[j].1, id)?
            } else {
                q[j].1
            };
            out.insert(q[j].0, c);
            j += 1;
        } else {
            let c = if sub { cell_sub(cx, p[i].1, q[j].1, id)? } else { cell_add(cx, p[i].1, q[j].1, id)? };
            out.insert(p[i].0, c);
            i += 1;
            j += 1;
        }
    }
    Ok((make(cx, &out), [NA; 4]))
}

fn poly_mul(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<Out> {
    let (p, q) = (view(cx.a, x), view(cx.a, y));
    let mut acc: BTreeMap<u32, u32> = BTreeMap::new();
    for &(ep, cp) in &p {
        for &(eq, cq) in &q {
            let t = cell_mul(cx, cp, cq, id)?;
            let e = ep + eq;
            let c = match acc.get(&e) {
                Some(&s) => cell_add(cx, s, t, id)?,
                None => t,
            };
            acc.insert(e, c);
        }
    }
    Ok((make(cx, &acc), [NA; 4]))
}

fn poly_divmod(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<Out> {
    let g = view(cx.a, y);
    let (dg, lg) = g[0];
    let mut r: BTreeMap<u32, u32> = view(cx.a, x).into_iter().collect();
    let mut q: BTreeMap<u32, u32> = BTreeMap::new();
    let mut zero = NA;
    loop {
        let Some((&d, &cr)) = r.iter().next_back() else { break };
        if d < dg {
            break;
        }
        let row = step(cx, id, K_POLY_DIV_STEP, [d, cr, lg], [NA, NA], 0)?;
        let t = cell_div(cx, cr, lg, row)?;
        cx.t.outs[row as usize] = [t, NA];
        q.insert(d - dg, t);
        r.remove(&d);
        for &(eg, cg) in &g[1..] {
            let e = eg + d - dg;
            let prod = cell_mul(cx, t, cg, row)?;
            let next = match r.get(&e) {
                Some(&c) => cell_sub(cx, c, prod, row)?,
                None => {
                    if zero == NA {
                        zero = constant(cx, id, 0)?;
                    }
                    cell_sub(cx, zero, prod, row)?
                }
            };
            if cell_zero(cx.a, next) {
                r.remove(&e);
            } else {
                r.insert(e, next);
            }
        }
    }
    let qv = make(cx, &q);
    let rv = make(cx, &r);
    Ok((qv, [rv, NA, NA, NA]))
}

// ------------------------------------------------------------------ over Z

fn all_int(a: &Arena, v: u32) -> bool {
    poly_coefs(a, v).iter().all(|&x| is_int(a, x))
}

/// x - y, where a missing x is 0 (a traced subtraction from a lazy constant 0).
fn sub_from(cx: &mut Cx, x: Option<u32>, y: u32, zero: &mut u32, id: u32, parent: u32) -> R<u32> {
    match x {
        Some(c) => cell_sub(cx, c, y, parent),
        None => {
            if *zero == NA {
                *zero = constant(cx, id, 0)?;
            }
            cell_sub(cx, *zero, y, parent)
        }
    }
}

fn put(a: &Arena, m: &mut BTreeMap<u32, u32>, e: u32, c: u32) {
    if cell_zero(a, c) {
        m.remove(&e);
    } else {
        m.insert(e, c);
    }
}

/// Knuth's Algorithm R (TAOCP 4.6.1): for k from m − n down to 0, q_k = u_{n+k}·v^k, then u_j ← v·u_j − u_{n+k}·g_{j−k}
/// for every j < n + k. Gives v^δ·f = q·g + r, δ = m − n + 1. When m < n: r = f, q = 0 (δ = 0).
fn poly_prem(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<Out> {
    let g = view(cx.a, y);
    let (n, v) = g[0];
    if cx.a.len[x as usize] == 0 || degree(cx.a, x) < n {
        let zero_poly = make(cx, &BTreeMap::new());
        return Ok((x, [zero_poly, NA, NA, NA]));
    }
    let m = degree(cx.a, x);
    let mut u: BTreeMap<u32, u32> = view(cx.a, x).into_iter().collect();
    let mut q: BTreeMap<u32, u32> = BTreeMap::new();
    let v_one = cell_one(cx.a, v);
        // v^k for k = 1 to m - n, traced once
    let mut pows = vec![NA, v];
    for k in 2..=(m - n) as usize {
        let p = if v_one { v } else { cell_mul(cx, pows[k - 1], v, id)? };
        pows.push(p);
    }
    let mut zero = NA;
    for k in (0..=m - n).rev() {
        let lead = u.remove(&(n + k));
        let row = step(cx, id, K_PREM_STEP, [n + k, lead.unwrap_or(NA), v], [NA, NA], 0)?;
        if let Some(l) = lead {
            let qk = if k == 0 || v_one { l } else { cell_mul(cx, l, pows[k as usize], row)? };
            cx.t.outs[row as usize] = [qk, NA];
            q.insert(k, qk);
        }
        // scale every remaining coefficient by v
        if !v_one {
            let keys: Vec<(u32, u32)> = u.iter().map(|(&e, &c)| (e, c)).collect();
            for (e, c) in keys {
                let s = cell_mul(cx, v, c, row)?;
                put(cx.a, &mut u, e, s);
            }
        }
        // subtract lead·g_{j−k} x^j
        if let Some(l) = lead {
            for &(eg, cg) in &g[1..] {
                let j = eg + k;
                let prod = cell_mul(cx, l, cg, row)?;
                let next = sub_from(cx, u.get(&j).copied(), prod, &mut zero, id, row)?;
                put(cx.a, &mut u, j, next);
            }
        }
    }
    let rv = make(cx, &u);
    let qv = make(cx, &q);
    Ok((rv, [qv, NA, NA, NA]))
}

/// Exact division in Z[x]: each quotient term an exact integer `DIVMOD` (remainder 0 required), and a zero final
/// remainder required; otherwise `BadArg`.
fn poly_exquo(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<Out> {
    match try_exquo(cx, x, y, id, None)? {
        Some(q) => Ok((q, [NA; 4])),
        None => Err(ToolError::BadArg),
    }
}

/// `POLY_EXQUO`'s steps, with a non-exact step as a value (`None`) instead of an error: `POLY_EXQUO`
/// maps it to `BadArg`, and `POLY_RATROOTS`' trial division takes it as "not a root". A try ends at the first nonzero
/// `DIVMOD` remainder, or at a nonzero remainder left below the divisor's degree. The trace is the same
/// as `POLY_EXQUO`'s was.
///
/// `abort` (recombination only): the bound |lc h|·max_j B_j, m = deg x − deg y. Each quotient
/// coefficient of an exact division is a coefficient of the cofactor, a factor of x of degree m, so one past the bound ends the
/// try as not exact, with a `K_COEFF_BOUND` row (pos 1) under its `K_POLY_DIV_STEP` row.
fn try_exquo(cx: &mut Cx, x: u32, y: u32, id: u32, abort: Option<(&Nat, u32)>) -> R<Option<u32>> {
    let g = view(cx.a, y);
    let (dg, lg) = g[0];
    let mut r: BTreeMap<u32, u32> = view(cx.a, x).into_iter().collect();
    let mut q: BTreeMap<u32, u32> = BTreeMap::new();
    let mut zero = NA;
    while let Some((&d, &cr)) = r.iter().next_back() {
        if d < dg {
            return Ok(None);
        }
        let row = step(cx, id, K_POLY_DIV_STEP, [d, cr, lg], [NA, NA], 0)?;
        let t = if cell_one(cx.a, lg) {
            cr
        } else {
            let (qq, aux) = exec(cx, OP_DIVMOD, [cr, lg, NA], row)?;
            if sign_of(cx.a, aux[0]) != 0 {
                return Ok(None);
            }
            qq
        };
        cx.t.outs[row as usize] = [t, NA];
        if let Some((bound, m)) = abort {
            if nat_cmp(&nat_of(cx.a, t).1, bound) == std::cmp::Ordering::Greater {
                let bv = push_int(cx.a, 1, &nat_digits(bound));
                step(cx, row, K_COEFF_BOUND, [NA, m, x], [t, bv], 1)?;
                return Ok(None);
            }
        }
        q.insert(d - dg, t);
        r.remove(&d);
        for &(eg, cg) in &g[1..] {
            let e = eg + d - dg;
            let prod = cell_mul(cx, t, cg, row)?;
            let next = sub_from(cx, r.get(&e).copied(), prod, &mut zero, id, row)?;
            put(cx.a, &mut r, e, next);
        }
    }
    Ok(Some(make(cx, &q)))
}

/// f = c·p over Q: c = ±gcd(numerators)/lcm(denominators), the sign of f's leading coefficient; p's coefficients are
/// computed in integers, p_i = num_i·(L/den_i)/(±G), each division exact. f = 0 gives p = 0, c = 0.
fn poly_content(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let p = view(cx.a, x);
    if p.is_empty() {
        let z = constant(cx, id, 0)?;
        return Ok((make(cx, &BTreeMap::new()), [z, NA, NA, NA]));
    }
    let parts: Vec<(u32, Option<u32>)> =
        p.iter().map(|&(_, c)| if is_int(cx.a, c) { (c, None) } else { (cx.a.num[c as usize], Some(cx.a.den[c as usize])) }).collect();
    // G = gcd of the numerators (stops once it is 1)
    let mut gn = parts[0].0;
    for &(nu, _) in &parts[1..] {
        if cell_one(cx.a, gn) {
            break;
        }
        gn = exec(cx, OP_GCD, [gn, nu, NA], id)?.0;
    }
    if sign_of(cx.a, gn) < 0 {
        gn = negate(cx, id, gn)?;
    }
    // L = lcm of the denominators
    let mut l = NA;
    for &(_, de) in &parts {
        let Some(d) = de else { continue };
        l = if l == NA {
            d
        } else {
            let g2 = exec(cx, OP_GCD, [l, d, NA], id)?.0;
            let part = if cell_one(cx.a, g2) { l } else { exec(cx, OP_DIVMOD, [l, g2, NA], id)?.0 };
            exec(cx, OP_MUL, [part, d, NA], id)?.0
        };
    }
    let sg = if sign_of(cx.a, parts[0].0) < 0 { negate(cx, id, gn)? } else { gn };
    let c = if l == NA {
        sg
    } else {
        let r = exec(cx, OP_RAT_REDUCE, [sg, l, NA], id)?.0;
        demote(cx.a, r)
    };
    let mut out: BTreeMap<u32, u32> = BTreeMap::new();
    for (k, &(e, _)) in p.iter().enumerate() {
        let (nu, de) = parts[k];
        let m = match de {
            Some(d) if l != d => Some(exec(cx, OP_DIVMOD, [l, d, NA], id)?.0),
            Some(_) => None,
            None if l != NA => Some(l),
            None => None,
        };
        let t = match m {
            Some(mm) if !cell_one(cx.a, mm) => exec(cx, OP_MUL, [nu, mm, NA], id)?.0,
            _ => nu,
        };
        let pi = if cell_one(cx.a, sg) { t } else { exec(cx, OP_DIVMOD, [t, sg, NA], id)?.0 };
        out.insert(e, pi);
    }
    Ok((make(cx, &out), [c, NA, NA, NA]))
}

/// f′: each term c·x^e becomes (c·e)·x^(e−1), one traced multiplication by the constant e (none for e = 1); the
/// constant term is dropped structurally.
fn poly_deriv(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let mut out: BTreeMap<u32, u32> = BTreeMap::new();
    for (e, c) in view(cx.a, x) {
        if e == 0 {
            continue;
        }
        let nc = if e == 1 {
            c
        } else {
            let k = constant(cx, id, e)?;
            cell_mul(cx, c, k, id)?
        };
        out.insert(e - 1, nc);
    }
    Ok((make(cx, &out), [NA; 4]))
}

/// A polynomial with the one term c·x^0, or the zero polynomial for c = 0.
fn constant_poly(cx: &mut Cx, c: u32) -> u32 {
    let mut m = BTreeMap::new();
    m.insert(0u32, c);
    make(cx, &m)
}

/// p made monic: each coefficient divided by the leading one (traced `RAT_DIV`, none when it is 1).
fn monic(cx: &mut Cx, p: u32, id: u32) -> R<u32> {
    let terms = view(cx.a, p);
    let lead = terms[0].1;
    let mut out = BTreeMap::new();
    for (e, c) in terms {
        out.insert(e, cell_div(cx, c, lead, id)?);
    }
    Ok(make(cx, &out))
}

/// s·p, coefficient by coefficient (none traced when s is 1).
fn scale(cx: &mut Cx, p: u32, s: u32, id: u32) -> R<u32> {
    if cell_one(cx.a, s) {
        return Ok(p);
    }
    let mut out = BTreeMap::new();
    for (e, c) in view(cx.a, p) {
        out.insert(e, cell_mul(cx, s, c, id)?);
    }
    Ok(make(cx, &out))
}

/// `POLY_GCD`: the subresultant PRS over Z, on the primitive parts.
/// 1. The degenerate table (no PRS): both zero gives 0, 0, 0; one zero gives the other made monic, its leading
/// coefficient as its cofactor and 0; either of degree 0 gives 1, f, g.
/// 2. Contents c_f, c_g and primitive parts p_f, p_g (nested `POLY_CONTENT`); a swap when deg p_g > deg p_f is recorded as
/// a `K_SUBRES_STEP` row with pos 0.
/// 3. Per step (a `K_SUBRES_STEP` row, pos the 1-based index): δ = deg A − deg B; R = prem(A, B).
/// - R = 0: P = B, and the PRS is done.
/// - deg R = 0: coprime, so h = 1, u = f, v = g.
/// - Else A ← B; B ← R / β with β = g·ψ^δ (`EXQUO` by the constant, exact); g ← lc(A); ψ ← ψ when δ = 0, g when δ = 1,
/// g^δ / ψ^(δ−1) when δ ≥ 2.
/// 4. h = pp(P) made monic; u = c_f·lc(pp(P))·(p_f / pp(P)), v likewise (`EXQUO`, exact by Gauss's lemma).
/// Nested `POLY_*` calls run past the per-opcode caps (`exec_nested`); the outer cap and the step cap bound them.
fn poly_gcd(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<Out> {
    let (lf, lg) = (cx.a.len[x as usize], cx.a.len[y as usize]);
    if lf == 0 && lg == 0 {
        let z = make(cx, &BTreeMap::new());
        return Ok((z, [z, z, NA, NA]));
    }
    if lg == 0 || lf == 0 {
        let (p, f_is_zero) = if lg == 0 { (x, false) } else { (y, true) };
        let h = monic(cx, p, id)?;
        let lead = poly_coefs(cx.a, p)[0];
        let c = constant_poly(cx, lead);
        let z = make(cx, &BTreeMap::new());
        let (u, v) = if f_is_zero { (z, c) } else { (c, z) };
        return Ok((h, [u, v, NA, NA]));
    }
    if degree(cx.a, x) == 0 || degree(cx.a, y) == 0 {
        let one = constant(cx, id, 1)?;
        let h = constant_poly(cx, one);
        return Ok((h, [x, y, NA, NA]));
    }
    let (pf, cxf) = exec_nested(cx, OP_POLY_CONTENT, [x, NA, NA], id)?;
    let (pg, cxg) = exec_nested(cx, OP_POLY_CONTENT, [y, NA, NA], id)?;
    let (cf, cg) = (cxf[0], cxg[0]);
    let (mut a, mut b) = (pf, pg);
    if degree(cx.a, b) > degree(cx.a, a) {
        step(cx, id, K_SUBRES_STEP, [degree(cx.a, a), degree(cx.a, b), 0], [NA, NA], 0)?;
        std::mem::swap(&mut a, &mut b);
    }
    let one = constant(cx, id, 1)?;
    let (mut g, mut psi) = (one, one);
    let mut index = 0u32;
    let p_last = loop {
        index += 1;
        let (da, db) = (degree(cx.a, a), degree(cx.a, b));
        let delta = da - db;
        let row = step(cx, id, K_SUBRES_STEP, [da, db, delta], [NA, NA], index)?;
        let r = exec_nested(cx, OP_POLY_PREM, [a, b, NA], row)?.0;
        if cx.a.len[r as usize] == 0 {
            break Some(b);
        }
        if degree(cx.a, r) == 0 {
            break None;
        }
        // β = g·ψ^δ
        let beta = if delta == 0 || cell_one(cx.a, psi) {
            g
        } else {
            let k = constant(cx, row, delta)?;
            let pd = exec(cx, OP_POW, [psi, k, NA], row)?.0;
            cell_mul(cx, g, pd, row)?
        };
        let nb = if cell_one(cx.a, beta) {
            r
        } else {
            let bp = constant_poly(cx, beta);
            exec_nested(cx, OP_POLY_EXQUO, [r, bp, NA], row)?.0
        };
        a = b;
        b = nb;
        g = poly_coefs(cx.a, a)[0];
        psi = match delta {
            0 => psi,
            1 => g,
            _ => {
                let kd = constant(cx, row, delta)?;
                let num = exec(cx, OP_POW, [g, kd, NA], row)?.0;
                let kd1 = constant(cx, row, delta - 1)?;
                let den = exec(cx, OP_POW, [psi, kd1, NA], row)?.0;
                let (q, rem) = exec(cx, OP_DIVMOD, [num, den, NA], row)?;
                if sign_of(cx.a, rem[0]) != 0 {
                    return Err(ToolError::BadArg);
                }
                q
            }
        };
        cx.t.outs[row as usize] = [beta, psi];
    };
    let Some(p) = p_last else {
        let h = constant_poly(cx, one);
        return Ok((h, [x, y, NA, NA]));
    };
    let (pp, _) = exec_nested(cx, OP_POLY_CONTENT, [p, NA, NA], id)?;
    let h = monic(cx, pp, id)?;
    let lpp = poly_coefs(cx.a, pp)[0];
    let uq = exec_nested(cx, OP_POLY_EXQUO, [pf, pp, NA], id)?.0;
    let vq = exec_nested(cx, OP_POLY_EXQUO, [pg, pp, NA], id)?.0;
    let sf = cell_mul(cx, cf, lpp, id)?;
    let sg = cell_mul(cx, cg, lpp, id)?;
    let u = scale(cx, uq, sf, id)?;
    let v = scale(cx, vq, sg, id)?;
    Ok((h, [u, v, NA, NA]))
}

/// The primitive part (lc > 0) of the monic gcd of u and v (nested `POLY_GCD`, then `POLY_CONTENT`); the constant
/// polynomial 1 when they are coprime.
fn gcd_pp(cx: &mut Cx, u: u32, v: u32, parent: u32) -> R<u32> {
    let h = exec_nested(cx, OP_POLY_GCD, [u, v, NA], parent)?.0;
    if degree(cx.a, h) == 0 {
        return Ok(h);
    }
    Ok(exec_nested(cx, OP_POLY_CONTENT, [h, NA, NA], parent)?.0)
}

/// True for the constant polynomial 1.
fn poly_is_one(a: &Arena, p: u32) -> bool {
    a.len[p as usize] == 1 && degree(a, p) == 0 && cell_one(a, poly_coefs(a, p)[0])
}

/// `POLY_SQFREE`: Yun's algorithm over Z on the primitive part.
/// 1. c, p = `POLY_CONTENT`(f); deg p = 0 gives the empty list (f = 0 is refused by `validate`).
/// 2. g = pp(gcd(p, p′)); c₁ = p / g, d₁ = p′ / g − c₁′ (`EXQUO`, `DERIV`, `POLY_SUB`). When g = 1, c₁ = p and d₁ = 0,
/// with no call (Yun's identity, exact).
/// 3. While deg c_i > 0 (a `K_YUN_STEP` row, pos i): a_i = pp(gcd(c_i, d_i)), or a_i = c_i when d_i = 0 (gcd(c, 0) = c, and
/// c_i is primitive with lc > 0 by Gauss's lemma); c_{i+1} = c_i / a_i; d_{i+1} = d_i / a_i − c_{i+1}′ (not formed once
/// c_{i+1} is constant).
/// Every `EXQUO` is exact in Z[x] by Gauss's lemma (a primitive divisor over Q), and dividing c_i and d_i by the same a_i
/// keeps Yun's invariant up to their common scalar. **Two meanings of a nested `EXQUO` refusal:** here a
/// nested `BadArg` can only be an engine fault, so it propagates and the outer call ends `BadArg`, which the checker judges
/// `V_WRONG` on a nonzero, well-formed f. In `POLY_RATROOTS`, a refused trial division is the normal "not a
/// root" outcome; it has its own non-failing form.
fn poly_sqfree(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    let (p, caux) = exec_nested(cx, OP_POLY_CONTENT, [x, NA, NA], id)?;
    let c = caux[0];
    if degree(cx.a, p) == 0 {
        let l = push_list(cx.a, &[]);
        return Ok((l, [c, NA, NA, NA]));
    }
    let zero = make(cx, &BTreeMap::new());
    let dp = exec_nested(cx, OP_POLY_DERIV, [p, NA, NA], id)?.0;
    let g = gcd_pp(cx, p, dp, id)?;
    let (mut ci, mut di) = if poly_is_one(cx.a, g) {
        (p, zero)
    } else {
        let c1 = exec_nested(cx, OP_POLY_EXQUO, [p, g, NA], id)?.0;
        let q = exec_nested(cx, OP_POLY_EXQUO, [dp, g, NA], id)?.0;
        let c1d = exec_nested(cx, OP_POLY_DERIV, [c1, NA, NA], id)?.0;
        (c1, exec_nested(cx, OP_POLY_SUB, [q, c1d, NA], id)?.0)
    };
    let mut items = Vec::new();
    let mut i = 1u32;
    while degree(cx.a, ci) > 0 {
        let dzero = cx.a.len[di as usize] == 0;
        let row = step(cx, id, K_YUN_STEP, [i, degree(cx.a, ci), if dzero { NA } else { degree(cx.a, di) }], [NA, NA], i)?;
        let ai = if dzero { ci } else { gcd_pp(cx, ci, di, row)? };
        cx.t.outs[row as usize] = [ai, NA];
        items.push(ai);
        let one = poly_is_one(cx.a, ai);
        let cn = if one { ci } else { exec_nested(cx, OP_POLY_EXQUO, [ci, ai, NA], row)?.0 };
        let dn = if degree(cx.a, cn) == 0 {
            zero
        } else {
            let q = if dzero || one { di } else { exec_nested(cx, OP_POLY_EXQUO, [di, ai, NA], row)?.0 };
            let cnd = exec_nested(cx, OP_POLY_DERIV, [cn, NA, NA], row)?.0;
            exec_nested(cx, OP_POLY_SUB, [q, cnd, NA], row)?.0
        };
        ci = cn;
        di = dn;
        i += 1;
    }
    let l = push_list(cx.a, &items);
    Ok((l, [c, NA, NA, NA]))
}

/// The sign of x − y for two integers, by one traced `SUB`.
fn int_cmp(cx: &mut Cx, x: u32, y: u32, parent: u32) -> R<i8> {
    let d = exec(cx, OP_SUB, [x, y, NA], parent)?.0;
    Ok(sign_of(cx.a, d))
}

/// The positive divisors of a positive integer n (an arena row), ascending, as (value, arena row), by trial division:
/// i = 1, 2, …, one traced `DIVMOD`(n, i) per i, stopping once i > ⌊n/i⌋ (one traced `SUB` on two small integers instead
/// of i·i against n). The caller has bounded n by the size cap.
fn divisors(cx: &mut Cx, n: u32, parent: u32) -> R<Vec<(u64, u32)>> {
    let mut lo: Vec<(u64, u32)> = Vec::new();
    let mut hi: Vec<(u64, u32)> = Vec::new();
    let mut i = 1u32;
    loop {
        let ci = constant(cx, parent, i)?;
        let (q, r) = exec(cx, OP_DIVMOD, [n, ci, NA], parent)?;
        if int_cmp(cx, ci, q, parent)? > 0 {
            break;
        }
        if sign_of(cx.a, r[0]) == 0 {
            lo.push((i as u64, ci));
            let qv = to_i128(cx.a, q).unwrap_or(0) as u64;
            if qv != i as u64 {
                hi.push((qv, q));
            }
        }
        i += 1;
    }
    hi.reverse();
    lo.extend(hi);
    Ok(lo)
}

/// The value of a polynomial at x = 1 and at x = −1, by traced `ADD` / `SUB` over its coefficients.
fn at_plus_minus_one(cx: &mut Cx, g: u32, parent: u32) -> R<(u32, u32)> {
    let terms = view(cx.a, g);
    let mut s1 = constant(cx, parent, 0)?;
    let mut sm = s1;
    for (e, c) in terms {
        s1 = exec(cx, OP_ADD, [s1, c, NA], parent)?.0;
        sm = if e % 2 == 0 { exec(cx, OP_ADD, [sm, c, NA], parent)?.0 } else { exec(cx, OP_SUB, [sm, c, NA], parent)?.0 };
    }
    Ok((s1, sm))
}

/// `POLY_RATROOTS`, on g = pp(f)/x^k.
/// 1. c, p = `POLY_CONTENT`(f); deg p = 0 gives no roots, h = 1. x^k is stripped structurally (a `K_ZERO_ROOT` row; root 0
/// of multiplicity k).
/// 2. **The size cap, before any division:** g's end coefficients a₀ and a_n each have at most `RATROOTS_END_DIGITS` digits,
/// else `TooLarge`.
/// 3. The divisors of |a₀| and a_n by trial division; **the count cap** N = 2·d(|a₀|)·d(a_n) ≤ `RATROOTS_MAX_CANDIDATES`,
/// else `TooLarge`.
/// 4. Candidates p/q, q | a_n and p | a₀ with gcd(p, q) = 1, both signs: q ascending, then |p| ascending, then the negative
/// sign first. Each gets a `K_ROOT_CANDIDATE` row. The Cauchy filter (strict form, M = max over i < n of |a_i|) drops
/// |p|·|a_n| > q·(|a_n| + M); the optional g(±1) pre-test drops a candidate when (q − p) ∤ g(1) or (q + p) ∤ g(−1), skipping
/// the half whose divisor is 0 and a side where g(±1) = 0. Both are computed once, on the first g.
/// 5. A kept candidate is tried by synthetic division of the current quotient by q x − p (`try_exquo`, inline under its row,
/// not a nested `EXQUO` call); a failed try is data, not an error. A success divides it out and tries again.
/// 6. The roots are sorted by insertion with traced `RAT_CMP`; h is the last quotient (primitive with lc > 0 by Gauss's lemma).
fn poly_ratroots(cx: &mut Cx, x: u32, id: u32, pretest: bool) -> R<Out> {
    poly_ratroots_capped(cx, x, id, pretest, RATROOTS_END_DIGITS, RATROOTS_MAX_CANDIDATES)
}

/// `poly_ratroots` with its size and count caps as arguments, so `measure` can go past them.
fn poly_ratroots_capped(cx: &mut Cx, x: u32, id: u32, pretest: bool, end_digits: u32, max_cand: u64) -> R<Out> {
    let (p, caux) = exec_nested(cx, OP_POLY_CONTENT, [x, NA, NA], id)?;
    let c = caux[0];
    let mut roots: Vec<(u32, u32)> = Vec::new(); // (root value, multiplicity value)
    let terms = view(cx.a, p);
    let k = terms.last().map_or(0, |t| t.0);
    let mut g = p;
    if k > 0 && degree(cx.a, p) > 0 {
        step(cx, id, K_ZERO_ROOT, [k, NA, NA], [NA, NA], 0)?;
        let shifted: BTreeMap<u32, u32> = terms.iter().map(|&(e, cf)| (e - k, cf)).collect();
        g = make(cx, &shifted);
        let zero = constant(cx, id, 0)?;
        let kv = constant(cx, id, k)?;
        roots.push((zero, kv));
    }
    if degree(cx.a, g) > 0 {
        let gt = view(cx.a, g);
        let (an, a0) = (gt[0].1, gt[gt.len() - 1].1);
        if cx.a.len[an as usize] > end_digits || cx.a.len[a0 as usize] > end_digits {
            return Err(ToolError::TooLarge);
        }
        let a0abs = if sign_of(cx.a, a0) < 0 { negate(cx, id, a0)? } else { a0 };
        let dp = divisors(cx, a0abs, id)?;
        let dq = divisors(cx, an, id)?;
        if 2 * dp.len() as u64 * dq.len() as u64 > max_cand {
            return Err(ToolError::TooLarge);
        }
        // the Cauchy filter's right side, once: |a_n| + M, M = max over i < n of |a_i|
        let mut m = constant(cx, id, 0)?;
        for &(_, cf) in &gt[1..] {
            let abs = if sign_of(cx.a, cf) < 0 { negate(cx, id, cf)? } else { cf };
            if int_cmp(cx, abs, m, id)? > 0 {
                m = abs;
            }
        }
        let bound = exec(cx, OP_ADD, [an, m, NA], id)?.0;
        let pm = if pretest { Some(at_plus_minus_one(cx, g, id)?) } else { None };
        for &(qv, q) in &dq {
            for &(pv, pd) in &dp {
                if degree(cx.a, g) == 0 {
                    break;
                }
                if pv > 1 && qv > 1 {
                    let gg = exec(cx, OP_GCD, [pd, q, NA], id)?.0;
                    if !cell_one(cx.a, gg) {
                        continue;
                    }
                }
                let negp = negate(cx, id, pd)?;
                for neg in [true, false] {
                    if degree(cx.a, g) == 0 {
                        break;
                    }
                    let (pval, minus_p) = if neg { (negp, pd) } else { (pd, negp) };
                    let row = step(cx, id, K_ROOT_CANDIDATE, [pval, q, NA], [0, NA], 0)?;
                    // the Cauchy filter: drop |p|·|a_n| > q·(|a_n| + M)
                    let lhs = exec(cx, OP_MUL, [pd, an, NA], row)?.0;
                    let rhs = exec(cx, OP_MUL, [q, bound, NA], row)?.0;
                    if int_cmp(cx, lhs, rhs, row)? > 0 {
                        cx.t.pos[row as usize] = 1;
                        continue;
                    }
                    if let Some((g1, gm1)) = pm {
                        let mut drop = false;
                        // (q − p) | g(1), unless q − p = 0 (r = 1) or g(1) = 0
                        if sign_of(cx.a, g1) != 0 {
                            let d = exec(cx, OP_SUB, [q, pval, NA], row)?.0;
                            if sign_of(cx.a, d) != 0 {
                                let rem = exec(cx, OP_DIVMOD, [g1, d, NA], row)?.1[0];
                                drop = sign_of(cx.a, rem) != 0;
                            }
                        }
                        // (q + p) | g(−1), unless q + p = 0 (r = −1) or g(−1) = 0
                        if !drop && sign_of(cx.a, gm1) != 0 {
                            let d = exec(cx, OP_ADD, [q, pval, NA], row)?.0;
                            if sign_of(cx.a, d) != 0 {
                                let rem = exec(cx, OP_DIVMOD, [gm1, d, NA], row)?.1[0];
                                drop = sign_of(cx.a, rem) != 0;
                            }
                        }
                        if drop {
                            cx.t.pos[row as usize] = 2;
                            continue;
                        }
                    }
                    let mut lin = BTreeMap::new();
                    lin.insert(1u32, q);
                    lin.insert(0u32, minus_p);
                    let divisor = make(cx, &lin);
                    let mut mult = 0u32;
                    while degree(cx.a, g) > 0 {
                        match try_exquo(cx, g, divisor, row, None)? {
                            Some(quot) => {
                                g = quot;
                                mult += 1;
                            }
                            None => break,
                        }
                    }
                    cx.t.outs[row as usize] = [mult, NA];
                    if mult > 0 {
                        let r = if qv == 1 {
                            pval
                        } else {
                            let rr = exec(cx, OP_RAT_REDUCE, [pval, q, NA], row)?.0;
                            demote(cx.a, rr)
                        };
                        let mv = constant(cx, row, mult)?;
                        roots.push((r, mv));
                    }
                }
            }
        }
    }
    // insertion sort by traced RAT_CMP
    let mut sorted: Vec<(u32, u32)> = Vec::with_capacity(roots.len());
    for rt in roots {
        let mut at = sorted.len();
        while at > 0 {
            let o = exec(cx, OP_RAT_CMP, [sorted[at - 1].0, rt.0, NA], id)?.0;
            if sign_of(cx.a, o) > 0 {
                at -= 1;
            } else {
                break;
            }
        }
        sorted.insert(at, rt);
    }
    let h = if degree(cx.a, g) == 0 {
        let one = constant(cx, id, 1)?;
        constant_poly(cx, one)
    } else {
        g
    };
    let rl: Vec<u32> = sorted.iter().map(|r| r.0).collect();
    let ml: Vec<u32> = sorted.iter().map(|r| r.1).collect();
    let roots_list = push_list(cx.a, &rl);
    let mults_list = push_list(cx.a, &ml);
    Ok((roots_list, [mults_list, h, c, NA]))
}

// ------------------------------------------------------------------ POLY_FACTOR

/// `POLY_FACTOR`'s degree caps by tier (5 / 10 / 20 digits), for inputs that pass the square-free shortcut.
/// Measured in the test suite; rational never above integer.
/// At 20 digits the cap fell to 31 when the degree-32 case (S₅) passed 1M rows, and returned to 32 once the coefficient bound was added (S₅: 153,570 rows).
pub const FACTOR_CAPS_INT: [u32; 3] = [48, 40, 32];
pub const FACTOR_CAPS_RAT: [u32; 3] = [20, 10, 4];
/// The Yun path's degree caps: inputs whose shortcut fails, never above `POLY_SQFREE`'s.
pub const FACTOR_YUN_CAPS_INT: [u32; 3] = [9, 6, 5];
pub const FACTOR_YUN_CAPS_RAT: [u32; 3] = [4, 3, 2];
/// The square-free shortcut tries up to this many odd primes not dividing lc(g): all 24 scan primes.
pub const FACTOR_SHORTCUT_PRIMES: usize = 24;
/// The good-prime scan visits the odd primes below 100, these 24.
pub const FACTOR_SCAN_PRIMES: usize = 24;
/// The prime rule counts this many good primes.
pub const FACTOR_GOOD_PRIMES: usize = 5;
/// The largest factor count r at the chosen prime that is answered, set by the measured rows.
pub const FACTOR_MAX_R: u64 = 16;

pub fn factor_yun_cap(digits: u32, rational: bool) -> u32 {
    let c = if rational { FACTOR_YUN_CAPS_RAT } else { FACTOR_YUN_CAPS_INT };
    tier(digits, c[0], c[1], c[2])
}

pub fn factor_cap(digits: u32, rational: bool) -> u32 {
    let c = if rational { FACTOR_CAPS_RAT } else { FACTOR_CAPS_INT };
    tier(digits, c[0], c[1], c[2])
}

/// The first n odd primes.
pub fn odd_primes(n: usize) -> Vec<u64> {
    let mut v = Vec::with_capacity(n);
    let mut q = 3u64;
    while v.len() < n {
        if (3..q).step_by(2).take_while(|d| d * d <= q).all(|d| q % d != 0) {
            v.push(q);
        }
        q += 2;
    }
    v
}

const MP_REDUCE: u32 = 0;
const MP_DERIV: u32 = 1;
const MP_REM: u32 = 2;
const MP_GCD: u32 = 3;
const MP_MULMOD: u32 = 4;
const MP_XP: u32 = 5;
const MP_QROW: u32 = 6;
const MP_ELIM: u32 = 7;
const MP_NULL: u32 = 8;
const MP_SPLIT: u32 = 9;

/// A traced mod-p context: every operation is a `K_MODP_STEP` row under one `K_MODP_POLY` row.
struct Mp {
    p: u64,
    row: u32,
}

impl Mp {
    fn open(cx: &mut Cx, parent: u32, p: u64, kind: u32, index: u32) -> R<Mp> {
        let row = step(cx, parent, K_MODP_POLY, [p as u32, kind, index], [NA, NA], 0)?;
        Ok(Mp { p, row })
    }
    /// acc + x·y mod p (a zero product is a structural zero, not traced).
    fn fma(&self, cx: &mut Cx, acc: u64, x: u64, y: u64) -> R<u64> {
        if x == 0 || y == 0 {
            return Ok(acc);
        }
        let r = (acc + x * y) % self.p;
        step(cx, self.row, K_MODP_STEP, [x as u32, y as u32, acc as u32], [r as u32, NA], 0)?;
        Ok(r)
    }
    /// acc − x·y mod p.
    fn fms(&self, cx: &mut Cx, acc: u64, x: u64, y: u64) -> R<u64> {
        if x == 0 || y == 0 {
            return Ok(acc);
        }
        let r = (acc + self.p - x * y % self.p) % self.p;
        step(cx, self.row, K_MODP_STEP, [x as u32, y as u32, acc as u32], [r as u32, NA], 1)?;
        Ok(r)
    }
    /// The inverse of x ≠ 0 mod p, a micro-op checked by x·y ≡ 1.
    fn inv(&self, cx: &mut Cx, x: u64) -> R<u64> {
        let (mut b, mut e, mut y) = (x % self.p, self.p - 2, 1u64);
        while e > 0 {
            if e & 1 == 1 {
                y = y * b % self.p;
            }
            b = b * b % self.p;
            e >>= 1;
        }
        step(cx, self.row, K_MODP_STEP, [x as u32, NA, NA], [y as u32, NA], 2)?;
        Ok(y)
    }
}

fn mp_trim(v: &mut Vec<u64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

/// a mod b (b ≠ 0), dense, lowest degree first.
fn mp_rem(cx: &mut Cx, parent: u32, p: u64, a: &[u64], b: &[u64], index: u32) -> R<Vec<u64>> {
    let m = Mp::open(cx, parent, p, MP_REM, index)?;
    let mut a = a.to_vec();
    mp_trim(&mut a);
    let lb = *b.last().unwrap();
    let inv = if lb == 1 { 1 } else { m.inv(cx, lb)? };
    while a.len() >= b.len() {
        let top = *a.last().unwrap();
        let shift = a.len() - b.len();
        if top != 0 {
            let c = if inv == 1 { top } else { m.fma(cx, 0, top, inv)? };
            for j in 0..b.len() - 1 {
                a[shift + j] = m.fms(cx, a[shift + j], c, b[j])?;
            }
        }
        // the leading term cancels by construction (a structural zero)
        a.pop();
        mp_trim(&mut a);
    }
    Ok(a)
}

/// The monic gcd of a and b mod p.
fn mp_gcd(cx: &mut Cx, parent: u32, p: u64, a: &[u64], b: &[u64]) -> R<Vec<u64>> {
    let m = Mp::open(cx, parent, p, MP_GCD, 0)?;
    let (mut x, mut y) = (a.to_vec(), b.to_vec());
    mp_trim(&mut x);
    mp_trim(&mut y);
    let mut i = 0;
    while !y.is_empty() {
        let r = mp_rem(cx, m.row, p, &x, &y, i)?;
        x = y;
        y = r;
        i += 1;
    }
    if let Some(&l) = x.last() {
        if l != 1 {
            let inv = m.inv(cx, l)?;
            for c in x.iter_mut() {
                *c = m.fma(cx, 0, *c, inv)?;
            }
        }
    }
    Ok(x)
}

/// Whether h mod p (degree preserved) is square-free: gcd(h, h′) = 1 with h′ ≠ 0.
fn mp_squarefree(cx: &mut Cx, parent: u32, p: u64, h: &[u64]) -> R<bool> {
    let m = Mp::open(cx, parent, p, MP_DERIV, 0)?;
    let mut d = vec![0u64; h.len().saturating_sub(1)];
    for i in 1..h.len() {
        d[i - 1] = m.fma(cx, 0, i as u64 % p, h[i])?;
    }
    mp_trim(&mut d);
    if d.is_empty() {
        return Ok(false);
    }
    Ok(mp_gcd(cx, parent, p, h, &d)?.len() == 1)
}

/// a·b mod h.
fn mp_mulmod(cx: &mut Cx, parent: u32, p: u64, a: &[u64], b: &[u64], h: &[u64], index: u32) -> R<Vec<u64>> {
    let m = Mp::open(cx, parent, p, MP_MULMOD, index)?;
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = vec![0u64; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] = m.fma(cx, out[i + j], x, y)?;
        }
    }
    mp_rem(cx, m.row, p, &out, h, 0)
}

/// Berlekamp's factor count r = n − rank(Q − I) for a square-free h mod p, traced row by row, and with `basis` the
/// null space's basis: polynomials v with v^p ≡ v mod h, from the reduced echelon form of (Q − I)ᵀ.
fn berlekamp(cx: &mut Cx, parent: u32, p: u64, h: &[u64], basis: bool) -> R<(u64, Vec<Vec<u64>>)> {
    let n = h.len() - 1;
    // x^p mod h by repeated squaring
    let xrow = Mp::open(cx, parent, p, MP_XP, 0)?;
    let mut acc = vec![1u64];
    let bits = 64 - p.leading_zeros();
    for b in (0..bits).rev() {
        acc = mp_mulmod(cx, xrow.row, p, &acc.clone(), &acc, h, 2 * b)?;
        if (p >> b) & 1 == 1 {
            acc = mp_mulmod(cx, xrow.row, p, &acc, &[0, 1], h, 2 * b + 1)?;
        }
    }
    let xp = acc;
    // Q's rows: x^{ip} mod h, minus the identity; stored transposed, m[j][i] = (Q − I)[i][j]
    let mut m: Vec<Vec<u64>> = vec![vec![0u64; n]; n];
    let mut cur = vec![1u64];
    for i in 0..n {
        let qr = Mp::open(cx, parent, p, MP_QROW, i as u32)?;
        if i > 0 {
            cur = mp_mulmod(cx, qr.row, p, &cur, &xp, h, 0)?;
        }
        let mut row = cur.clone();
        row.resize(n, 0);
        row[i] = qr.fms(cx, row[i], 1, 1)?;
        for j in 0..n {
            m[j][i] = row[j];
        }
    }
    // reduced echelon form by Gaussian elimination mod p
    let mut rank = 0usize;
    let mut pivots: Vec<(usize, u64)> = Vec::new(); // (pivot column, the pivot's inverse)
    for col in 0..n {
        let Some(piv) = (rank..n).find(|&r| m[r][col] != 0) else { continue };
        m.swap(rank, piv);
        let e = Mp::open(cx, parent, p, MP_ELIM, col as u32)?;
        let inv = e.inv(cx, m[rank][col])?;
        for r in 0..n {
            if r == rank || m[r][col] == 0 {
                continue;
            }
            let f = e.fma(cx, 0, m[r][col], inv)?;
            for c in col..n {
                let v = m[rank][c];
                m[r][c] = e.fms(cx, m[r][c], f, v)?;
            }
        }
        pivots.push((col, inv));
        rank += 1;
    }
    let r = (n - rank) as u64;
    let mut out = Vec::new();
    if basis {
        // one vector per free column f: v[f] = 1, v[pivot column] = −m[row][f] / pivot
        let is_pivot: Vec<bool> = (0..n).map(|c| pivots.iter().any(|&(pc, _)| pc == c)).collect();
        for f in (0..n).filter(|&c| !is_pivot[c]) {
            let nv = Mp::open(cx, parent, p, MP_NULL, f as u32)?;
            let mut v = vec![0u64; n];
            v[f] = 1;
            for (row, &(pc, inv)) in pivots.iter().enumerate() {
                if m[row][f] != 0 {
                    v[pc] = nv.fms(cx, 0, m[row][f], inv)?;
                }
            }
            mp_trim(&mut v);
            out.push(v);
        }
    }
    Ok((r, out))
}

fn berlekamp_r(cx: &mut Cx, parent: u32, p: u64, h: &[u64]) -> R<u64> {
    Ok(berlekamp(cx, parent, p, h, false)?.0)
}

/// Berlekamp's splitting of a monic square-free h mod p into its r monic irreducible factors, traced: for each basis
/// vector v and each factor u not yet irreducible, gcd(u, v − s) for s = 0 … p − 1 (`K_MODP_POLY` kind 9), its proper divisors
/// replacing u. Their product is u, since u = ∏ₛ gcd(u, v − s).
fn berlekamp_split(cx: &mut Cx, parent: u32, p: u64, h: &[u64], basis: &[Vec<u64>], r: usize) -> R<Vec<Vec<u64>>> {
    let mut fs: Vec<Vec<u64>> = vec![h.to_vec()];
    for (bi, v) in basis.iter().enumerate() {
        if fs.len() >= r {
            break;
        }
        if v.len() <= 1 {
            continue;
        }
        let mut next = Vec::new();
        for u in fs {
            if u.len() <= 2 {
                next.push(u);
                continue;
            }
            let sp = Mp::open(cx, parent, p, MP_SPLIT, bi as u32)?;
            let du = u.len() - 1;
            let mut pieces: Vec<Vec<u64>> = Vec::new();
            let mut got = 0usize;
            for s in 0..p {
                let mut w = v.clone();
                if s != 0 {
                    w[0] = sp.fms(cx, w[0], s, 1)?;
                }
                mp_trim(&mut w);
                if w.is_empty() {
                    continue;
                }
                let g = mp_gcd(cx, sp.row, p, &u, &w)?;
                if g.len() > 1 {
                    got += g.len() - 1;
                    pieces.push(g);
                }
                if got == du {
                    break;
                }
            }
            if pieces.len() >= 2 && got == du {
                next.extend(pieces);
            } else {
                next.push(u);
            }
        }
        fs = next;
    }
    Ok(fs)
}

// ---------------------------------------------------------------- the coarse work mod p^k

/// Units of coarse work (one big-integer multiplication each), counted for measurement only.
pub static FACTOR_UNITS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn unit() {
    FACTOR_UNITS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// A non-negative big integer for the coarse steps: base-2^32 limbs, least significant first, no high zero limbs.
pub(crate) type Nat = Vec<u32>;

pub(crate) fn nat_trim(mut x: Nat) -> Nat {
    while x.last() == Some(&0) {
        x.pop();
    }
    x
}

pub(crate) fn nat_u64(x: u64) -> Nat {
    nat_trim(vec![x as u32, (x >> 32) as u32])
}

pub(crate) fn nat_cmp(x: &[u32], y: &[u32]) -> std::cmp::Ordering {
    x.len().cmp(&y.len()).then_with(|| x.iter().rev().cmp(y.iter().rev()))
}

pub(crate) fn nat_add(x: &[u32], y: &[u32]) -> Nat {
    let mut out = Vec::with_capacity(x.len().max(y.len()) + 1);
    let mut c = 0u64;
    for i in 0..x.len().max(y.len()) {
        let t = *x.get(i).unwrap_or(&0) as u64 + *y.get(i).unwrap_or(&0) as u64 + c;
        out.push(t as u32);
        c = t >> 32;
    }
    out.push(c as u32);
    nat_trim(out)
}

/// x − y, x ≥ y.
pub(crate) fn nat_sub(x: &[u32], y: &[u32]) -> Nat {
    let mut out = Vec::with_capacity(x.len());
    let mut b = 0i64;
    for i in 0..x.len() {
        let t = x[i] as i64 - *y.get(i).unwrap_or(&0) as i64 - b;
        out.push(t as u32);
        b = (t < 0) as i64;
    }
    nat_trim(out)
}

pub(crate) fn nat_mul(x: &[u32], y: &[u32]) -> Nat {
    unit();
    if x.is_empty() || y.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u32; x.len() + y.len()];
    for (i, &a) in x.iter().enumerate() {
        let mut c = 0u64;
        for (j, &b) in y.iter().enumerate() {
            let t = out[i + j] as u64 + a as u64 * b as u64 + c;
            out[i + j] = t as u32;
            c = t >> 32;
        }
        out[i + y.len()] = c as u32;
    }
    nat_trim(out)
}

pub(crate) fn nat_divrem_small(x: &[u32], d: u32) -> (Nat, u32) {
    let mut q = vec![0u32; x.len()];
    let mut r = 0u64;
    for i in (0..x.len()).rev() {
        let t = (r << 32) | x[i] as u64;
        q[i] = (t / d as u64) as u32;
        r = t % d as u64;
    }
    (nat_trim(q), r as u32)
}

/// (x div y, x mod y), y ≠ 0 (Knuth, Algorithm D).
pub(crate) fn nat_divrem(x: &[u32], y: &[u32]) -> (Nat, Nat) {
    if nat_cmp(x, y) == std::cmp::Ordering::Less {
        return (Vec::new(), x.to_vec());
    }
    if y.len() == 1 {
        let (q, r) = nat_divrem_small(x, y[0]);
        return (q, nat_u64(r as u64));
    }
    let s = y.last().unwrap().leading_zeros();
    let shl = |v: &[u32], extra: bool| -> Vec<u32> {
        let mut out = Vec::with_capacity(v.len() + 1);
        let mut c = 0u32;
        for &w in v {
            out.push(if s == 0 { w } else { (w << s) | c });
            c = if s == 0 { 0 } else { w >> (32 - s) };
        }
        if extra {
            out.push(c);
        }
        out
    };
    let b = shl(y, false);
    let mut a = shl(x, true);
    let n = b.len();
    let m = a.len() - n;
    let mut q = vec![0u32; m];
    let (b1, b2) = (b[n - 1] as u64, b[n - 2] as u64);
    for j in (0..m).rev() {
        let num = ((a[j + n] as u64) << 32) | a[j + n - 1] as u64;
        let mut qh = num / b1;
        let mut rh = num % b1;
        while qh >> 32 != 0 || qh * b2 > ((rh << 32) | a[j + n - 2] as u64) {
            qh -= 1;
            rh += b1;
            if rh >> 32 != 0 {
                break;
            }
        }
        let mut borrow = 0i64;
        let mut carry = 0u64;
        for i in 0..n {
            let pr = qh * b[i] as u64 + carry;
            carry = pr >> 32;
            let t = a[i + j] as i64 - borrow - (pr & 0xffff_ffff) as i64;
            a[i + j] = t as u32;
            borrow = (t < 0) as i64;
        }
        let t = a[j + n] as i64 - borrow - carry as i64;
        a[j + n] = t as u32;
        if t < 0 {
            qh -= 1;
            let mut c = 0u64;
            for i in 0..n {
                let sum = a[i + j] as u64 + b[i] as u64 + c;
                a[i + j] = sum as u32;
                c = sum >> 32;
            }
            a[j + n] = a[j + n].wrapping_add(c as u32);
        }
        q[j] = qh as u32;
    }
    let mut r = vec![0u32; n];
    for i in 0..n {
        r[i] = if s == 0 { a[i] } else { (a[i] >> s) | (a[i + 1] << (32 - s)) };
    }
    (nat_trim(q), nat_trim(r))
}

fn nat_mod(x: &[u32], m: &[u32]) -> Nat {
    nat_divrem(x, m).1
}

/// An integer value's (negative, magnitude).
fn nat_of(a: &Arena, v: u32) -> (bool, Nat) {
    let mut x: Nat = Vec::new();
    for &d in digits_of(a, v).iter().rev() {
        x = nat_add(&nat_mul_small(&x, 10), &nat_u64(d as u64));
    }
    (sign_of(a, v) < 0, x)
}

pub(crate) fn nat_mul_small(x: &[u32], k: u32) -> Nat {
    let mut out = Vec::with_capacity(x.len() + 1);
    let mut c = 0u64;
    for &w in x {
        let t = w as u64 * k as u64 + c;
        out.push(t as u32);
        c = t >> 32;
    }
    out.push(c as u32);
    nat_trim(out)
}

/// The decimal digits of x, least significant first.
fn nat_digits(x: &[u32]) -> Vec<u8> {
    let mut v = x.to_vec();
    let mut out = Vec::new();
    while !v.is_empty() {
        let (q, r) = nat_divrem_small(&v, 10);
        out.push(r as u8);
        v = q;
    }
    out
}

/// A signed integer x reduced into 0 … m − 1.
fn nat_residue(neg: bool, x: &[u32], m: &[u32]) -> Nat {
    let r = nat_mod(x, m);
    if neg && !r.is_empty() {
        nat_sub(m, &r)
    } else {
        r
    }
}

fn nat_isqrt(x: &[u32]) -> Nat {
    let bits = x.len() * 32;
    let mut r: Nat = Vec::new();
    for bit in (0..=bits / 2 + 1).rev() {
        let mut t = r.clone();
        t.resize(t.len().max(bit / 32 + 1), 0);
        t[bit / 32] |= 1 << (bit % 32);
        let t = nat_trim(t);
        if nat_cmp(&nat_mul(&t, &t), x) != std::cmp::Ordering::Greater {
            r = t;
        }
    }
    r
}

// untraced polynomial helpers mod a small p (dense, lowest degree first), for the lifting's Bézout factors
fn pm_mul(x: &[u64], y: &[u64], p: u64) -> Vec<u64> {
    if x.is_empty() || y.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u64; x.len() + y.len() - 1];
    for (i, &a) in x.iter().enumerate() {
        for (j, &b) in y.iter().enumerate() {
            out[i + j] = (out[i + j] + a * b) % p;
        }
    }
    mp_trimmed(out)
}

fn mp_trimmed(mut v: Vec<u64>) -> Vec<u64> {
    mp_trim(&mut v);
    v
}

fn pm_inv(x: u64, p: u64) -> u64 {
    let (mut b, mut e, mut y) = (x % p, p - 2, 1u64);
    while e > 0 {
        if e & 1 == 1 {
            y = y * b % p;
        }
        b = b * b % p;
        e >>= 1;
    }
    y
}

fn pm_divrem(x: &[u64], y: &[u64], p: u64) -> (Vec<u64>, Vec<u64>) {
    let mut r = mp_trimmed(x.to_vec());
    let y = mp_trimmed(y.to_vec());
    if r.len() < y.len() {
        return (Vec::new(), r);
    }
    let inv = pm_inv(*y.last().unwrap(), p);
    let mut q = vec![0u64; r.len() - y.len() + 1];
    while r.len() >= y.len() && !r.is_empty() {
        let sh = r.len() - y.len();
        let c = r.last().unwrap() * inv % p;
        q[sh] = c;
        for (j, &b) in y.iter().enumerate() {
            r[sh + j] = (r[sh + j] + p - c * b % p) % p;
        }
        mp_trim(&mut r);
    }
    (mp_trimmed(q), r)
}

/// The inverse of a modulo m (coprime) mod p, by the extended Euclid.
fn pm_inverse_mod(a: &[u64], m: &[u64], p: u64) -> Vec<u64> {
    let (mut r0, mut r1) = (m.to_vec(), pm_divrem(a, m, p).1);
    let (mut s0, mut s1): (Vec<u64>, Vec<u64>) = (Vec::new(), vec![1]);
    while !r1.is_empty() {
        let (q, r) = pm_divrem(&r0, &r1, p);
        let qs = pm_mul(&q, &s1, p);
        let mut s2 = s0.clone();
        s2.resize(s2.len().max(qs.len()), 0);
        for (i, &c) in qs.iter().enumerate() {
            s2[i] = (s2[i] + p - c) % p;
        }
        r0 = r1;
        r1 = r;
        s0 = s1;
        s1 = mp_trimmed(s2);
    }
    // r0 is a nonzero constant
    let c = pm_inv(r0[0], p);
    pm_divrem(&s0.iter().map(|&x| x * c % p).collect::<Vec<_>>(), m, p).1
}

/// Linear Hensel lifting (chosen over quadratic because the lift is unique, k ≤ about 100 at the caps, and it is the
/// simpler to get right): from lc·∏uᵢ ≡ h mod p (uᵢ monic, pairwise coprime) to the unique monic lifts mod p^k. Step j computes
/// e = (h − lc·∏uᵢ)/p^j mod p and adds p^j·(e·lc⁻¹·sᵢ mod uᵢ) to each uᵢ, with sᵢ = (∏_{l≠i} u_l)⁻¹ mod uᵢ. One `K_HENSEL_STEP`
/// row per step, nothing else traced.
fn hensel_lift(cx: &mut Cx, parent: u32, p: u64, h: &[(bool, Nat)], us: &[Vec<u64>], k: u32) -> R<Vec<Vec<Nat>>> {
    let r = us.len();
    let n = h.len() - 1;
    let lc = &h[n];
    let lcp = nat_divrem_small(&lc.1, p as u32).1 as u64;
    let lcp = if lc.0 && lcp != 0 { p - lcp } else { lcp };
    let lc_inv = pm_inv(lcp, p);
    let s: Vec<Vec<u64>> = (0..r)
        .map(|i| {
            let mut other = vec![1u64];
            for (l, u) in us.iter().enumerate() {
                if l != i {
                    other = pm_mul(&other, u, p);
                }
            }
            pm_inverse_mod(&other, &us[i], p)
        })
        .collect();
    let mut lifted: Vec<Vec<Nat>> = us.iter().map(|u| u.iter().map(|&c| nat_u64(c)).collect()).collect();
    let pn = nat_u64(p);
    let mut pj = pn.clone(); // p^j
    for j in 1..k {
        let m = nat_mul(&pj, &pn); // p^{j+1}
        // lc·∏uᵢ mod p^{j+1}
        let mut prod: Vec<Nat> = vec![nat_residue(lc.0, &lc.1, &m)];
        for u in &lifted {
            let mut out: Vec<Nat> = vec![Vec::new(); prod.len() + u.len() - 1];
            for (a, x) in prod.iter().enumerate() {
                if x.is_empty() {
                    continue;
                }
                for (b, y) in u.iter().enumerate() {
                    if !y.is_empty() {
                        out[a + b] = nat_add(&out[a + b], &nat_mul(x, y));
                    }
                }
            }
            prod = out.into_iter().map(|c| nat_mod(&c, &m)).collect();
        }
        // e = (h − prod)/p^j mod p
        let mut e = vec![0u64; n + 1];
        for c in 0..=n {
            let hc = nat_residue(h[c].0, &h[c].1, &m);
            let pc = prod.get(c).cloned().unwrap_or_default();
            let d = if nat_cmp(&hc, &pc) == std::cmp::Ordering::Less { nat_sub(&nat_add(&hc, &m), &pc) } else { nat_sub(&hc, &pc) };
            let (q, _) = nat_divrem(&d, &pj);
            e[c] = q.first().copied().unwrap_or(0) as u64 % p;
        }
        let e = mp_trimmed(e);
        let el: Vec<u64> = e.iter().map(|&x| x * lc_inv % p).collect();
        for i in 0..r {
            let d = pm_divrem(&pm_mul(&el, &s[i], p), &us[i], p).1;
            for (c, &dc) in d.iter().enumerate() {
                if dc != 0 {
                    lifted[i][c] = nat_add(&lifted[i][c], &nat_mul(&pj, &nat_u64(dc)));
                }
            }
        }
        step(cx, parent, K_HENSEL_STEP, [p as u32, j + 1, r as u32], [NA, NA], 0)?;
        pj = m;
    }
        // Debug builds only (the lift is untraced): lc·∏uᵢ ≡ h mod p^k
    #[cfg(debug_assertions)]
    {
        let mut prod: Vec<Nat> = vec![nat_residue(lc.0, &lc.1, &pj)];
        for u in &lifted {
            let mut out: Vec<Nat> = vec![Vec::new(); prod.len() + u.len() - 1];
            for (a, x) in prod.iter().enumerate() {
                for (b, y) in u.iter().enumerate() {
                    out[a + b] = nat_add(&out[a + b], &nat_mul(x, y));
                }
            }
            prod = out.into_iter().map(|c| nat_mod(&c, &pj)).collect();
        }
        for c in 0..=n {
            debug_assert!(nat_residue(h[c].0, &h[c].1, &pj) == prod[c], "the lift is wrong at coefficient {c}");
        }
    }
    Ok(lifted)
}

/// The lift target: k with p^k > 2·|lc h|·B, B Mignotte's bound (Cohen, Theorem 3.5.1) at m = ⌊n/2⌋:
/// max_j C(m − 1, j)·⌈‖h‖₂⌉ + C(m − 1, j − 1)·|lc h|.
fn lift_power(h: &[(bool, Nat)], p: u64) -> u32 {
    let n = h.len() - 1;
    let target = nat_mul_small(&coeff_bound(h, &h_norm(h), (n / 2).max(1), None), 2);
    let (mut pk, mut k) = (nat_u64(p), 1u32);
    while nat_cmp(&pk, &target) != std::cmp::Ordering::Greater {
        pk = nat_mul_small(&pk, p as u32);
        k += 1;
    }
    k
}

#[cfg(test)]
thread_local! {
    /// Skip recombination's coefficient pre-test on this thread, so that false candidates reach the trial division and its early
    /// stop. It exists only in this crate's own test build.
    static SKIP_COEFF_PRETEST: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
fn skip_coeff_pretest() -> bool {
    SKIP_COEFF_PRETEST.with(|c| c.get())
}

#[cfg(not(test))]
const fn skip_coeff_pretest() -> bool {
    false
}

/// N = ⌊√Σ hᵢ²⌋ + 1, ‖h‖₂ rounded up (one above when the sum is a square), for Mignotte's bound.
fn h_norm(h: &[(bool, Nat)]) -> Nat {
    let mut sq: Nat = Vec::new();
    for (_, c) in h {
        sq = nat_add(&sq, &nat_mul(c, c));
    }
    nat_add(&nat_isqrt(&sq), &nat_u64(1))
}

/// |lc h|·B_j, B_j = C(m − 1, j)·N + C(m − 1, j − 1)·|lc h| (Cohen, Theorem 3.5.1): every coefficient j of a degree-m factor of h,
/// scaled to leading coefficient lc h, is at most this in size. `j = None`: the largest over j = 0 … m.
fn coeff_bound(h: &[(bool, Nat)], norm: &Nat, m: usize, j: Option<usize>) -> Nat {
    let lc = &h[h.len() - 1].1;
    let binom = |a: i64, b: i64| -> u128 {
        if a < 0 || b < 0 || b > a {
            return 0;
        }
        (0..b).fold(1u128, |acc, i| acc * (a - i) as u128 / (i + 1) as u128)
    };
    let nat_u128 = |x: u128| nat_trim(vec![x as u32, (x >> 32) as u32, (x >> 64) as u32, (x >> 96) as u32]);
    let bj = |j: usize| {
        let (m, j) = (m as i64, j as i64);
        nat_add(&nat_mul(&nat_u128(binom(m - 1, j)), norm), &nat_mul(&nat_u128(binom(m - 1, j - 1)), lc))
    };
    let b = match j {
        Some(j) => bj(j),
        None => (0..=m).map(bj).max_by(|x, y| nat_cmp(x, y)).unwrap_or_default(),
    };
    nat_mul(lc, &b)
}

/// x mod m into the symmetric range, as an integer value in the arena.
fn sym_value(cx: &mut Cx, x: &[u32], m: &[u32]) -> u32 {
    if nat_cmp(&nat_mul_small(x, 2), m) == std::cmp::Ordering::Greater {
        push_int(cx.a, -1, &nat_digits(&nat_sub(m, x)))
    } else if x.is_empty() {
        push_int(cx.a, 0, &[])
    } else {
        push_int(cx.a, 1, &nat_digits(x))
    }
}

/// The dense signed integer coefficients of an integer polynomial, lowest degree first.
fn int_dense(a: &Arena, h: u32) -> Vec<(bool, Nat)> {
    let t = view(a, h);
    let mut out = vec![(false, Nat::new()); t[0].0 as usize + 1];
    for &(e, c) in &t {
        out[e as usize] = nat_of(a, c);
    }
    out
}

/// Recombination: subsets T of the remaining lifted factors by count s = 1, 2, … while 2s ≤ the count,
/// lexicographic in the factors' order; the side of degree ≤ ⌊n′/2⌋ (T or its complement) is tested: its constant term
/// lc·∏u(0) mod p^k (symmetric) must divide lc·h(0) (coarse); then its whole candidate G = lc·∏u mod p^k (coarse), pp(G) by a nested
/// `POLY_CONTENT`, and the trial division of h by pp(G) over Z, traced.
/// On success T's modular factors leave the set and T's factor is recorded: pp(G) when the side is T (h becomes the quotient), the
/// quotient when the side is the complement (h becomes pp(G)). One `K_RECOMBINE` row per subset tried.
/// A candidate past Mignotte's per-coefficient bound is dropped before the division (outcome 4, a `K_COEFF_BOUND` row), and a
/// division stops at the first quotient coefficient past the cofactor's bound.
fn recombine(cx: &mut Cx, parent: u32, h0: u32, lifted: Vec<Vec<Nat>>, m: &[u32]) -> R<Vec<u32>> {
    let mut found = Vec::new();
    let mut h = h0;
    let mut rem: Vec<usize> = (0..lifted.len()).collect();
    let mut s = 1usize;
    while 2 * s <= rem.len() {
        let hd = int_dense(cx.a, h);
        let n = hd.len() - 1;
        let lc = nat_residue(hd[n].0, &hd[n].1, m);
        let lch0 = nat_mul(&hd[n].1, &hd[0].1);
        let norm = h_norm(&hd);
        let mut idx: Vec<usize> = (0..s).collect();
        let mut rank = 0u32;
        let mut accepted = false;
        loop {
            let t: Vec<usize> = idx.iter().map(|&i| rem[i]).collect();
            let deg_t: usize = t.iter().map(|&i| lifted[i].len() - 1).sum();
            let side: Vec<usize> = if 2 * deg_t <= n { t.clone() } else { rem.iter().copied().filter(|i| !t.contains(i)).collect() };
            let row = step(cx, parent, K_RECOMBINE, [s as u32, rank, 1], [NA, h], 0)?;
            rank += 1;
            // the constant-term test
            let mut c0 = lc.clone();
            for &i in &side {
                c0 = nat_mod(&nat_mul(&c0, &lifted[i][0]), m);
            }
            let c0s = if nat_cmp(&nat_mul_small(&c0, 2), m) == std::cmp::Ordering::Greater { nat_sub(m, &c0) } else { c0 };
            let passes = !c0s.is_empty() && nat_mod(&lch0, &c0s).is_empty();
            if passes {
                // the whole candidate
                let mut g: Vec<Nat> = vec![lc.clone()];
                for &i in &side {
                    let u = &lifted[i];
                    let mut out: Vec<Nat> = vec![Vec::new(); g.len() + u.len() - 1];
                    for (a, x) in g.iter().enumerate() {
                        for (b, y) in u.iter().enumerate() {
                            if !x.is_empty() && !y.is_empty() {
                                out[a + b] = nat_add(&out[a + b], &nat_mul(x, y));
                            }
                        }
                    }
                    g = out.into_iter().map(|c| nat_mod(&c, m)).collect();
                }
                // the coefficient bound: a true candidate (lc h / lc F)·F has
                // |coefficient j| ≤ |lc h|·B_j at its degree; the first coefficient past it drops the candidate, traced
                let dm = g.len() - 1;
                let past = (!skip_coeff_pretest()).then(|| (0..=dm).find_map(|j| {
                    let c = &g[j];
                    let mag = if nat_cmp(&nat_mul_small(c, 2), m) == std::cmp::Ordering::Greater { nat_sub(m, c) } else { c.clone() };
                    let b = coeff_bound(&hd, &norm, dm, Some(j));
                    (nat_cmp(&mag, &b) == std::cmp::Ordering::Greater).then_some((j, b))
                })).flatten();
                if let Some((j, b)) = past {
                    let gv = sym_value(cx, &g[j], m);
                    let bv = push_int(cx.a, 1, &nat_digits(&b));
                    step(cx, row, K_COEFF_BOUND, [j as u32, dm as u32, h], [gv, bv], 0)?;
                    // marked only once its evidence row is written: the step cap can fall on that row
                    cx.t.ins[row as usize][2] = 4;
                } else {
                    let mut terms = BTreeMap::new();
                    for (e, c) in g.iter().enumerate() {
                        let v = sym_value(cx, c, m);
                        terms.insert(e as u32, v);
                    }
                    let gv = make(cx, &terms);
                    let ppg = exec_nested(cx, OP_POLY_CONTENT, [gv, NA, NA], row)?.0;
                    cx.t.outs[row as usize] = [ppg, h];
                    cx.t.ins[row as usize][2] = 2;
                    if degree(cx.a, ppg) > 0 {
                        // the cofactor has degree n − deg pp(G); its coefficients obey the same bound
                        let qm = n - degree(cx.a, ppg) as usize;
                        let qb = coeff_bound(&hd, &norm, qm.max(1), None);
                        if let Some(q) = try_exquo(cx, h, ppg, row, Some((&qb, qm as u32)))? {
                            cx.t.ins[row as usize][2] = 3;
                            // The irreducible factor that the check of minimality guarantees is T's. Side T: pp(G) is it, h becomes the quotient. Side C (the complement): the
                            // quotient is T's factor, and h becomes pp(C), keeping C's modular factors. Either way T's factors leave.
                            if side == t {
                                found.push(ppg);
                                h = q;
                            } else {
                                found.push(q);
                                h = ppg;
                            }
                            rem.retain(|i| !t.contains(i));
                            accepted = true;
                            break;
                        }
                    }
                }
            }
            // the next subset of size s, lexicographic
            let k = rem.len();
            let Some(pos) = (0..s).rev().find(|&i| idx[i] < k - s + i) else { break };
            idx[pos] += 1;
            for i in pos + 1..s {
                idx[i] = idx[i - 1] + 1;
            }
        }
        if !accepted {
            s += 1;
        }
    }
    if degree(cx.a, h) > 0 {
        found.push(h);
    }
    Ok(found)
}

/// One square-free primitive part h (h(0) ≠ 0) factored: the good-prime scan over the odd primes below 100 (good:
/// p ∤ lc(h), h mod p square-free), Berlekamp's r at the first 5 good ones with the early exit at r = 1; fewer than 5 good primes, or
/// r > `max_r` at the chosen prime (fewest factors, ties to the smallest), is `TooLarge`. Otherwise the chosen prime's splitting,
/// the lift and recombination. `seen` carries the shortcut's residues and square-free results on the shortcut path.
fn factor_sqf(cx: &mut Cx, id: u32, h: u32, seen: &mut Vec<Option<(Option<Vec<u64>>, Option<bool>)>>, max_r: u64) -> R<Vec<u32>> {
    let n = degree(cx.a, h);
    if n <= 1 {
        return Ok(vec![h]);
    }
    let primes = odd_primes(FACTOR_SCAN_PRIMES);
    seen.resize(primes.len(), None);
    let mut good = 0usize;
    let mut best: Option<(u64, u32, u64, Vec<u64>)> = None; // (r, row, p, residues)
    for (i, &p) in primes.iter().enumerate() {
        let row = step(cx, id, K_FACTOR_PRIME, [p as u32, NA, n], [NA, NA], 0)?;
        let (res, sf) = match seen[i].clone() {
            Some(s) => s,
            None => (mp_reduce(cx, row, p, h)?, None),
        };
        let Some(hm) = res else { continue };
        let sf = match sf {
            Some(s) => s,
            None => mp_squarefree(cx, row, p, &hm)?,
        };
        if !sf {
            continue;
        }
        good += 1;
        let r = berlekamp_r(cx, row, p, &hm)?;
        cx.t.ins[row as usize][1] = r as u32;
        if r == 1 {
            cx.t.pos[row as usize] = 3;
            return Ok(vec![h]);
        }
        cx.t.pos[row as usize] = 1;
        if best.as_ref().map_or(true, |b| r < b.0) {
            best = Some((r, row, p, hm));
        }
        if good == FACTOR_GOOD_PRIMES {
            break;
        }
    }
    if good < FACTOR_GOOD_PRIMES {
        return Err(ToolError::TooLarge);
    }
    let (r, row, p, hm) = best.unwrap();
    cx.t.pos[row as usize] = 2;
    if r > max_r {
        return Err(ToolError::TooLarge);
    }
    // the chosen prime: monic h mod p, its basis and splitting, traced
    let sc = Mp::open(cx, row, p, MP_REDUCE, 1)?;
    let inv = sc.inv(cx, *hm.last().unwrap())?;
    let mut hmon = Vec::with_capacity(hm.len());
    for &c in &hm {
        hmon.push(sc.fma(cx, 0, c, inv)?);
    }
    let (_, basis) = berlekamp(cx, row, p, &hmon, true)?;
    let mut us = berlekamp_split(cx, row, p, &hmon, &basis, r as usize)?;
    if us.len() != r as usize {
        return Err(ToolError::BadArg); // an engine fault: the splitting must reach r factors
    }
        // The order: degree, then coefficients mod p from the leading term down
    us.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev())));
    let hd = int_dense(cx.a, h);
    let k = lift_power(&hd, p);
    let lifted = hensel_lift(cx, row, p, &hd, &us, k)?;
    let mut m = nat_u64(1);
    for _ in 0..k {
        m = nat_mul_small(&m, p as u32);
    }
    recombine(cx, row, h, lifted, &m)
}

/// A small non-negative integer value as u64.
fn small_u64(a: &Arena, v: u32) -> u64 {
    digits_of(a, v).iter().rev().fold(0u64, |acc, &d| acc * 10 + d as u64)
}

/// g's coefficients mod p, each by a traced `DIVMOD` (Euclidean remainder, 0 ≤ r < p), dense, lowest degree first; None when
/// p | lc(g) (then only the leading coefficient is reduced).
fn mp_reduce(cx: &mut Cx, parent: u32, p: u64, g: u32) -> R<Option<Vec<u64>>> {
    let m = Mp::open(cx, parent, p, MP_REDUCE, 0)?;
    let terms = view(cx.a, g);
    let pc = constant(cx, m.row, p as u32)?;
    let n = terms[0].0 as usize;
    let mut out = vec![0u64; n + 1];
    for (k, &(e, c)) in terms.iter().enumerate() {
        let r = exec(cx, OP_DIVMOD, [c, pc, NA], m.row)?.1[0];
        out[e as usize] = small_u64(cx.a, r);
        if k == 0 && out[e as usize] == 0 {
            return Ok(None);
        }
    }
    Ok(Some(out))
}

/// The canonical order of factors: degree, then coefficients from the leading term down, by traced comparisons.
fn factor_less(cx: &mut Cx, f: u32, g: u32, parent: u32) -> R<bool> {
    let (df, dg) = (degree(cx.a, f), degree(cx.a, g));
    if df != dg {
        return Ok(df < dg);
    }
    let (vf, vg): (BTreeMap<u32, u32>, BTreeMap<u32, u32>) = (view(cx.a, f).into_iter().collect(), view(cx.a, g).into_iter().collect());
    let zero = constant(cx, parent, 0)?;
    for e in (0..=df).rev() {
        let (x, y) = (vf.get(&e).copied().unwrap_or(zero), vg.get(&e).copied().unwrap_or(zero));
        let o = int_cmp(cx, x, y, parent)?;
        if o != 0 {
            return Ok(o < 0);
        }
    }
    Ok(false)
}

/// The largest coefficient part of f in digits, and whether any coefficient is rational (the tier rule, as `validate_caps`).
fn tier_of(a: &Arena, f: u32) -> (u32, bool) {
    let (mut d, mut rat) = (0u32, false);
    for &x in poly_coefs(a, f) {
        if a.kind[x as usize] == KIND_RAT {
            rat = true;
            d = d.max(a.len[a.num[x as usize] as usize]).max(a.len[a.den[x as usize] as usize]);
        } else {
            d = d.max(a.len[x as usize]);
        }
    }
    (d, rat)
}

/// `POLY_FACTOR`. c, p = `POLY_CONTENT`(f); x^k stripped (`K_ZERO_ROOT`); g = p/x^k. A linear g is its own
/// factor. Otherwise the square-free shortcut at the first 3 odd primes not dividing lc(g) (`K_FACTOR_PRIME` pos 4): square-free
/// there, g is factored by `factor_sqf`; else the Yun path: g's degree above `factor_yun_cap` is `TooLarge`, else a
/// nested `POLY_SQFREE` and each nonconstant aᵢ factored by `factor_sqf` with multiplicity i.
fn poly_factor(cx: &mut Cx, x: u32, id: u32) -> R<Out> {
    poly_factor_with(cx, x, id, None, FACTOR_MAX_R)
}

pub(crate) fn poly_factor_with(cx: &mut Cx, x: u32, id: u32, yun_cap: Option<u32>, max_r: u64) -> R<Out> {
    let (digits, rational) = tier_of(cx.a, x);
    let (pp, caux) = exec_nested(cx, OP_POLY_CONTENT, [x, NA, NA], id)?;
    let c = caux[0];
    let mut factors: Vec<(u32, u32)> = Vec::new();
    let terms = view(cx.a, pp);
    let k = terms.last().map_or(0, |t| t.0);
    let mut g = pp;
    if k > 0 && degree(cx.a, pp) > 0 {
        step(cx, id, K_ZERO_ROOT, [k, NA, NA], [NA, NA], 0)?;
        let shifted: BTreeMap<u32, u32> = terms.iter().map(|&(e, cf)| (e - k, cf)).collect();
        g = make(cx, &shifted);
        let one = constant(cx, id, 1)?;
        let mut xm = BTreeMap::new();
        xm.insert(1u32, one);
        let xp = make(cx, &xm);
        factors.push((xp, k));
    }
    let n = degree(cx.a, g);
    if n == 1 {
        factors.push((g, 1));
    } else if n >= 2 {
        let primes = odd_primes(FACTOR_SCAN_PRIMES);
        let mut seen: Vec<Option<(Option<Vec<u64>>, Option<bool>)>> = vec![None; primes.len()];
        let mut tested = 0usize;
        let mut shortcut = false;
        for (i, &p) in primes.iter().enumerate() {
            if tested == FACTOR_SHORTCUT_PRIMES {
                break;
            }
            let row = step(cx, id, K_FACTOR_PRIME, [p as u32, NA, n], [NA, NA], 4)?;
            let res = mp_reduce(cx, row, p, g)?;
            let Some(h) = res.clone() else {
                cx.t.pos[row as usize] = 0;
                seen[i] = Some((None, None));
                continue;
            };
            tested += 1;
            let sf = mp_squarefree(cx, row, p, &h)?;
            cx.t.ins[row as usize][1] = sf as u32;
            seen[i] = Some((res, Some(sf)));
            if sf {
                shortcut = true;
                break;
            }
        }
        if shortcut {
            for f in factor_sqf(cx, id, g, &mut seen, max_r)? {
                factors.push((f, 1));
            }
        } else {
            if n > yun_cap.unwrap_or_else(|| factor_yun_cap(digits, rational)) {
                return Err(ToolError::TooLarge);
            }
            let parts = exec_nested(cx, OP_POLY_SQFREE, [g, NA, NA], id)?.0;
            let items: Vec<u32> = list_items(cx.a, parts).to_vec();
            for (i, &a_i) in items.iter().enumerate() {
                if degree(cx.a, a_i) == 0 {
                    continue;
                }
                let mut fresh = Vec::new();
                for f in factor_sqf(cx, id, a_i, &mut fresh, max_r)? {
                    factors.push((f, i as u32 + 1));
                }
            }
        }
    }
    // the canonical order, by insertion with traced comparisons
    let mut sorted: Vec<(u32, u32)> = Vec::with_capacity(factors.len());
    for fct in factors {
        let mut at = sorted.len();
        while at > 0 && factor_less(cx, fct.0, sorted[at - 1].0, id)? {
            at -= 1;
        }
        sorted.insert(at, fct);
    }
    let fl: Vec<u32> = sorted.iter().map(|f| f.0).collect();
    let mut ml = Vec::with_capacity(sorted.len());
    for f in &sorted {
        ml.push(constant(cx, id, f.1)?);
    }
    let factors_list = push_list(cx.a, &fl);
    let mults_list = push_list(cx.a, &ml);
    Ok((factors_list, [mults_list, c, NA, NA]))
}

/// The polynomial operations of the tool table (the arguments are already validated).
pub(crate) fn run(cx: &mut Cx, op: u16, args: [u32; 3], id: u32) -> R<Out> {
    let (x, y) = (args[0], args[1]);
    match op {
        OP_POLY_ADD => poly_addsub(cx, x, y, false, id),
        OP_POLY_SUB => poly_addsub(cx, x, y, true, id),
        OP_POLY_MUL => poly_mul(cx, x, y, id),
        OP_POLY_DIVMOD => poly_divmod(cx, x, y, id),
        OP_POLY_PREM => poly_prem(cx, x, y, id),
        OP_POLY_CONTENT => poly_content(cx, x, id),
        OP_POLY_EXQUO => poly_exquo(cx, x, y, id),
        OP_POLY_DERIV => poly_deriv(cx, x, id),
        OP_POLY_GCD => poly_gcd(cx, x, y, id),
        OP_POLY_SQFREE => poly_sqfree(cx, x, id),
        OP_POLY_RATROOTS => poly_ratroots(cx, x, id, RATROOTS_PRETEST),
        OP_POLY_FACTOR => poly_factor(cx, x, id),
        OP_POLY_REALROOTS => realroots::poly_realroots(cx, x, id),
        _ => Err(ToolError::BadArg),
    }
}

// ------------------------------------------------------------------ the parser

fn gcd_u128(mut x: u128, mut y: u128) -> u128 {
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x
}

fn digits_at(cs: &[char], mut i: usize) -> (String, usize) {
    let st = i;
    while i < cs.len() && cs[i].is_ascii_digit() {
        i += 1;
    }
    (cs[st..i].iter().collect(), i)
}

fn skip_ws(cs: &[char], mut i: usize) -> usize {
    while i < cs.len() && cs[i] == ' ' {
        i += 1;
    }
    i
}

/// A fraction a/b that is reduced and not an integer (b > 1, a ≠ 0), with both parts at most 38 digits.
fn fraction_ok(n: &str, d: &str) -> Result<(), String> {
    if n.len() > 38 || d.len() > 38 {
        return Err(format!("fraction {n}/{d} is too long to check"));
    }
    let (nu, de): (u128, u128) = (n.parse().map_err(|_| "bad numerator")?, d.parse().map_err(|_| "bad denominator")?);
    if nu == 0 || de <= 1 {
        return Err(format!("fraction {n}/{d} must have a non-zero numerator and a denominator above 1"));
    }
    if gcd_u128(nu, de) != 1 {
        return Err(format!("fraction {n}/{d} is not reduced"));
    }
    Ok(())
}

/// Parses an expanded univariate polynomial into the arena (see the module doc). "0" is the zero polynomial.
pub fn parse_poly(a: &mut Arena, text: &str) -> Result<u32, String> {
    let cs: Vec<char> = text.chars().collect();
    let mut terms: BTreeMap<u32, String> = BTreeMap::new();
    let mut i = skip_ws(&cs, 0);
    if cs[i..].iter().collect::<String>().trim() == "0" {
        return Ok(push_poly(a, 1, &[], &[]));
    }
    let mut first = true;
    while i < cs.len() {
        // sign
        let mut neg = false;
        if i < cs.len() && (cs[i] == '+' || cs[i] == '-') {
            neg = cs[i] == '-';
            i = skip_ws(&cs, i + 1);
        } else if !first {
            return Err(format!("expected + or - at {i}"));
        }
        first = false;
        // coefficient
        let mut coef: Option<String> = None;
        let mut bare_fraction = false;
        if i < cs.len() && cs[i] == '(' {
            let (n, j) = digits_at(&cs, i + 1);
            if n.is_empty() || j >= cs.len() || cs[j] != '/' {
                return Err(format!("expected (a/b) at {i}"));
            }
            let (d, k) = digits_at(&cs, j + 1);
            if d.is_empty() || k >= cs.len() || cs[k] != ')' {
                return Err(format!("expected (a/b) at {i}"));
            }
            if n.starts_with('0') || d.starts_with('0') {
                return Err(String::from("a leading zero is not written"));
            }
            fraction_ok(&n, &d)?;
            coef = Some(format!("{n}/{d}"));
            i = skip_ws(&cs, k + 1);
        } else if i < cs.len() && cs[i].is_ascii_digit() {
            let (n, j) = digits_at(&cs, i);
            if n.starts_with('0') {
                return Err(String::from("a zero coefficient or a leading zero is not written"));
            }
            if j < cs.len() && cs[j] == '/' {
                let (d, k) = digits_at(&cs, j + 1);
                if d.is_empty() || d.starts_with('0') {
                    return Err(format!("expected a denominator without a leading zero at {}", j + 1));
                }
                fraction_ok(&n, &d)?;
                coef = Some(format!("{n}/{d}"));
                bare_fraction = true;
                i = skip_ws(&cs, k);
            } else {
                coef = Some(n);
                i = skip_ws(&cs, j);
            }
        }
        // optional '*', then x and an exponent
        let mut exp = 0u32;
        let mut star = false;
        if coef.is_some() && i < cs.len() && cs[i] == '*' {
            star = true;
            i = skip_ws(&cs, i + 1);
        }
        if i < cs.len() && cs[i] == 'x' {
            if bare_fraction {
                return Err(String::from("a bare a/bx is ambiguous: write (a/b)x"));
            }
            exp = 1;
            i = skip_ws(&cs, i + 1);
            if i < cs.len() && cs[i] == '^' {
                let (e, j) = digits_at(&cs, skip_ws(&cs, i + 1));
                if e.starts_with('0') {
                    return Err(String::from("an exponent with a leading zero is not written"));
                }
                let e: u32 = e.parse().map_err(|_| format!("expected an exponent at {i}"))?;
                if e < 2 {
                    return Err(String::from("x^0 and x^1 are written as the constant and as x"));
                }
                exp = e;
                i = skip_ws(&cs, j);
            }
        } else if star || coef.is_none() {
            return Err(format!("expected x at {i}"));
        }
        let mag = coef.unwrap_or_else(|| String::from("1"));
        let text = if neg { format!("-{mag}") } else { mag };
        if terms.insert(exp, text).is_some() {
            return Err(format!("two terms of degree {exp}: combining them is arithmetic"));
        }
    }
    if terms.is_empty() {
        return Err(String::from("empty polynomial"));
    }
    let mut es = Vec::new();
    let mut ids = Vec::new();
    for (e, t) in terms.iter().rev() {
        es.push(*e);
        ids.push(push_text(a, t).ok_or_else(|| format!("bad coefficient {t}"))?);
    }
    Ok(push_poly(a, 1, &ids, &es))
}

// ------------------------------------------------------------------ the cap measurement

#[cfg(test)]
mod gcd_tests {
    //! `POLY_GCD` on Knuth's non-normal pair (TAOCP 4.6.1), past `validate`: degree 8 is over the 5-digit tier's measured
    //! cap (7), so the call runs as `measure` runs it, and the checker judges the result.
    use super::*;
    use crate::trace::trace_new;

    #[test]
    fn knuths_non_normal_pair() {
        let mut a = arena_new();
        let f = parse_poly(&mut a, "x^8 + x^6 - 3x^4 - 3x^3 + 8x^2 + 2x - 5").unwrap();
        let g = parse_poly(&mut a, "3x^6 + 5x^4 - 4x^2 - 9x + 21").unwrap();
        let mut t = trace_new();
        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: 4_000_000 } };
        let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_GCD as u32, f, g], [NA, NA], 0).unwrap();
        let (h, aux) = super::run(&mut cx, OP_POLY_GCD, [f, g, NA], id).unwrap();
        // coprime: h = 1, u = f, v = g
        assert_eq!(value_text(&a, h), "1");
        assert_eq!((aux[0], aux[1]), (f, g));
        assert_eq!(crate::check::check_call(OP_POLY_GCD, [f, g, NA], h, aux, ERR_NONE, &a), crate::check::V_PASS);
        // the PRS by degrees and δ, derived from the pinned recurrence, never by printed signs
        let rows: Vec<usize> = (0..t.kind.len()).filter(|&i| t.kind[i] == K_SUBRES_STEP).collect();
        let degs: Vec<(u32, u32)> = rows.iter().map(|&i| (t.ins[i][0], t.ins[i][1])).collect();
        assert_eq!(degs, vec![(8, 6), (6, 4), (4, 2), (2, 1)], "deg A, deg B per step");
        assert!(rows.iter().skip(1).any(|&i| t.ins[i][2] > 1), "a later step with δ > 1 (non-normal)");
        // each step carries its index
        assert_eq!(rows.iter().map(|&i| t.pos[i]).collect::<Vec<_>>(), vec![1, 2, 3, 4]);
    }
}

#[cfg(test)]
mod measure {
    //! Worst-case trace rows per call (the cap rule; re-measured after the checks):
    //! - `POLY_MUL`: integer or rational coefficients, by digits and result degree;
    //! - `POLY_DIVMOD`: integer or rational coefficients, monic (leading ±1) or not, by digits, dividend degree and
    //! every divisor degree of a grid. The cost does not follow the work (df − dg + 1)(dg + 1), so the
    //! cap is on the dividend degree, the worst over the divisor degrees. The
    //! table's `work` column is kept for reference.
    //! Dense polynomials, every coefficient at the full digit count (a rational has both parts at it), mixed signs. Each
    //! draw stops at 1,000,001 rows, so an over-cap cell is cheap. It calls the operations directly, past `validate`.
    //! Table: `cargo test -p riftmaths --release --lib poly::measure::table -- --ignored --nocapture`.
    use super::*;
    use crate::gen::splitmix64;
    use crate::trace::trace_new;

    const LIMIT: u32 = 1_000_001;

    fn digits_text(s: &mut u64, digits: u32) -> String {
        let mut t = String::new();
        t.push((b'1' + (splitmix64(s) % 9) as u8) as char);
        for _ in 1..digits {
            t.push((b'0' + (splitmix64(s) % 10) as u8) as char);
        }
        t
    }

    fn coef(a: &mut Arena, s: &mut u64, digits: u32, rat: bool, unit: bool) -> u32 {
        let neg = splitmix64(s) % 2 == 0;
        let sg = if neg { "-" } else { "" };
        if unit {
            return push_text(a, &format!("{sg}1")).unwrap();
        }
        if !rat {
            let t = digits_text(s, digits);
            return push_text(a, &format!("{sg}{t}")).unwrap();
        }
        loop {
            let (n, d): (u128, u128) = (digits_text(s, digits).parse().unwrap(), digits_text(s, digits).parse().unwrap());
            let g = gcd_u128(n, d);
            let (n, d) = (n / g, d / g);
            if d > 1 {
                return push_text(a, &format!("{sg}{n}/{d}")).unwrap();
            }
        }
    }

    fn draw(a: &mut Arena, s: &mut u64, degree: u32, digits: u32, rat: bool, monic: bool) -> u32 {
        let mut cs = Vec::new();
        let mut es = Vec::new();
        for e in (0..=degree).rev() {
            cs.push(coef(a, s, digits, rat, monic && e == degree));
            es.push(e);
        }
        push_poly(a, 1, &cs, &es)
    }

    /// Rows of one call, or None past the limit.
    fn rows(op: u16, df: u32, dg: u32, digits: u32, rat: bool, monic: bool, seed: u64) -> Option<usize> {
        let mut s = seed;
        let mut a = arena_new();
        let f = draw(&mut a, &mut s, df, digits, rat, false);
        let g = draw(&mut a, &mut s, dg, digits, rat, monic && op == OP_POLY_DIVMOD);
        let mut t = trace_new();
        let lim = Limits { max_digits: 100_000, max_steps: LIMIT };
        let mut cx = Cx { a: &mut a, t: &mut t, lim };
        // past `validate` on purpose: a call row, then the operation itself
        let id = step(&mut cx, NA, crate::trace::K_CALL, [op as u32, f, g], [NA, NA], 0).ok()?;
        super::run(&mut cx, op, [f, g, NA], id).ok()?;
        Some(cx.t.kind.len())
    }

    /// Rows of one `POLY_EXQUO` on a constructed divisible pair: g of degree dg and q of degree df − dg, both at
    /// `digits` digits, f = q·g computed outside the measured trace.
    fn rows_exquo(df: u32, dg: u32, digits: u32, seed: u64) -> Option<usize> {
        let mut s = seed;
        let mut a = arena_new();
        let g = draw(&mut a, &mut s, dg, digits, false, false);
        let q = draw(&mut a, &mut s, df - dg, digits, false, false);
        let f = {
            let mut t0 = trace_new();
            let mut cx = Cx { a: &mut a, t: &mut t0, lim: Limits { max_digits: 100_000, max_steps: u32::MAX } };
            super::poly_mul(&mut cx, q, g, NA).ok()?.0
        };
        let mut t = trace_new();
        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
        let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_EXQUO as u32, f, g], [NA, NA], 0).ok()?;
        super::run(&mut cx, OP_POLY_EXQUO, [f, g, NA], id).ok()?;
        Some(cx.t.kind.len())
    }

    fn worst_exquo(df: u32, dg: u32, digits: u32, draws: u64) -> Option<usize> {
        let mut w = 0usize;
        for k in 0..draws {
            w = w.max(rows_exquo(df, dg, digits, 20261126 + k)?);
        }
        Some(w)
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_exquo -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn table_exquo() {
        for digits in [5u32, 10, 20] {
            for df in [4u32, 8, 12, 16, 24, 32, 48, 64] {
                for dg in divisor_degrees(df) {
                    let w = worst_exquo(df, dg, digits, 5);
                    println!("EXQUO\tint\t{digits}\t{df}\t{dg}\t{}", w.map_or("-".into(), |x| x.to_string()));
                }
            }
        }
    }

    // ---------------------------------------------------------------- POLY_GCD

    /// The draw families for the gcd tables.
    pub(super) const GCD_FAMILIES: [&str; 9] =
        ["a_coprime", "b_common1", "c_commonhalf", "d_sparse", "e_equal", "f_rational", "g_unbal1", "g_unbal2", "h_content"];

    /// A dense or sparse draw: every degree, or the leading term and every other degree below it.
    fn draw_sparse(a: &mut Arena, s: &mut u64, degree: u32, digits: u32) -> u32 {
        let mut cs = Vec::new();
        let mut es = Vec::new();
        for e in (0..=degree).rev() {
            if e == degree || e % 2 == 0 {
                cs.push(coef(a, s, digits, false, false));
                es.push(e);
            }
        }
        push_poly(a, 1, &cs, &es)
    }

    fn mul_outside(a: &mut Arena, x: u32, y: u32) -> Option<u32> {
        let mut t0 = trace_new();
        let mut cx = Cx { a, t: &mut t0, lim: Limits { max_digits: 100_000, max_steps: u32::MAX } };
        Some(super::poly_mul(&mut cx, x, y, NA).ok()?.0)
    }

    fn scale_outside(a: &mut Arena, s: &mut u64, p: u32, digits: u32) -> Option<u32> {
        let c = coef(a, s, digits, false, false);
        let k = push_poly(a, 1, &[c], &[0]);
        mul_outside(a, p, k)
    }

    /// The arguments of one draw of a family at max degree d.
    fn gcd_args(a: &mut Arena, s: &mut u64, fam: &str, d: u32, digits: u32) -> Option<(u32, u32)> {
        Some(match fam {
            "a_coprime" => (draw(a, s, d, digits, false, false), draw(a, s, d - 1, digits, false, false)),
            "f_rational" => (draw(a, s, d, digits, true, false), draw(a, s, d - 1, digits, true, false)),
            "e_equal" => (draw(a, s, d, digits, false, false), draw(a, s, d, digits, false, false)),
            "d_sparse" => (draw_sparse(a, s, d, digits), draw_sparse(a, s, d - 1, digits)),
            "g_unbal1" => (draw(a, s, d, digits, false, false), draw(a, s, 1, digits, false, false)),
            "g_unbal2" => (draw(a, s, d, digits, false, false), draw(a, s, 2.min(d), digits, false, false)),
            "h_content" => {
                let (p1, p2) = (draw(a, s, d, digits, false, false), draw(a, s, d - 1, digits, false, false));
                (scale_outside(a, s, p1, digits)?, scale_outside(a, s, p2, digits)?)
            }
            _ => {
                // b and c: a common factor c of degree 1 or ⌊d/2⌋, f = c·p1, g = c·p2
                let k = if fam == "b_common1" { 1 } else { (d / 2).max(1) };
                if k >= d {
                    return None;
                }
                let c = draw(a, s, k, digits, false, false);
                let p1 = draw(a, s, d - k, digits, false, false);
                let p2 = draw(a, s, (d - k).saturating_sub(1), digits, false, false);
                (mul_outside(a, c, p1)?, mul_outside(a, c, p2)?)
            }
        })
    }

    /// (rows of one `POLY_GCD`, or None past the limit; for families with a common factor, the checker's verdict on the
    /// constructed "missing factor" answer h = 1, u = f, v = g: `V_WRONG` within the prime budget, else unchecked).
    fn rows_gcd(fam: &str, d: u32, digits: u32, seed: u64) -> (Option<usize>, Option<u8>) {
        let mut s = seed;
        let mut a = arena_new();
        let Some((f, g)) = gcd_args(&mut a, &mut s, fam, d, digits) else { return (None, None) };
        let reach = if fam == "b_common1" || fam == "c_commonhalf" {
            let one = push_text(&mut a, "1").unwrap();
            let h = push_poly(&mut a, 1, &[one], &[0]);
            Some(crate::check::check_call(OP_POLY_GCD, [f, g, NA], h, [f, g, NA, NA], ERR_NONE, &a))
        } else {
            None
        };
        let mut t = trace_new();
        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
        let Ok(id) = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_GCD as u32, f, g], [NA, NA], 0) else { return (None, reach) };
        let r = super::run(&mut cx, OP_POLY_GCD, [f, g, NA], id).ok().map(|_| cx.t.kind.len());
        (r, reach)
    }

    /// The worst of `draws` draws (None if any passes the limit), and how many "missing factor" answers were wrong
    /// (in budget) and unchecked (out of budget).
    pub(super) fn worst_gcd(fam: &str, d: u32, digits: u32, draws: u64) -> (Option<usize>, usize, usize) {
        let (mut w, mut wrong, mut unchecked) = (Some(0usize), 0usize, 0usize);
        for k in 0..draws {
            let (r, reach) = rows_gcd(fam, d, digits, 20261202 + k);
            w = match (w, r) {
                (Some(x), Some(y)) => Some(x.max(y)),
                _ => None,
            };
            match reach {
                Some(crate::check::V_WRONG) => wrong += 1,
                Some(_) => unchecked += 1,
                None => {}
            }
            if w.is_none() {
                break;
            }
        }
        (w, wrong, unchecked)
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_gcd -- --ignored --nocapture`: worst rows over 5
    /// draws per family, tier and max degree (a family stops at its first degree past 1M), and the reach of `V_WRONG`
    /// for a "missing factor" answer.
    #[test]
    #[ignore]
    fn table_gcd() {
        println!("family\tdigits\tdegree\tworst_rows (5 draws; '-' past 1M)\tmissing_factor_wrong\tmissing_factor_unchecked");
        for digits in [5u32, 10, 20] {
            for fam in GCD_FAMILIES {
                for d in [2u32, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 48, 64] {
                    let (w, wrong, unch) = worst_gcd(fam, d, digits, 5);
                    println!("{fam}\t{digits}\t{d}\t{}\t{wrong}\t{unch}", w.map_or("-".into(), |x| x.to_string()));
                    if w.is_none() {
                        break;
                    }
                }
            }
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_gcd_edges -- --ignored --nocapture`: the worst of
    /// 20 draws per family at each tier's cap and one degree over it, so the pinned
    /// figure is printed as well as asserted in `each_cap_worst_case_is_under_a_million_rows`.
    #[test]
    #[ignore]
    fn table_gcd_edges() {
        println!(
            "family\tdigits\tdegree\tat\tworst_rows (20 draws; '-' past 1M)\tmissing_factor_wrong\tmissing_factor_unchecked\tmax_intermediate_digits"
        );
        for digits in [5u32, 10, 20] {
            for fam in GCD_FAMILIES {
                let c = gcd_cap(digits, fam == "f_rational");
                for (d, at) in [(c, "cap"), (c + 1, "cap+1")] {
                    let (w, wrong, unch) = worst_gcd(fam, d, digits, 20);
                    let md = if w.is_some() { gcd_max_digits(fam, d, digits, 20).to_string() } else { "-".into() };
                    println!("{fam}\t{digits}\t{d}\t{at}\t{}\t{wrong}\t{unch}\t{md}", w.map_or("-".into(), |x| x.to_string()));
                }
            }
        }
    }

    /// The largest integer part (in digits) anywhere in an arena: arguments, intermediates and results.
    fn arena_max_digits(a: &Arena) -> usize {
        (0..a.kind.len()).filter(|&i| a.kind[i] == KIND_INT).map(|i| a.len[i] as usize).max().unwrap_or(0)
    }

    /// The largest intermediate over `draws` `POLY_GCD` draws (the cell is within the limit).
    fn gcd_max_digits(fam: &str, d: u32, digits: u32, draws: u64) -> usize {
        let mut m = 0;
        for k in 0..draws {
            let mut s = 20261202 + k;
            let mut a = arena_new();
            let Some((f, g)) = gcd_args(&mut a, &mut s, fam, d, digits) else { continue };
            let mut t = trace_new();
            let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
            let Ok(id) = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_GCD as u32, f, g], [NA, NA], 0) else { continue };
            let _ = super::run(&mut cx, OP_POLY_GCD, [f, g, NA], id);
            m = m.max(arena_max_digits(&a));
        }
        m
    }

    // ---------------------------------------------------------------- POLY_SQFREE

    /// The draw families for the square-free tables.
    pub(super) const SQFREE_FAMILIES: [&str; 7] =
        ["a_random", "b_ab2", "c_powprod", "d_square", "d_cube", "e_sparse", "f_rational"];

    /// The largest coefficient part of a polynomial, in digits.
    fn poly_digits(a: &Arena, p: u32) -> u32 {
        let mut m = 0;
        for &c in poly_coefs(a, p) {
            if a.kind[c as usize] == KIND_RAT {
                m = m.max(a.len[a.num[c as usize] as usize]).max(a.len[a.den[c as usize] as usize]);
            } else {
                m = m.max(a.len[c as usize]);
            }
        }
        m
    }

    /// Whether a digit count lands in a tier: 5 is 1-5, 10 is 6-10, 20 is 11-20.
    fn in_tier(md: u32, digits: u32) -> bool {
        let lo = match digits {
            5 => 1,
            10 => 6,
            _ => 11,
        };
        (lo..=digits).contains(&md)
    }

    fn pow_outside(a: &mut Arena, p: u32, k: u32) -> Option<u32> {
        let mut r = p;
        for _ in 1..k {
            r = mul_outside(a, r, p)?;
        }
        Some(r)
    }

    /// One candidate of a product family, its factors drawn at `fd` digits.
    fn sqfree_candidate(a: &mut Arena, s: &mut u64, fam: &str, d: u32, fd: u32) -> Option<u32> {
        match fam {
            "b_ab2" => {
                // a·b², deg b = max(1, d/3), deg a = d − 2·deg b
                let kb = (d / 3).max(1);
                let b = draw(a, s, kb, fd, false, false);
                let b2 = pow_outside(a, b, 2)?;
                if d == 2 * kb {
                    return Some(b2);
                }
                let x = draw(a, s, d - 2 * kb, fd, false, false);
                mul_outside(a, x, b2)
            }
            "c_powprod" => {
                // ∏ b_iⁱ with random linear b_i, multiplicities 1, 2, 3, … until the degree is reached
                let mut f: Option<u32> = None;
                let (mut left, mut i) = (d, 1u32);
                while left > 0 {
                    let m = i.min(left);
                    let b = draw(a, s, 1, fd, false, false);
                    let bm = pow_outside(a, b, m)?;
                    f = Some(match f {
                        None => bm,
                        Some(p) => mul_outside(a, p, bm)?,
                    });
                    left -= m;
                    i += 1;
                }
                f
            }
            "d_square" | "d_cube" => {
                // b^k times a linear factor when k ∤ d
                let k = if fam == "d_square" { 2 } else { 3 };
                if d < k {
                    return None;
                }
                let b = draw(a, s, d / k, fd, false, false);
                let bk = pow_outside(a, b, k)?;
                if d % k == 0 {
                    Some(bk)
                } else {
                    let x = draw(a, s, d % k, fd, false, false);
                    mul_outside(a, x, bk)
                }
            }
            _ => None,
        }
    }

    /// The argument of one draw of a family at degree d, in its tier (the family rule: product families draw
    /// their factors with fewer digits, adjusted until the product's largest part lands in the tier; out-of-tier draws
    /// are redrawn). Returns (f, its actual largest part in digits).
    fn sqfree_arg(a: &mut Arena, s: &mut u64, fam: &str, d: u32, digits: u32) -> Option<(u32, u32)> {
        let f = match fam {
            "a_random" => draw(a, s, d, digits, false, false),
            "e_sparse" => draw_sparse(a, s, d, digits),
            "f_rational" => draw(a, s, d, digits, true, false),
            _ => {
                let mut fd = (digits / 2).max(1);
                for _ in 0..400 {
                    let f = sqfree_candidate(a, s, fam, d, fd)?;
                    let md = poly_digits(a, f);
                    if in_tier(md, digits) {
                        return Some((f, md));
                    }
                    if md > digits && fd > 1 {
                        fd -= 1;
                    } else if md < digits && !in_tier(md, digits) {
                        fd += 1;
                    }
                }
                return None;
            }
        };
        Some((f, poly_digits(a, f)))
    }

    /// (rows of one `POLY_SQFREE` or None past the limit, the argument's digits, the largest intermediate's digits).
    fn rows_sqfree(fam: &str, d: u32, digits: u32, seed: u64) -> Option<(Option<usize>, u32, usize)> {
        let mut s = seed;
        let mut a = arena_new();
        let (f, md) = sqfree_arg(&mut a, &mut s, fam, d, digits)?;
        let mut t = trace_new();
        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
        let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_SQFREE as u32, f, NA], [NA, NA], 0).ok()?;
        let r = super::run(&mut cx, OP_POLY_SQFREE, [f, NA, NA], id).ok().map(|_| cx.t.kind.len());
        Some((r, md, arena_max_digits(&a)))
    }

    /// The worst of `draws` draws (None if any passes the limit or a family cannot be drawn), the argument digits seen
    /// (min, max) and the largest intermediate.
    pub(super) fn worst_sqfree(fam: &str, d: u32, digits: u32, draws: u64) -> (Option<usize>, (u32, u32), usize) {
        let (mut w, mut lo, mut hi, mut mi) = (Some(0usize), u32::MAX, 0u32, 0usize);
        for k in 0..draws {
            let Some((r, md, m)) = rows_sqfree(fam, d, digits, 20261202 + k) else { return (None, (lo, hi), mi) };
            lo = lo.min(md);
            hi = hi.max(md);
            mi = mi.max(m);
            w = match (w, r) {
                (Some(x), Some(y)) => Some(x.max(y)),
                _ => None,
            };
            if w.is_none() {
                break;
            }
        }
        (w, (lo, hi), mi)
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_sqfree -- --ignored --nocapture --exact`: worst rows
    /// over 5 draws per family, tier and degree (a family stops at its first degree past 1M), the arguments' actual digits
    /// and the largest intermediate.
    #[test]
    #[ignore]
    fn table_sqfree() {
        println!("family\tdigits\tdegree\tworst_rows (5 draws; '-' past 1M)\targ_digits_min\targ_digits_max\tmax_intermediate_digits");
        for digits in [5u32, 10, 20] {
            for fam in SQFREE_FAMILIES {
                for d in [2u32, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 20, 24, 32] {
                    if fam == "d_cube" && d < 3 {
                        continue;
                    }
                    let (w, (lo, hi), mi) = worst_sqfree(fam, d, digits, 5);
                    println!("{fam}\t{digits}\t{d}\t{}\t{lo}\t{hi}\t{mi}", w.map_or("-".into(), |x| x.to_string()));
                    if w.is_none() {
                        break;
                    }
                }
            }
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_sqfree_edges -- --ignored --nocapture --exact`:
    /// the worst of 20 draws per family at each tier's cap and one degree over it.
    #[test]
    #[ignore]
    fn table_sqfree_edges() {
        println!("family\tdigits\tdegree\tat\tworst_rows (20 draws; '-' past 1M)\targ_digits_min\targ_digits_max\tmax_intermediate_digits");
        for digits in [5u32, 10, 20] {
            for fam in SQFREE_FAMILIES {
                let c = sqfree_cap(digits, fam == "f_rational");
                for (d, at) in [(c, "cap"), (c + 1, "cap+1")] {
                    let (w, (lo, hi), mi) = worst_sqfree(fam, d, digits, 20);
                    println!("{fam}\t{digits}\t{d}\t{at}\t{}\t{lo}\t{hi}\t{mi}", w.map_or("-".into(), |x| x.to_string()));
                }
            }
        }
    }

// ---------------------------------------------------------------- POLY_RATROOTS

    /// The draw families: (a) ends at a set candidate count N with random middle
    /// coefficients, (a′) monic with a highly composite constant term (the pre-test's case), (b) products of small integer
    /// roots, (c) the same plus 1 (near-roots), (d) products of q x − p with q > 1, (e) (2x − 3)^d, (f) x^⌊d/2⌋ times a
    /// random factor, (g) the tier's integer worst draw times 1/k, (h) prime and semiprime ends.
    pub(super) const RATROOTS_FAMILIES: [&str; 9] =
        ["a_ends_N", "a1_monic_composite", "b_small_roots", "c_near_roots", "d_q_over_1", "e_power", "f_root_zero", "g_rational", "h_prime_ends"];

    /// End pairs (|a₀|, a_n) with N = 2·d(|a₀|)·d(a_n) at or near the count cap, by tier so that the ends never lift f out of
    /// its tier: at 5 digits, ends of at most 5 digits; above it, at most 6. The monic a₀ with 128 divisors
    /// (N = 256) and the costliest of the sweep are included; (5040, a prime) puts
    /// the trial division's worst on a_n.
    const END_PAIRS_5: [(u64, u64); 6] = [(55440, 1), (83160, 1), (98280, 1), (5040, 99991), (720, 6), (1680, 4)];
    const END_PAIRS_6: [(u64, u64); 8] =
        [(55440, 1), (5040, 999983), (720, 6), (1680, 4), (999000, 1), (973896, 1), (991872, 1), (999936, 1)];
    /// The costliest monic a₀ by tier (family a′): N = 256 at 5 digits; the sweep's top three and 999936 at 6.
    const MONIC_WORST_5: [u64; 2] = [83160, 98280];
    const MONIC_WORST_6: [u64; 4] = [973896, 991872, 981288, 999936];
    /// Prime and semiprime ends (family h): the trial division runs to √n. Five digits for the 5-digit tier, six above it.
    const PRIME_ENDS_5: [u64; 4] = [99991, 99989, 99971, 99961];
    const PRIME_ENDS_6: [u64; 4] = [999983, 999979, 994009, 998001];

    fn end_pair(s: &mut u64, digits: u32) -> (u64, u64) {
        if digits <= 5 {
            END_PAIRS_5[(splitmix64(s) % END_PAIRS_5.len() as u64) as usize]
        } else {
            END_PAIRS_6[(splitmix64(s) % END_PAIRS_6.len() as u64) as usize]
        }
    }

    fn monic_worst(s: &mut u64, digits: u32) -> u64 {
        if digits <= 5 {
            MONIC_WORST_5[(splitmix64(s) % 2) as usize]
        } else {
            MONIC_WORST_6[(splitmix64(s) % 4) as usize]
        }
    }

    /// A polynomial from (exponent, coefficient text) terms, highest first.
    fn poly_of(a: &mut Arena, terms: &[(u32, String)]) -> u32 {
        let cs: Vec<u32> = terms.iter().map(|(_, t)| push_text(a, t).unwrap()).collect();
        let es: Vec<u32> = terms.iter().map(|(e, _)| *e).collect();
        push_poly(a, 1, &cs, &es)
    }

    /// a_n x^d + (random middle coefficients at `digits` digits) + a₀.
    fn ends_with_middle(a: &mut Arena, s: &mut u64, d: u32, digits: u32, an: u64, a0: u64) -> u32 {
        let mut terms = vec![(d, an.to_string())];
        for e in (1..d).rev() {
            let sg = if splitmix64(s) % 2 == 0 { "-" } else { "" };
            terms.push((e, format!("{sg}{}", digits_text(s, digits))));
        }
        let sg = if splitmix64(s) % 2 == 0 { "-" } else { "" };
        terms.push((0, format!("{sg}{a0}")));
        poly_of(a, &terms)
    }

    /// The product of the linear factors q_i x − p_i.
    fn lin_product(a: &mut Arena, lins: &[(i64, i64)]) -> Option<u32> {
        let mut f: Option<u32> = None;
        for &(q, p) in lins {
            let l = if p == 0 { poly_of(a, &[(1, q.to_string())]) } else { poly_of(a, &[(1, q.to_string()), (0, (-p).to_string())]) };
            f = Some(match f {
                None => l,
                Some(x) => mul_outside(a, x, l)?,
            });
        }
        f
    }

    /// The digit lengths of g's two ends (g = f/x^k; f's coefficients integers).
    fn end_digits(a: &Arena, f: u32) -> u32 {
        let cs = poly_coefs(a, f);
        a.len[cs[0] as usize].max(a.len[*cs.last().unwrap() as usize])
    }

    /// One argument of a family at degree d. Product families are redrawn until g's ends are within the size cap (6
    /// digits); None when the family cannot reach degree d within it.
    fn ratroots_arg(a: &mut Arena, s: &mut u64, fam: &str, d: u32, digits: u32) -> Option<u32> {
        let pick = |s: &mut u64, v: &[i64]| v[(splitmix64(s) % v.len() as u64) as usize];
        let within = |a: &Arena, f: u32| end_digits(a, f) <= RATROOTS_END_DIGITS;
        match fam {
            "a_ends_N" => {
                let (a0, an) = end_pair(s, digits);
                Some(ends_with_middle(a, s, d, digits, an, a0))
            }
            "a1_monic_composite" => {
                let a0 = monic_worst(s, digits);
                Some(ends_with_middle(a, s, d, digits, 1, a0))
            }
            "h_prime_ends" => {
                let pe = if digits <= 5 { PRIME_ENDS_5 } else { PRIME_ENDS_6 };
                let a0 = pe[(splitmix64(s) % 4) as usize];
                let an = pe[(splitmix64(s) % 4) as usize];
                Some(ends_with_middle(a, s, d, digits, an, a0))
            }
            "b_small_roots" | "c_near_roots" => {
                for _ in 0..400 {
                    let lins: Vec<(i64, i64)> = (0..d).map(|_| (1, pick(s, &[-3, -2, -1, 1, 2, 3]))).collect();
                    let f = lin_product(a, &lins)?;
                    if within(a, f) {
                        if fam == "b_small_roots" {
                            return Some(f);
                        }
                        let one = poly_of(a, &[(0, "1".into())]);
                        let mut t0 = trace_new();
                        let mut cx = Cx { a: &mut *a, t: &mut t0, lim: Limits { max_digits: 100_000, max_steps: u32::MAX } };
                        let g = poly_addsub(&mut cx, f, one, false, NA).ok()?.0;
                        if within(a, g) {
                            return Some(g);
                        }
                    }
                }
                None
            }
            "d_q_over_1" => {
                for _ in 0..400 {
                    let lins: Vec<(i64, i64)> = (0..d)
                        .map(|_| {
                            let q = if splitmix64(s) % 4 == 0 { pick(s, &[2, 3]) } else { 1 };
                            (q, pick(s, &[-3, -2, -1, 1, 2, 3]))
                        })
                        .collect();
                    if lins.iter().all(|l| l.0 == 1) {
                        continue;
                    }
                    let f = lin_product(a, &lins)?;
                    if within(a, f) {
                        return Some(f);
                    }
                }
                None
            }
            "e_power" => {
                let f = lin_product(a, &vec![(2, 3); d as usize])?;
                within(a, f).then_some(f)
            }
            "f_root_zero" => {
                let k = d / 2;
                let (a0, an) = end_pair(s, digits);
                let g = ends_with_middle(a, s, d - k, digits, an, a0);
                let xk = poly_of(a, &[(k, "1".into())]);
                mul_outside(a, g, xk)
            }
            "i_pm_one_roots" => {
                // (x² − 1) times an (a′) draw: g(1) = g(−1) = 0, so the pre-test drops nothing (pre-test table only)
                let a0 = monic_worst(s, digits);
                let g = ends_with_middle(a, s, d.saturating_sub(2).max(1), digits, 1, a0);
                let q = poly_of(a, &[(2, "1".into()), (0, "-1".into())]);
                mul_outside(a, g, q)
            }
            "g_rational" => {
                // The tier's integer worst draw (a′) times 1/k, k of 2 digits, so the tier is unchanged and
                // g is exactly the integer worst case
                let a0 = monic_worst(s, digits);
                let g = ends_with_middle(a, s, d, digits, 1, a0);
                let k = 2 + splitmix64(s) % 98;
                let c = push_text(a, &format!("1/{k}")).unwrap();
                let kp = push_poly(a, 1, &[c], &[0]);
                mul_outside(a, g, kp)
            }
            _ => None,
        }
    }

    /// (rows of one `POLY_RATROOTS` or None past the limit, whether it refused TooLarge, the argument's digits), with the
    /// size and count caps given (so a table can go past them) and the pre-test on or off.
    fn rows_ratroots(fam: &str, d: u32, digits: u32, seed: u64, end: u32, cand: u64, pretest: bool) -> Option<(Option<usize>, bool, u32)> {
        let mut s = seed;
        let mut a = arena_new();
        let f = ratroots_arg(&mut a, &mut s, fam, d, digits)?;
        let md = poly_digits(&a, f);
        let mut t = trace_new();
        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
        let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_RATROOTS as u32, f, NA], [NA, NA], 0).ok()?;
        let r = super::poly_ratroots_capped(&mut cx, f, id, pretest, end, cand);
        let too_large = matches!(r, Err(ToolError::TooLarge));
        let rows = match r {
            Ok(_) | Err(ToolError::TooLarge) => Some(cx.t.kind.len()),
            Err(_) => None,
        };
        Some((rows, too_large, md))
    }

    /// The worst of `draws` draws at the real caps (None if any passes the limit or the family cannot be drawn), the
    /// argument digits seen (min, max) and how many draws were refused.
    pub(super) fn worst_ratroots(fam: &str, d: u32, digits: u32, draws: u64, pretest: bool) -> (Option<usize>, (u32, u32), u64) {
        let (mut w, mut lo, mut hi, mut refused) = (Some(0usize), u32::MAX, 0u32, 0u64);
        for k in 0..draws {
            let Some((r, tl, md)) = rows_ratroots(fam, d, digits, 20261202 + k, RATROOTS_END_DIGITS, RATROOTS_MAX_CANDIDATES, pretest)
            else {
                return (None, (lo, hi), refused);
            };
            lo = lo.min(md);
            hi = hi.max(md);
            refused += tl as u64;
            w = match (w, r) {
                (Some(x), Some(y)) => Some(x.max(y)),
                _ => None,
            };
            if w.is_none() {
                break;
            }
        }
        (w, (lo, hi), refused)
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_ratroots_size -- --ignored --nocapture --exact`: the
    /// size cap. Rows of x² + x + a₀ and a_n x² + x + a₀ with both ends the largest prime below 10^D (the
    /// trial division runs to √n), the count cap lifted, by D.
    #[test]
    #[ignore]
    fn table_ratroots_size() {
        println!("end_digits\tend\tone_end_rows\tboth_ends_rows ('-' past 1M)");
        for (dd, p) in [(4u32, 9973u64), (5, 99991), (6, 999983), (7, 9999991), (8, 99999989)] {
            let mut out = Vec::new();
            for both in [false, true] {
                let mut a = arena_new();
                let an = if both { p.to_string() } else { "1".to_string() };
                let f = poly_of(&mut a, &[(2, an), (1, "1".into()), (0, p.to_string())]);
                let mut t = trace_new();
                let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
                let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_RATROOTS as u32, f, NA], [NA, NA], 0).unwrap();
                let r = super::poly_ratroots_capped(&mut cx, f, id, false, 99, u64::MAX);
                out.push(if r.is_ok() { cx.t.kind.len().to_string() } else { "-".to_string() });
            }
            println!("{dd}\t{p}\t{}\t{}", out[0], out[1]);
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_ratroots_count -- --ignored --nocapture --exact`:
    /// the count cap. Rows by N = 2·d(a₀) (a_n = 1), degree and digits, the pre-test off and on (the size cap kept, the
    /// count cap lifted), the worst of 5 draws; a row stops at its first degree past 1M.
    #[test]
    #[ignore]
    fn table_ratroots_count() {
        println!("a0\tN\tdigits\tdegree\trows_without_pretest\trows_with_pretest ('-' past 1M)");
        for digits in [5u32, 10, 20] {
            for a0 in [6u64, 60, 360, 2520, 5040, 55440, 720720] {
                let n = 2 * (1..=a0).filter(|i| a0 % i == 0).count() as u64;
                for d in [2u32, 4, 8, 16, 32, 64] {
                    let mut cells = Vec::new();
                    for pretest in [false, true] {
                        let mut w = Some(0usize);
                        for k in 0..5u64 {
                            let mut s = 20261202 + k;
                            let mut a = arena_new();
                            let f = ends_with_middle(&mut a, &mut s, d, digits, 1, a0);
                            let mut t = trace_new();
                            let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
                            let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_RATROOTS as u32, f, NA], [NA, NA], 0).unwrap();
                            let r = super::poly_ratroots_capped(&mut cx, f, id, pretest, RATROOTS_END_DIGITS, u64::MAX);
                            w = match (w, r) {
                                (Some(x), Ok(_)) => Some(x.max(cx.t.kind.len())),
                                _ => None,
                            };
                            if w.is_none() {
                                break;
                            }
                        }
                        cells.push(w);
                    }
                    let t = |w: Option<usize>| w.map_or("-".to_string(), |x| x.to_string());
                    println!("{a0}\t{n}\t{digits}\t{d}\t{}\t{}", t(cells[0]), t(cells[1]));
                    if cells.iter().all(|c| c.is_none()) {
                        break;
                    }
                }
            }
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_ratroots -- --ignored --nocapture --exact`: worst rows
    /// over 5 draws per family, tier and degree at the real size and count caps (a family stops at its first degree past
    /// 1M), the arguments' actual digits, and the draws refused by the size or count cap.
    #[test]
    #[ignore]
    fn table_ratroots() {
        println!("family\tdigits\tdegree\tworst_rows (5 draws; '-' past 1M or not drawable)\targ_digits_min\targ_digits_max\trefused");
        for digits in [5u32, 10, 20] {
            for fam in RATROOTS_FAMILIES {
                for d in [2u32, 4, 8, 12, 16, 24, 32, 48, 64] {
                    let (w, (lo, hi), refused) = worst_ratroots(fam, d, digits, 5, false);
                    println!("{fam}\t{digits}\t{d}\t{}\t{lo}\t{hi}\t{refused}", w.map_or("-".into(), |x| x.to_string()));
                    if w.is_none() {
                        break;
                    }
                }
            }
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_ratroots_m1 -- --ignored --nocapture --exact`:
    /// monic g with a₀ at the count cap's worst (d(a₀) = 120 or 128, 5 and 6 digits), by tier and degree below
    /// the caps, the count cap lifted to 256 (worst of 5 draws).
    #[test]
    #[ignore]
    fn table_ratroots_m1() {
        println!("a0	N	digits	degree	worst_rows (5 draws; '-' past 1M)");
        for digits in [5u32, 10, 20] {
            for a0 in [55440u64, 83160, 98280, 999000, 999936, 973896, 991872, 981288] {
                let n = 2 * (1..=a0).filter(|i| a0 % i == 0).count() as u64;
                for d in 8u32..=23 {
                    let mut w = Some(0usize);
                    for k in 0..5u64 {
                        let mut s = 20261202 + k;
                        let mut a = arena_new();
                        let f = ends_with_middle(&mut a, &mut s, d, digits, 1, a0);
                        let mut t = trace_new();
                        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
                        let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_RATROOTS as u32, f, NA], [NA, NA], 0).unwrap();
                        let r = super::poly_ratroots_capped(&mut cx, f, id, false, RATROOTS_END_DIGITS, 256);
                        w = match (w, r) {
                            (Some(x), Ok(_)) => Some(x.max(cx.t.kind.len())),
                            _ => None,
                        };
                        if w.is_none() {
                            break;
                        }
                    }
                    println!("{a0}	{n}	{digits}	{d}	{}", w.map_or("-".into(), |x: usize| x.to_string()));
                    if w.is_none() {
                        break;
                    }
                }
            }
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_ratroots_sweep -- --ignored --nocapture --exact`:
    /// every monic a₀ < 10⁶ with 112 to 128 divisors (N 224 to 256), one draw at 5 digits, degree 8; the ten
    /// costliest, to choose the worst ends for the families.
    #[test]
    #[ignore]
    fn table_ratroots_sweep() {
        let mut out: Vec<(usize, u64, u64)> = Vec::new();
        for a0 in 50_000u64..1_000_000 {
            let mut c = 0u64;
            let mut i = 1u64;
            while i * i <= a0 {
                if a0 % i == 0 {
                    c += if i * i == a0 { 1 } else { 2 };
                }
                i += 1;
            }
            if !(112..=128).contains(&c) {
                continue;
            }
            let mut s = 20261202;
            let mut a = arena_new();
            let f = ends_with_middle(&mut a, &mut s, 8, 5, 1, a0);
            let mut t = trace_new();
            let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
            let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_RATROOTS as u32, f, NA], [NA, NA], 0).unwrap();
            let r = super::poly_ratroots_capped(&mut cx, f, id, false, RATROOTS_END_DIGITS, 256);
            out.push((if r.is_ok() { cx.t.kind.len() } else { usize::MAX }, a0, 2 * c));
        }
        out.sort();
        println!("a0	N	rows (5 digits, degree 8, one draw)");
        for (r, a0, n) in out.iter().rev().take(10) {
            println!("{a0}	{n}	{r}");
        }
        println!("of {} values", out.len());
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_ratroots_fine -- --ignored --nocapture --exact`: unit
    /// steps between the main grid's 16 and 24 for the binding families (5 draws; a family stops at its first '-').
    #[test]
    #[ignore]
    fn table_ratroots_fine() {
        println!("family\tdigits\tdegree\tworst_rows (5 draws; '-' past 1M)\targ_digits_min\targ_digits_max\trefused");
        for digits in [5u32, 10, 20] {
            for fam in ["a_ends_N", "a1_monic_composite", "g_rational", "h_prime_ends"] {
                for d in 17u32..=23 {
                    let (w, (lo, hi), refused) = worst_ratroots(fam, d, digits, 5, false);
                    println!("{fam}\t{digits}\t{d}\t{}\t{lo}\t{hi}\t{refused}", w.map_or("-".into(), |x| x.to_string()));
                    if w.is_none() {
                        break;
                    }
                }
            }
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_ratroots_pretest -- --ignored --nocapture --exact`:
    /// family (a′), (x² − 1)·(a′) (where the pre-test drops nothing) and the root families with the g(±1)
    /// pre-test off and on (worst of 5 draws).
    #[test]
    #[ignore]
    fn table_ratroots_pretest() {
        println!("family\tdigits\tdegree\trows_without\trows_with");
        for fam in ["a1_monic_composite", "i_pm_one_roots", "a_ends_N", "b_small_roots", "d_q_over_1"] {
            for digits in [5u32, 20] {
                for d in [4u32, 12, 18] {
                    let (w0, _, _) = worst_ratroots(fam, d, digits, 5, false);
                    let (w1, _, _) = worst_ratroots(fam, d, digits, 5, true);
                    let t = |w: Option<usize>| w.map_or("-".to_string(), |x| x.to_string());
                    println!("{fam}\t{digits}\t{d}\t{}\t{}", t(w0), t(w1));
                }
            }
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_ratroots_edges -- --ignored --nocapture --exact`:
    /// the worst of 20 draws per family at each tier's degree cap.
    #[test]
    #[ignore]
    fn table_ratroots_edges() {
        println!("family\tdigits\tdegree\tat\tworst_rows (20 draws; '-' past 1M or not drawable)\targ_digits_min\targ_digits_max\trefused");
        for digits in [5u32, 10, 20] {
            for fam in RATROOTS_FAMILIES {
                let c = ratroots_cap(digits, fam == "g_rational");
                for (d, at) in [(c, "cap"), (c + 1, "cap+1")] {
                    let (w, (lo, hi), refused) = worst_ratroots(fam, d, digits, 20, RATROOTS_PRETEST);
                    println!("{fam}\t{digits}\t{d}\t{at}\t{}\t{lo}\t{hi}\t{refused}", w.map_or("-".into(), |x| x.to_string()));
                }
            }
        }
    }

    /// The worst of `draws` seeded draws, or None if any draw passes the limit.
    fn worst(op: u16, df: u32, dg: u32, digits: u32, rat: bool, monic: bool, draws: u64) -> Option<usize> {
        let mut w = 0usize;
        for k in 0..draws {
            w = w.max(rows(op, df, dg, digits, rat, monic, 20261126 + k)?);
        }
        Some(w)
    }

    fn divisor_degrees(df: u32) -> Vec<u32> {
        let mut v: Vec<u32> = [1, df / 4, df / 2, (3 * df) / 4, df].into_iter().filter(|&d| d >= 1).collect();
        v.sort();
        v.dedup();
        v
    }

    pub(super) fn work(df: u32, dg: u32) -> u32 {
        if dg > df {
            0
        } else {
            (df - dg + 1) * (dg + 1)
        }
    }

    // ---------------------------------------------------------------- POLY_FACTOR,

    /// The draw families: (a) dense random (irreducible almost always: one Berlekamp, the early exit);
    /// (b) a product of two random factors (reducible at every prime: five Berlekamps, then refused); (k) the leading coefficient is
    /// the largest product of the first odd primes that fits the tier, so the scan skips them, and its product
    /// form (l); (m) not square-free mod many small primes: f = g²·u + M·h with M the product of the odd primes from
    /// 5 that fits, so f is square-free at 3 (the shortcut passes) and a square mod every prime in M (each costs the scan a traced
    /// square-free test); (g) rational coefficients.
    /// Further families: (c) products of random monic quadratics, (d) Swinnerton-Dyer S₃ / S₄ / S₅ (degree 8 / 16 / 32) moved
    /// into a tier by x → x + a, (n) a·b² (Yun's path), (p) good primes forced away (20 digits only) and (x) xⁿ − 1.
    /// Also (q), the every-subset worst case (r = 16 at every good prime, no true factor; lc the product
    /// of the small odd primes, g ≡ lc·∏ of 16 distinct irreducible quadratics and cubics (at degree 31, a linear and 15 quadratics) mod each of the five good primes, by
    /// the Chinese remainder theorem; 10 and 20 digits only, 5 digits cannot hold it) and (h) ∏(x − i).
    /// Also: products of special factors that split into many pieces mod every prime (Swinnerton-Dyer
    /// S₂, S₃, S₄ and SD(2, 3, 7), SD(2, 5, 7), SD(3, 5, 7), Φ₁₂, Φ₂₄, at random shifts) and the same beside one Eisenstein
    /// factor at 3 with lc 2 … 9 (the 2,192,329-row case: E₁₂·Φ₂₄·S₃ at 5 digits). Both are measured at every fourth degree up
    /// to the cap, not only at the cap, since their cost is not monotone in the degree.
    pub(super) const FACTOR_FAMILIES: [&str; 15] = [
        "s_specials",
        "e_eis_specials",
        "q_every_subset",
        "h_linear",
        "a_random",
        "b_product",
        "k_lc_primes",
        "l_lc_product",
        "m_sq_mod_primes",
        "g_rational",
        "c_quads",
        "d_sd",
        "n_yun",
        "p_forced",
        "x_cyclo",
    ];

    fn dense_text(a: &mut Arena, v: &[i128]) -> u32 {
        let terms: Vec<(u32, String)> = (0..v.len()).rev().filter(|&e| v[e] != 0).map(|e| (e as u32, v[e].to_string())).collect();
        poly_of(a, &terms)
    }

    fn imul(x: &[i128], y: &[i128]) -> Vec<i128> {
        let mut out = vec![0i128; x.len() + y.len() - 1];
        for (i, &p) in x.iter().enumerate() {
            for (j, &q) in y.iter().enumerate() {
                out[i + j] += p * q;
            }
        }
        out
    }

    /// S_k, the Swinnerton-Dyer polynomial of √2, √3, √5, … (k primes): S_{k+1}(x) = A² − q·B², from S_k(x + y) = A + y·B, y² = q.
    fn swinnerton_dyer(k: usize) -> Vec<i128> {
        sd_of(&[2i128, 3, 5, 7, 11][..k])
    }

    /// The minimal polynomial of √q₀ + √q₁ + … (distinct primes), degree 2^len.
    pub(super) fn sd_of(qs: &[i128]) -> Vec<i128> {
        let mut s: Vec<i128> = vec![-qs[0], 0, 1];
        for &q in &qs[1..] {
            let n = s.len() - 1;
            let (mut aa, mut bb) = (vec![0i128; n + 1], vec![0i128; n + 1]);
            for (j, &c) in s.iter().enumerate() {
                let mut binom = 1i128;
                for i in 0..=j {
                    let t = c * binom * q.pow((i / 2) as u32);
                    if i % 2 == 0 {
                        aa[j - i] += t;
                    } else {
                        bb[j - i] += t;
                    }
                    binom = binom * (j - i) as i128 / (i + 1) as i128;
                }
            }
            let a2 = imul(&aa, &aa);
            let b2 = imul(&bb, &bb);
            s = a2.iter().zip(b2.iter()).map(|(x, y)| x - q * y).collect();
            while s.last() == Some(&0) {
                s.pop();
            }
        }
        s
    }

    fn ishift(x: &[i128], a: i128) -> Vec<i128> {
        let mut out = vec![0i128];
        for &c in x.iter().rev() {
            out = imul(&out, &[a, 1]);
            out[0] += c;
        }
        out
    }

    /// The largest product of the odd primes from 5 (5·7·11·…) with at most `digits` digits (1 below 1 digit).
    fn odd_primorial_from5(digits: u32) -> u128 {
        let mut c: u128 = 1;
        for p in odd_primes(30).into_iter().skip(1) {
            let n = c * p as u128;
            if n.to_string().len() as u32 > digits {
                break;
            }
            c = n;
        }
        c
    }

    fn add_outside(a: &mut Arena, x: u32, y: u32) -> Option<u32> {
        let mut t0 = trace_new();
        let mut cx = Cx { a, t: &mut t0, lim: Limits { max_digits: 100_000, max_steps: u32::MAX } };
        Some(super::poly_addsub(&mut cx, x, y, false, NA).ok()?.0)
    }

    /// The largest product of the first odd primes (3·5·7·…) with at most `digits` digits.
    fn odd_primorial(digits: u32) -> u128 {
        let mut c: u128 = 1;
        for p in odd_primes(30) {
            let n = c * p as u128;
            if n.to_string().len() as u32 > digits {
                break;
            }
            c = n;
        }
        c.max(3)
    }

    /// A dense draw with the leading coefficient `lc`.
    fn draw_lc(a: &mut Arena, s: &mut u64, degree: u32, digits: u32, lc: u128) -> u32 {
        let mut terms = vec![(degree, lc.to_string())];
        for e in (0..degree).rev() {
            let sg = if splitmix64(s) % 2 == 0 { "-" } else { "" };
            terms.push((e, format!("{sg}{}", digits_text(s, digits))));
        }
        poly_of(a, &terms)
    }

    /// x·y with overflow as None (the special families' products can pass i128 before the tier test rejects them).
    fn cmul(x: &[i128], y: &[i128]) -> Option<Vec<i128>> {
        let mut out = vec![0i128; x.len() + y.len() - 1];
        for (i, &p) in x.iter().enumerate() {
            for (j, &q) in y.iter().enumerate() {
                out[i + j] = out[i + j].checked_add(p.checked_mul(q)?)?;
            }
        }
        Some(out)
    }

    /// p(x + a) with overflow as None.
    fn cshift(x: &[i128], a: i128) -> Option<Vec<i128>> {
        let mut out = vec![0i128];
        for &c in x.iter().rev() {
            out = cmul(&out, &[a, 1])?;
            out[0] = out[0].checked_add(c)?;
        }
        Some(out)
    }

    /// The special factors of the families (each irreducible over Q, each split into pieces of degree ≤ 2 mod every prime, or
    /// nearly so): S₂, Φ₁₂ (degree 4); S₃, Φ₂₄, SD(2, 3, 7), SD(2, 5, 7), SD(3, 5, 7) (degree 8); S₄ (degree 16).
    pub(super) fn specials() -> Vec<Vec<i128>> {
        vec![
            sd_of(&[2, 3]),
            vec![1, 0, -1, 0, 1],
            sd_of(&[2, 3, 5]),
            vec![1, 0, 0, 0, -1, 0, 0, 0, 1],
            sd_of(&[2, 3, 7]),
            sd_of(&[2, 5, 7]),
            sd_of(&[3, 5, 7]),
            sd_of(&[2, 3, 5, 7]),
        ]
    }

    /// An Eisenstein polynomial at 3 of degree e (irreducible): lc in 2 … 9 not divisible by 3, the other coefficients multiples of
    /// 3 up to 3·k in size, the constant 3·u with 3 ∤ u.
    fn eisenstein3(s: &mut u64, e: usize, k: u64) -> Vec<i128> {
        let mut v: Vec<i128> = (0..e).map(|_| 3 * ((splitmix64(s) % (2 * k + 1)) as i128 - k as i128)).collect();
        let u = loop {
            let u = (splitmix64(s) % (2 * k + 1)) as i128 - k as i128;
            if u % 3 != 0 {
                break u;
            }
        };
        v[0] = 3 * u;
        let lc = [2i128, 4, 5, 7, 8][(splitmix64(s) % 5) as usize];
        v.push(lc);
        v
    }

    /// Products at degree d: special factors at random shifts (the shift range grows with the tier), the rest of the degree an
    /// Eisenstein factor at 3 (the Eisenstein case has degree 2 to d − 8; the special case has only the remainder below 4, if any). Up to 400 tries to land in the tier.
    fn special_product(s: &mut u64, fam: &str, d: u32, digits: u32) -> Option<Vec<i128>> {
        let sp = specials();
        let (shift, k) = match digits {
            5 => (3i128, 3u64),
            10 => (12, 40),
            _ => (200, 4000),
        };
        for _ in 0..400 {
            let d = d as usize;
            let e = if fam == "e_eis_specials" {
                if d < 10 {
                    return None;
                }
                let e0 = 2 + (splitmix64(s) % (d as u64 - 9)) as usize;
                e0 + (d - e0) % 4
            } else {
                d % 4
            };
            if e > d || (fam == "e_eis_specials" && d - e < 8) {
                continue;
            }
            let mut f = if e > 0 { eisenstein3(s, e, k) } else { vec![1i128] };
            let mut left = d - e;
            let mut ok = true;
            while left > 0 {
                let fits: Vec<&Vec<i128>> = sp.iter().filter(|q| q.len() - 1 <= left).collect();
                let q = fits[(splitmix64(s) % fits.len() as u64) as usize];
                let a = (splitmix64(s) % (2 * shift as u64 + 1)) as i128 - shift;
                match cshift(q, a).and_then(|q| cmul(&f, &q)) {
                    Some(g) => f = g,
                    None => {
                        ok = false;
                        break;
                    }
                }
                left -= q.len() - 1;
            }
            if !ok {
                continue;
            }
            let md = f.iter().map(|c| c.unsigned_abs().to_string().len() as u32).max().unwrap();
            if in_tier(md, digits) {
                return Some(f);
            }
        }
        None
    }

    fn factor_arg(a: &mut Arena, s: &mut u64, fam: &str, d: u32, digits: u32) -> Option<(u32, u32)> {
        let f = match fam {
            "a_random" => draw(a, s, d, digits, false, false),
            "g_rational" => draw(a, s, d, digits, true, false),
            "k_lc_primes" => draw_lc(a, s, d, digits, odd_primorial(digits)),
            "s_specials" | "e_eis_specials" => {
                let f = special_product(s, fam, d, digits)?;
                let md = f.iter().map(|c| c.unsigned_abs().to_string().len() as u32).max().unwrap();
                let v = dense_text(a, &f);
                return Some((v, md));
            }
            "h_linear" => {
                // d! is the constant term: past 21 it leaves the 20-digit tier (and past 33 overflows i128)
                if d > 21 {
                    return None;
                }
                let f: Vec<i128> = (1..=d as i128).fold(vec![1i128], |acc, i| imul(&acc, &[-i, 1]));
                let md = f.iter().map(|c| c.unsigned_abs().to_string().len() as u32).max().unwrap();
                if !in_tier(md, digits) {
                    return None;
                }
                let v = dense_text(a, &f);
                return Some((v, md));
            }
            "q_every_subset" => {
                let (bad, good): (&[u64], [u64; 5]) = match digits {
                    10 => (&[3, 5, 7, 11, 13, 17, 19, 23], [29, 31, 37, 41, 43]),
                    20 => (&[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], [53, 59, 61, 67, 71]),
                    _ => return None,
                };
                if !(31..=48).contains(&d) {
                    return None;
                }
                let lc: u128 = bad.iter().map(|&p| p as u128).product();
                // degree 31 (the 20-digit cap, when it was 31): one linear and 15 quadratics
                let cubics = d.saturating_sub(32) as usize;
                let linears = if d == 31 { 1 } else { 0 };
                // the target mod each good prime: lc times 16 distinct monic irreducibles (no root mod p): c cubics, 16 − c quadratics
                let mut targets: Vec<Vec<u64>> = Vec::new();
                for &p in &good {
                    let mut fs: Vec<Vec<u64>> = Vec::new();
                    while fs.len() < 16 {
                        let k = if fs.len() < linears { 1 } else if fs.len() < cubics { 3 } else { 2 };
                        let mut q: Vec<u64> = (0..k).map(|_| splitmix64(s) % p).collect();
                        q.push(1);
                        let root = k > 1 && (0..p).any(|x| q.iter().rev().fold(0u64, |acc, &c| (acc * x + c) % p) == 0);
                        if !root && !fs.contains(&q) {
                            fs.push(q);
                        }
                    }
                    let mut t = vec![(lc % p as u128) as u64];
                    for q in &fs {
                        let mut out = vec![0u64; t.len() + q.len() - 1];
                        for (i, &x) in t.iter().enumerate() {
                            for (j, &y) in q.iter().enumerate() {
                                out[i + j] = (out[i + j] + x * y) % p;
                            }
                        }
                        t = out;
                    }
                    targets.push(t);
                }
                let m: u128 = good.iter().map(|&p| p as u128).product();
                let span = (10u128.pow(digits - 1) / m).max(1);
                let mut terms = vec![(d, lc.to_string())];
                for e in (0..d).rev() {
                    // Garner's CRT, then moved into the tier by a multiple of m (either sign keeps the residues)
                    let (mut x, mut mm) = (0u128, 1u128);
                    for (i, &p) in good.iter().enumerate() {
                        let r = targets[i][e as usize] as u128;
                        let pp = p as u128;
                        let diff = (r + pp - x % pp) % pp;
                        let inv = (1..pp).find(|&t| (mm % pp) * t % pp == 1).unwrap();
                        x += mm * (diff * inv % pp);
                        mm *= pp;
                    }
                    let k = splitmix64(s) as u128 % span + 1;
                    let text = if splitmix64(s) % 2 == 0 { format!("-{}", m * k - x) } else { (x + m * (k - 1)).to_string() };
                    terms.push((e, text));
                }
                poly_of(a, &terms)
            }
            "x_cyclo" => {
                if digits != 5 {
                    return None;
                }
                poly_of(a, &[(d, "1".into()), (0, "-1".into())])
            }
            "d_sd" => {
                let k = match d {
                    8 => 3,
                    16 => 4,
                    32 => 5,
                    _ => return None,
                };
                let sd = swinnerton_dyer(k);
                let lo = match digits {
                    5 => 1,
                    10 => 6,
                    _ => 11,
                };
                let mut shift = 0i128;
                loop {
                    let v = ishift(&sd, shift);
                    let md = v.iter().map(|c| c.unsigned_abs().to_string().len() as u32).max().unwrap();
                    if (lo..=digits).contains(&md) {
                        let f = dense_text(a, &v);
                        return Some((f, md));
                    }
                    if md > digits || shift > 1_000_000 {
                        return None;
                    }
                    shift = if shift == 0 { 1 } else { shift * 2 };
                }
            }
            "p_forced" => {
                // lc = 3·5·…·53 (every prime to 53 bad) and the rest divisible by 59·61·67·71·73 (not square-free there)
                if digits != 20 || d < 2 {
                    return None;
                }
                let lc: u128 = [3u128, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].iter().product();
                let q: u128 = [59u128, 61, 67, 71, 73].iter().product();
                let mut terms = vec![(d, lc.to_string())];
                for e in (0..d).rev() {
                    let sg = if splitmix64(s) % 2 == 0 { "-" } else { "" };
                    terms.push((e, format!("{sg}{}", q * (1 + splitmix64(s) % 9) as u128)));
                }
                poly_of(a, &terms)
            }
            "c_quads" | "n_yun" => {
                if d < 2 {
                    return None;
                }
                let mut fd = (digits / 2).max(1);
                for _ in 0..400 {
                    let f = if fam == "c_quads" {
                        let mut f: Option<u32> = None;
                        let mut left = d;
                        while left > 0 {
                            let k = if left >= 2 { 2 } else { 1 };
                            let mut q = draw(a, s, k, fd, false, true);
                            if k == 2 {
                                q = draw_lc(a, s, 2, fd, 1);
                            }
                            f = Some(match f {
                                None => q,
                                Some(p) => mul_outside(a, p, q)?,
                            });
                            left -= k;
                        }
                        f?
                    } else {
                        let kb = (d / 3).max(1);
                        let b = draw(a, s, kb, fd, false, false);
                        let b2 = mul_outside(a, b, b)?;
                        if d == 2 * kb {
                            b2
                        } else {
                            let x = draw(a, s, d - 2 * kb, fd, false, false);
                            mul_outside(a, x, b2)?
                        }
                    };
                    let md = poly_digits(a, f);
                    if in_tier(md, digits) {
                        return Some((f, md));
                    }
                    if md > digits && fd > 1 {
                        fd -= 1;
                    } else if md < digits && !in_tier(md, digits) {
                        fd += 1;
                    }
                }
                return None;
            }
            "m_sq_mod_primes" => {
                if d < 2 {
                    return None;
                }
                let mut md_room = digits.saturating_sub(2).max(1);
                for _ in 0..400 {
                    let g = draw(a, s, d / 2, 1, false, false);
                    let mut sq = mul_outside(a, g, g)?;
                    if d % 2 == 1 {
                        let u = draw(a, s, 1, 1, false, false);
                        sq = mul_outside(a, sq, u)?;
                    }
                    let m = odd_primorial_from5(md_room);
                    let mc = push_text(a, &m.to_string()).unwrap();
                    let mp = push_poly(a, 1, &[mc], &[0]);
                    let h = draw(a, s, d - 1, 1, false, false);
                    let mh = mul_outside(a, h, mp)?;
                    let f = add_outside(a, sq, mh)?;
                    let md = poly_digits(a, f);
                    if in_tier(md, digits) {
                        return Some((f, md));
                    }
                    if md > digits && md_room > 1 {
                        md_room -= 1;
                    } else if md < digits && !in_tier(md, digits) {
                        md_room += 1;
                    }
                }
                return None;
            }
            "b_product" | "l_lc_product" => {
                if d < 2 {
                    return None;
                }
                let mut fd = (digits / 2).max(1);
                for _ in 0..400 {
                    let x = if fam == "b_product" {
                        draw(a, s, d / 2, fd, false, false)
                    } else {
                        draw_lc(a, s, d / 2, fd, odd_primorial(fd))
                    };
                    let y = draw(a, s, d - d / 2, fd, false, false);
                    let f = mul_outside(a, x, y)?;
                    let md = poly_digits(a, f);
                    if in_tier(md, digits) {
                        return Some((f, md));
                    }
                    if md > digits && fd > 1 {
                        fd -= 1;
                    } else if md < digits && !in_tier(md, digits) {
                        fd += 1;
                    }
                }
                return None;
            }
            _ => return None,
        };
        Some((f, poly_digits(a, f)))
    }

    /// (rows of one `POLY_FACTOR`, refusals by its rule included, or None past the limit; the argument's digits; whether the
    /// rule refused it).
    fn rows_factor(fam: &str, d: u32, digits: u32, seed: u64) -> Option<(Option<usize>, u32, bool)> {
        rows_factor_with(fam, d, digits, seed, None, FACTOR_MAX_R).map(|x| (x.0, x.1, x.2))
    }

    /// A table cell: rows, "-" past 1M, "n/d" when the family cannot be drawn in the tier.
    fn cell(w: Option<usize>, lo: u32) -> String {
        match w {
            Some(x) => x.to_string(),
            None if lo == u32::MAX => "n/d".to_string(),
            None => "-".to_string(),
        }
    }

    /// The degrees a family is measured at around cap c: c and c + 1; for (s) and (e) also every fourth degree from 8 up to the cap
    /// (their cost is not monotone in the degree).
    pub(super) fn factor_degrees(fam: &str, c: u32) -> Vec<u32> {
        let mut v: Vec<u32> = if fam == "s_specials" || fam == "e_eis_specials" { (8..c).step_by(4).collect() } else { Vec::new() };
        v.extend([c, c + 1]);
        v
    }

    /// Whether a family has a draw at this degree and tier (S_k only at 8 / 16 / 32; xⁿ − 1 at 5 digits; (p) at 20 digits).
    fn drawable(fam: &str, d: u32, digits: u32) -> bool {
        match fam {
            "d_sd" => [8, 16, 32].contains(&d),
            "s_specials" => d >= 4,
            "e_eis_specials" => d >= 10,
            "x_cyclo" => digits == 5,
            "p_forced" => digits == 20 && d >= 2,
            "q_every_subset" => (digits == 10 || digits == 20) && (31..=48).contains(&d),
            "b_product" | "l_lc_product" | "m_sq_mod_primes" | "c_quads" | "n_yun" => d >= 2,
            _ => true,
        }
    }

    /// `rows_factor` with Yun's cap and the r cap set by the caller, and the coarse units counted.
    fn rows_factor_with(fam: &str, d: u32, digits: u32, seed: u64, yun: Option<u32>, max_r: u64) -> Option<(Option<usize>, u32, bool, u64)> {
        let mut s = seed;
        let mut a = arena_new();
        let (f, md) = factor_arg(&mut a, &mut s, fam, d, digits)?;
        let mut t = trace_new();
        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
        let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_FACTOR as u32, f, NA], [NA, NA], 0).ok()?;
        let u0 = FACTOR_UNITS.load(std::sync::atomic::Ordering::Relaxed);
        let r = super::poly_factor_with(&mut cx, f, id, yun, max_r);
        let units = FACTOR_UNITS.load(std::sync::atomic::Ordering::Relaxed) - u0;
        match r {
            Ok(_) => Some((Some(cx.t.kind.len()), md, false, units)),
            Err(ToolError::TooLarge) => Some((Some(cx.t.kind.len()), md, true, units)),
            Err(_) => Some((None, md, false, units)),
        }
    }

    /// The worst of `draws` draws (None if any passes the limit or the family cannot be drawn), the argument digits seen and
    /// the draws refused.
    pub(super) fn worst_factor(fam: &str, d: u32, digits: u32, draws: u64) -> (Option<usize>, (u32, u32), u64) {
        let (mut w, mut lo, mut hi, mut refused) = (Some(0usize), u32::MAX, 0u32, 0u64);
        for k in 0..draws {
            // a draw the family cannot place in the tier is skipped; none drawable reads (None, (u32::MAX, 0))
            let Some((r, md, tl)) = rows_factor(fam, d, digits, 20261202 + k) else { continue };
            lo = lo.min(md);
            hi = hi.max(md);
            refused += tl as u64;
            w = match (w, r) {
                (Some(x), Some(y)) => Some(x.max(y)),
                _ => None,
            };
            if w.is_none() {
                break;
            }
        }
        (if lo == u32::MAX { None } else { w }, (lo, hi), refused)
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_factor -- --ignored --nocapture --exact`: worst rows over
    /// 5 draws per family, tier and degree (a family stops at its first degree past 1M), the arguments' digits and the draws
    /// the prime rule refused.
    #[test]
    #[ignore]
    fn table_factor() {
        println!("family\tdigits\tdegree\tworst_rows (5 draws; '-' past 1M)\targ_digits_min\targ_digits_max\trefused");
        for digits in [5u32, 10, 20] {
            for fam in FACTOR_FAMILIES {
                for d in [2u32, 3, 4, 6, 8, 10, 12, 14, 16, 20, 24, 32, 48, 64] {
                    if !drawable(fam, d, digits) {
                        continue;
                    }
                    let (w, (lo, hi), refused) = worst_factor(fam, d, digits, 5);
                    println!("{fam}\t{digits}\t{d}\t{}\t{lo}\t{hi}\t{refused}", cell(w, lo));
                    if w.is_none() {
                        break;
                    }
                }
            }
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_factor_edges -- --ignored --nocapture --exact`: the worst
    /// of 20 draws per family at each tier's degree cap and one above.
    /// `cargo test -p riftmaths --release --lib poly::measure::table_factor_r -- --ignored --nocapture --exact`: the r
    /// cap. Rows, units and wall time with the r cap lifted, for (d) S₃ / S₄ / S₅ (r = 4 / 8 / 16 at every prime) and (c) products
    /// of quadratics, by tier (worst of 5 draws).
    #[test]
    #[ignore]
    fn table_factor_r() {
        println!("family\tdigits\tdegree\tworst_rows (5 draws; '-' past 1M)\tworst_units\tms\trefused");
        for digits in [5u32, 10, 20] {
            for (fam, d) in [("d_sd", 8u32), ("d_sd", 16), ("d_sd", 32), ("c_quads", 8), ("c_quads", 16), ("c_quads", 24), ("c_quads", 32)] {
                let t0 = std::time::Instant::now();
                let (mut w, mut wu, mut refused) = (Some(0usize), 0u64, 0u64);
                let mut nd = false;
                for k in 0..5u64 {
                    let Some((r, _, tl, u)) = rows_factor_with(fam, d, digits, 20261203 + k, None, 64) else { nd = true; w = None; break };
                    wu = wu.max(u);
                    refused += tl as u64;
                    w = match (w, r) {
                        (Some(x), Some(y)) => Some(x.max(y)),
                        _ => None,
                    };
                }
                println!("{fam}\t{digits}\t{d}\t{}\t{wu}\t{}\t{refused}", if nd { "n/d".to_string() } else { cell(w, 0) }, t0.elapsed().as_millis());
            }
        }
        // the shortcut path at high r: (x − 1)…(x − 7) times the first m monic quadratics irreducible mod 7 (coefficients 0 … 6,
        // in order), square-free mod 7 with r = 7 + m there and at least that elsewhere; one draw (it is fixed)
        println!("r_mod7\tm\tr\tdegree\targ_digits\trows ('-' past 1M)\tunits\tms\trefused");
        let quads: Vec<[i128; 3]> = (0..7i128)
            .flat_map(|b| (0..7i128).map(move |c| [c, b, 1]))
            .filter(|q| {
                let disc = ((q[1] * q[1] - 4 * q[0]) % 7 + 7) % 7;
                disc != 0 && ![1, 2, 4].contains(&disc)
            })
            .collect();
        for m in [1usize, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21] {
            let mut f = (1..=7).fold(vec![1i128], |acc, i| imul(&acc, &[-i, 1]));
            let mut big = false;
            for q in &quads[..m] {
                f = imul(&f, q);
                big |= f.iter().any(|c| c.unsigned_abs() > 10u128.pow(30));
            }
            if big {
                println!("r_mod7\t{m}\t{}\t-\tpast 30 digits", 7 + m);
                break;
            }
            let md = f.iter().map(|c| c.unsigned_abs().to_string().len()).max().unwrap();
            let mut a = arena_new();
            let fv = dense_text(&mut a, &f);
            let mut t = trace_new();
            let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: LIMIT } };
            let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_FACTOR as u32, fv, NA], [NA, NA], 0).unwrap();
            let u0 = FACTOR_UNITS.load(std::sync::atomic::Ordering::Relaxed);
            let t0 = std::time::Instant::now();
            let r = super::poly_factor_with(&mut cx, fv, id, None, 64);
            let units = FACTOR_UNITS.load(std::sync::atomic::Ordering::Relaxed) - u0;
            let rows = match &r {
                Ok(_) | Err(ToolError::TooLarge) => cx.t.kind.len().to_string(),
                Err(_) => "-".to_string(),
            };
            println!("r_mod7\t{m}\t{}\t{}\t{md}\t{rows}\t{units}\t{}\t{}", 7 + m, f.len() - 1, t0.elapsed().as_millis(), r.is_err());
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_factor_specials -- --ignored --nocapture --exact`: the inputs and S₅, with the coefficient bound and the early abort: rows, the outcome, and the drops by kind.
    #[test]
    #[ignore]
    fn table_factor_specials() {
        let sd = |q: &[i128], a: i128| ishift(&sd_of(q), a);
        let s2 = |a| sd(&[2, 3], a);
        let s3 = |a| sd(&[2, 3, 5], a);
        let s4 = |a| sd(&[2, 3, 5, 7], a);
        let phi24 = vec![1i128, 0, 0, 0, -1, 0, 0, 0, 1];
        let mut seed = 20261203u64;
        let e12 = loop {
            let mut e = eisenstein3(&mut seed, 12, 3);
            e[12] = 7;
            let f = imul(&imul(&e, &phi24), &s3(0));
            if f.iter().map(|c| c.unsigned_abs().to_string().len()).max().unwrap() <= 5 {
                break e;
            }
        };
        let cases: Vec<(&str, Vec<i128>)> = vec![
            ("E12(lc 7)·Phi24·S3", imul(&imul(&e12, &phi24), &s3(0))),
            ("S3(x+1)·S3(x-1)·S3", imul(&imul(&s3(1), &s3(-1)), &s3(0))),
            ("S3·S3(x+1)·S3(x+2)", imul(&imul(&s3(0), &s3(1)), &s3(2))),
            ("S3·S3(x+1)·S3(x+2)·S2(x+3)", imul(&imul(&imul(&s3(0), &s3(1)), &s3(2)), &s2(3))),
            ("S4·S3(x+1)", imul(&s4(0), &s3(1))),
            ("S4·S3(x+1)·S2(x+2)", imul(&imul(&s4(0), &s3(1)), &s2(2))),
            ("S4·S2(x+1)·S2(x+2)·S2(x+3)", imul(&imul(&imul(&s4(0), &s2(1)), &s2(2)), &s2(3))),
            ("S4·SD(2,3,7)", imul(&s4(0), &sd(&[2, 3, 7], 0))),
            ("SD(2,5,7)·SD(3,5,7)·S2", imul(&imul(&sd(&[2, 5, 7], 0), &sd(&[3, 5, 7], 0)), &s2(0))),
            ("S4", s4(0)),
            ("S4(x+1)·S4(x-1)", imul(&s4(1), &s4(-1))),
            ("S3^2·S2(x+1)", imul(&imul(&s3(0), &s3(0)), &s2(1))),
            ("S5", swinnerton_dyer(5)),
        ];
        println!("input\tdegree\tdigits\trows\tresult\tsubsets\tconst-test\tbound-drop\tdivided-failed\taccepted\tdivision-aborts\tms");
        for (name, f) in cases {
            let md = f.iter().map(|c| c.unsigned_abs().to_string().len()).max().unwrap();
            let mut a = arena_new();
            let fv = dense_text(&mut a, &f);
            let mut t = trace_new();
            let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: 20_000_000 } };
            let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_FACTOR as u32, fv, NA], [NA, NA], 0).unwrap();
            let t0 = std::time::Instant::now();
            let r = super::poly_factor_with(&mut cx, fv, id, None, FACTOR_MAX_R);
            let ms = t0.elapsed().as_millis();
            let tr = &cx.t;
            let rec: Vec<usize> = (0..tr.kind.len()).filter(|&i| tr.kind[i] == crate::trace::K_RECOMBINE).collect();
            let outc = |o: u32| rec.iter().filter(|&&i| tr.ins[i][2] == o).count();
            let aborts = (0..tr.kind.len()).filter(|&i| tr.kind[i] == K_COEFF_BOUND && tr.pos[i] == 1).count();
            let res = match &r {
                Ok(_) => "answered",
                Err(ToolError::TooLarge) => "refused",
                Err(_) => "past the limit",
            };
            println!(
                "{name}\t{}\t{md}\t{}\t{res}\t{}\t{}\t{}\t{}\t{}\t{aborts}\t{ms}",
                f.len() - 1,
                tr.kind.len(),
                rec.len(),
                outc(1),
                outc(4),
                outc(2),
                outc(3)
            );
        }
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_factor_yun -- --ignored --nocapture --exact`: the
    /// Yun path's caps: family (n) a·b² with Yun's cap lifted, by tier and degree (worst of 20 draws), integer and rational (b scaled).
    #[test]
    #[ignore]
    fn table_factor_yun() {
        println!("family\tdigits\tdegree\tworst_rows (20 draws; '-' past 1M)\targ_digits_min\targ_digits_max\trefused");
        for digits in [5u32, 10, 20] {
            for d in [2u32, 3, 4, 5, 6, 7, 8, 9, 10, 12] {
                let (mut w, mut lo, mut hi, mut refused) = (Some(0usize), u32::MAX, 0u32, 0u64);
                for k in 0..20u64 {
                    let Some((r, md, tl, _)) = rows_factor_with("n_yun", d, digits, 20261203 + k, Some(64), FACTOR_MAX_R) else { w = None; break };
                    lo = lo.min(md);
                    hi = hi.max(md);
                    refused += tl as u64;
                    w = match (w, r) {
                        (Some(x), Some(y)) => Some(x.max(y)),
                        _ => None,
                    };
                    if w.is_none() {
                        break;
                    }
                }
                println!("n_yun\t{digits}\t{d}\t{}\t{lo}\t{hi}\t{refused}", w.map_or("-".into(), |x| x.to_string()));
                if w.is_none() {
                    break;
                }
            }
        }
    }

    #[test]
    #[ignore]
    fn table_factor_edges() {
        println!("family\tdigits\tdegree\tworst_rows (20 draws; '-' past 1M)\targ_digits_min\targ_digits_max\trefused");
        for digits in [5u32, 10, 20] {
            for fam in FACTOR_FAMILIES {
                let c = factor_cap(digits, fam == "g_rational");
                for d in factor_degrees(fam, c) {
                    if !drawable(fam, d, digits) {
                        continue;
                    }
                    let (w, (lo, hi), refused) = worst_factor(fam, d, digits, 20);
                    println!("{fam}\t{digits}\t{d}\t{}\t{lo}\t{hi}\t{refused}", cell(w, lo));
                }
            }
        }
    }

    /// The cap rule, asserted for every cap: at the cap, the worst of 20 draws stays at or under 1,000,000 rows, for
    /// `POLY_DIVMOD` at every divisor degree of the grid.
    #[test]
    fn each_cap_worst_case_is_under_a_million_rows() {
        for digits in [5u32, 10, 20] {
            // EXQUO on divisible pairs
            let c = exquo_cap(digits);
            for dg in divisor_degrees(c) {
                assert!(worst_exquo(c, dg, digits, 20).is_some(), "EXQUO {digits} digits {c}/{dg}");
            }
            let c = prem_cap(digits);
            for dg in divisor_degrees(c) {
                assert!(worst(OP_POLY_PREM, c, dg, digits, false, false, 20).is_some(), "PREM {digits} digits {c}/{dg}");
            }
            for rat in [false, true] {
                let c = content_cap(digits, rat);
                assert!(worst(OP_POLY_CONTENT, c, 1, digits, rat, false, 20).is_some(), "CONTENT rat={rat} {digits} digits {c}");
            }
            assert!(worst(OP_POLY_DERIV, POLY_MAX_DEGREE, 1, digits, true, false, 20).is_some(), "DERIV {digits} digits");
            // Every family at the cap; the rational family at the rational cap
            for fam in GCD_FAMILIES {
                let c = gcd_cap(digits, fam == "f_rational");
                assert!(worst_gcd(fam, c, digits, 20).0.is_some(), "GCD {fam} {digits} digits {c}");
            }
            // Every family at the cap, its intermediates far below `max_digits`
            for fam in SQFREE_FAMILIES {
                let c = sqfree_cap(digits, fam == "f_rational");
                if fam == "d_cube" && c < 3 {
                    continue;
                }
                let (w, _, mi) = worst_sqfree(fam, c, digits, 20);
                assert!(w.is_some(), "SQFREE {fam} {digits} digits {c}");
                assert!(mi < 1_000, "SQFREE {fam} {digits} digits {c}: an intermediate of {mi} digits");
            }
                        // The families that can always be drawn at the cap (the product families are
            // bounded by the size cap first, and are far below 1M where they can be drawn)
            for fam in ["a_ends_N", "a1_monic_composite", "f_root_zero", "g_rational", "h_prime_ends"] {
                let c = ratroots_cap(digits, fam == "g_rational");
                assert!(worst_ratroots(fam, c, digits, 20, RATROOTS_PRETEST).0.is_some(), "RATROOTS {fam} {digits} digits {c}");
            }
            // Every family drawable at the cap, refusals by the prime rule included
            for fam in FACTOR_FAMILIES {
                let c = factor_cap(digits, fam == "g_rational");
                // the cap, and for (s) and (e) every fourth degree below it
                for d in factor_degrees(fam, c).into_iter().filter(|&d| d <= c) {
                    if !drawable(fam, d, digits) {
                        continue;
                    }
                    let (w, (lo, _), _) = worst_factor(fam, d, digits, 20);
                    assert!(w.is_some() || lo == u32::MAX, "FACTOR {fam} {digits} digits {d}");
                }
            }
            for rat in [false, true] {
                let m = mul_cap(digits, rat);
                assert!(worst(OP_POLY_MUL, m / 2, m - m / 2, digits, rat, false, 20).is_some(), "MUL rat={rat} {digits} digits degree {m}");
                for monic in [true, false] {
                    let c = div_cap(digits, rat, monic);
                    for dg in (1..=c).filter(|d| divisor_degrees(c).contains(d) || *d == c) {
                        assert!(
                            worst(OP_POLY_DIVMOD, c, dg, digits, rat, monic, 20).is_some(),
                            "DIVMOD rat={rat} monic={monic} {digits} digits {c}/{dg}"
                        );
                    }
                }
            }
        }
    }

    /// The finer cells below the main grid where a tier had no passing degree.
    #[test]
    #[ignore]
    fn table_small() {
        for digits in [10u32, 20] {
            for deg in [1u32, 2, 3, 4, 6] {
                let w = worst(OP_POLY_MUL, deg / 2, deg - deg / 2, digits, true, false, 5);
                println!("MUL	rat	{digits}	{}	{}	-	{}", deg / 2, deg - deg / 2, w.map_or("-".into(), |x| x.to_string()));
            }
        }
        for monic in [true, false] {
            let name = if monic { "DIV_monic" } else { "DIV_nonmonic" };
            for df in [1u32, 2] {
                for dg in 1..=df {
                    let w = worst(OP_POLY_DIVMOD, df, dg, 20, true, monic, 5);
                    println!("{name}	rat	20	{df}	{dg}	{}	{}", work(df, dg), w.map_or("-".into(), |x| x.to_string()));
                }
            }
        }
    }

    #[test]
    #[ignore]
    fn table() {
        println!("op\tcoef\tdigits\tdf\tdg\twork\tworst_rows (5 draws; '-' past 1M)");
        for rat in [false, true] {
            let kind = if rat { "rat" } else { "int" };
            for digits in [5u32, 10, 20] {
                for deg in [8u32, 16, 32, 64] {
                    let w = worst(OP_POLY_MUL, deg / 2, deg - deg / 2, digits, rat, false, 5);
                    println!("MUL\t{kind}\t{digits}\t{}\t{}\t-\t{}", deg / 2, deg - deg / 2, w.map_or("-".into(), |x| x.to_string()));
                }
                for monic in [true, false] {
                    let name = if monic { "DIV_monic" } else { "DIV_nonmonic" };
                    for df in [2u32, 4, 8, 16, 32, 64] {
                        for dg in divisor_degrees(df) {
                            let w = worst(OP_POLY_DIVMOD, df, dg, digits, rat, monic, 5);
                            println!("{name}\t{kind}\t{digits}\t{df}\t{dg}\t{}\t{}", work(df, dg), w.map_or("-".into(), |x| x.to_string()));
                        }
                    }
                }
            }
        }
    }

    /// Division over Q by the fraction-free route: contents, `POLY_PREM`, and one rescaling per coefficient.
    fn divmod_by_prem(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<(u32, u32)> {
        let (pf, auxf) = exec_nested(cx, OP_POLY_CONTENT, [x, NA, NA], id)?;
        let (pg, auxg) = exec_nested(cx, OP_POLY_CONTENT, [y, NA, NA], id)?;
        let (r, aux) = exec_nested(cx, OP_POLY_PREM, [pf, pg, NA], id)?;
        // pf·lc(pg)^δ = q·pg + r, so f = (q·s/c_g)·g + s·r with s = c_f / lc(pg)^δ
        let delta = constant(cx, id, degree(cx.a, x) - degree(cx.a, y) + 1)?;
        let lc = view(cx.a, pg)[0].1;
        let scale_by = exec(cx, OP_POW, [lc, delta, NA], id)?.0;
        let sr = cell_div(cx, auxf[0], scale_by, id)?;
        let sq = cell_div(cx, sr, auxg[0], id)?;
        Ok((scale(cx, aux[0], sq, id)?, scale(cx, r, sr, id)?))
    }

    /// The worst rows of both routes over `draws` draws ('-' past 4M), on the same arguments; where both finish, q and r must be equal.
    fn routes(df: u32, dg: u32, digits: u32, rat: bool, monic: bool, draws: u64) -> [Option<usize>; 2] {
        let mut worst = [Some(0usize); 2];
        for k in 0..draws {
            let mut s = 20261203 + k;
            let mut a = arena_new();
            let f = draw(&mut a, &mut s, df, digits, rat, false);
            let g = draw(&mut a, &mut s, dg, digits, rat, monic);
            let mut answers = Vec::new();
            for (way, w) in worst.iter_mut().enumerate() {
                let mut t = trace_new();
                let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: 4_000_000 } };
                let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_DIVMOD as u32, f, g], [NA, NA], 0).unwrap();
                let out = if way == 0 { poly_divmod(&mut cx, f, g, id).map(|(q, aux)| (q, aux[0])) } else { divmod_by_prem(&mut cx, f, g, id) };
                match out {
                    Ok(qr) => {
                        *w = w.map(|x| x.max(t.kind.len()));
                        answers.push((value_text(&a, qr.0), value_text(&a, qr.1)));
                    }
                    Err(_) => *w = None,
                }
            }
            assert!(answers.windows(2).all(|p| p[0] == p[1]), "the routes disagree: {df} {dg} {digits} {rat} {monic} draw {k}");
        }
        worst
    }

    /// `cargo test -p riftmaths --release --lib poly::measure::table_routes -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn table_routes() {
        println!("coef	divisor	digits	df	dg	plain	by_prem (worst rows of 5 draws; '-' past 4M)");
        for (rat, monic) in [(true, true), (true, false), (false, true), (false, false)] {
            for digits in [5u32, 10, 20] {
                for df in [1u32, 2, 4, 8, 16, 32] {
                    let mut plain = 0;
                    for dg in divisor_degrees(df) {
                        let w = routes(df, dg, digits, rat, monic, 5);
                        let t = w.map(|x| x.map_or("-".into(), |x| x.to_string()));
                        println!("{}	{}	{digits}	{df}	{dg}	{}	{}", if rat { "rat" } else { "int" }, if monic { "monic" } else { "other" }, t[0], t[1]);
                        plain += w[0].is_none() as u32;
                    }
                    if plain > 0 {
                        break;
                    }
                }
            }
        }
    }

    /// `POLY_PREM` over the divisor grid with integer coefficients (it takes no rationals), and
    /// `POLY_CONTENT` and `POLY_DERIV` at degree 64 with 20-digit rationals (linear in the terms). `POLY_EXQUO` is not
    /// measured separately: its steps are `PREM`'s without the scaling, so `PREM`'s cap bounds it.
    /// `cargo test -p riftmaths --release --lib poly::measure::table_basic_ops -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn table_basic_ops() {
        println!("op\tcoef\tdigits\tdf\tdg\twork\tworst_rows (5 draws; '-' past 1M)");
        for digits in [5u32, 10, 20] {
            for df in [4u32, 8, 12, 16, 24, 32, 48, 64] {
                for dg in divisor_degrees(df) {
                    let w = worst(OP_POLY_PREM, df, dg, digits, false, false, 5);
                    println!("PREM\tint\t{digits}\t{df}\t{dg}\t{}\t{}", work(df, dg), w.map_or("-".into(), |x| x.to_string()));
                }
            }
        }
        for op in [OP_POLY_CONTENT, OP_POLY_DERIV] {
            let w = worst(op, 64, 1, 20, true, false, 5);
            println!("{}\trat\t20\t64\t-\t-\t{}", tool_name(op), w.map_or("-".into(), |x| x.to_string()));
        }
    }

    /// `POLY_CONTENT` by degree, digits and coefficient kind (the lcm of the denominators grows with the terms).
    #[test]
    #[ignore]
    fn table_content() {
        for rat in [false, true] {
            for digits in [5u32, 10, 20] {
                for deg in [4u32, 8, 12, 16, 24, 32, 48, 64] {
                    let w = worst(OP_POLY_CONTENT, deg, 1, digits, rat, false, 5);
                    println!("CONTENT\t{}\t{digits}\t{deg}\t{}", if rat { "rat" } else { "int" }, w.map_or("-".into(), |x| x.to_string()));
                }
            }
        }
    }
}

/// The early stop of a bounded trial division, called directly. x²⁰ + 1 divided by x − 3 has quotient
/// coefficients 3^k; with the bound |lc h|·max_j B_j at m = 19 (N = ⌊√2⌋ + 1 = 2), the first 3^k past it ends the try.
#[cfg(test)]
mod early_stop {
    use super::*;
    use crate::check::{check_trace, V_WRONG};
    use crate::engine::DEFAULT_LIMITS;
    use crate::run::{answer_text, solve, Solved};
    use crate::trace::{trace_new, NO_VALUE};

    /// S₄ = the minimal polynomial of √2 + √3 + √5 + √7, through the public entry point.
    fn run_s4(lim: Limits) -> Solved {
        let mut a = arena_new();
        let terms: Vec<(u32, String)> = measure::sd_of(&[2, 3, 5, 7]).iter().enumerate().rev().filter(|x| *x.1 != 0).map(|(e, c)| (e as u32, c.to_string())).collect();
        let terms: Vec<(u32, &str)> = terms.iter().map(|(e, c)| (*e, c.as_str())).collect();
        let f = poly_of_text(&mut a, &terms);
        solve(OP_POLY_FACTOR, &value_text(&a, f), "", &lim)
    }

    fn poly_of_text(a: &mut Arena, terms: &[(u32, &str)]) -> u32 {
        let cs: Vec<u32> = terms.iter().map(|(_, t)| push_text(a, t).unwrap()).collect();
        let es: Vec<u32> = terms.iter().map(|(e, _)| *e).collect();
        push_poly(a, 1, &cs, &es)
    }

    #[test]
    fn x20_plus_1_by_x_minus_3_stops_at_the_bound() {
        let mut a = arena_new();
        let h = poly_of_text(&mut a, &[(20, "1"), (0, "1")]);
        let y = poly_of_text(&mut a, &[(1, "1"), (0, "-3")]);
        let mut t = trace_new();
        let mut cx = Cx { a: &mut a, t: &mut t, lim: Limits { max_digits: 100_000, max_steps: 1_000_000 } };
        let id = step(&mut cx, NA, crate::trace::K_CALL, [OP_POLY_EXQUO as u32, h, y], [NA, NA], 0).unwrap();
        let hd = int_dense(cx.a, h);
        let bound = coeff_bound(&hd, &h_norm(&hd), 19, None);
        assert!(try_exquo(&mut cx, h, y, id, Some((&bound, 19))).unwrap().is_none(), "x − 3 does not divide x²⁰ + 1");
        let stops: Vec<usize> = (0..cx.t.kind.len()).filter(|&i| cx.t.kind[i] == K_COEFF_BOUND).collect();
        assert_eq!(stops.len(), 1, "one stop row");
        let i = stops[0];
        let par = cx.t.parent[i] as usize;
        assert_eq!((cx.t.kind[par], cx.t.pos[i], cx.t.ins[i][0], cx.t.ins[i][1], cx.t.ins[i][2]), (K_POLY_DIV_STEP, 1, NA, 19, h));
        assert_eq!(cx.t.outs[i][0], cx.t.outs[par][0], "the stop row's coefficient is its division row's quotient coefficient");
        // the coefficient is 3^k, the first power of 3 past the bound; the previous step's is not past it
        let (_, c) = nat_of(cx.a, cx.t.outs[i][0]);
        let (_, b) = nat_of(cx.a, cx.t.outs[i][1]);
        assert_eq!(b, bound);
        assert_eq!(nat_cmp(&c, &bound), std::cmp::Ordering::Greater);
        assert_ne!(nat_cmp(&nat_divrem_small(&c, 3).0, &bound), std::cmp::Ordering::Greater);
        let divs = (0..cx.t.kind.len()).filter(|&j| cx.t.kind[j] == K_POLY_DIV_STEP).count();
        assert!(divs < 20, "stopped early ({divs} of 20 steps)");
        // without a bound the same division runs to its end and fails on the remainder
        let before = cx.t.kind.len();
        assert!(try_exquo(&mut cx, h, y, id, None).unwrap().is_none());
        assert_eq!((before..cx.t.kind.len()).filter(|&j| cx.t.kind[j] == K_POLY_DIV_STEP).count(), 20);
    }

    /// S₄ with the coefficient pre-test switched off on this thread (test only), so its false candidates reach the trial division.
    fn s4_without_pretest(lim: Limits) -> Solved {
        SKIP_COEFF_PRETEST.with(|c| c.set(true));
        let s = run_s4(lim);
        SKIP_COEFF_PRETEST.with(|c| c.set(false));
        s
    }

    #[test]
    fn b5_7_the_early_stop_fires_and_is_checked() {
        let s = s4_without_pretest(DEFAULT_LIMITS);
        assert_eq!(s.calls.status[0], ERR_NONE);
        let with = run_s4(DEFAULT_LIMITS);
        assert_eq!(answer_text(&s), answer_text(&with), "the answer does not depend on the pre-test");
        assert_ne!(check_trace(&s.arena, &s.trace, &s.calls), V_WRONG);
        let tr = &s.trace;
        let stops: Vec<usize> = (0..tr.kind.len()).filter(|&i| tr.kind[i] == K_COEFF_BOUND && tr.pos[i] == 1).collect();
        assert!(!stops.is_empty(), "no early stop fired with the pre-test off");
        assert!(!(0..tr.kind.len()).any(|i| tr.kind[i] == K_COEFF_BOUND && tr.pos[i] == 0), "no pre-test drop with the pre-test off");
        for &i in &stops {
            let div = tr.parent[i] as usize;
            let rec = tr.parent[div] as usize;
            assert_eq!((tr.kind[div], tr.kind[rec], tr.ins[rec][2]), (K_POLY_DIV_STEP, K_RECOMBINE, 2), "inside a failed subset");
            assert_eq!(tr.outs[i][0], tr.outs[div][0], "the division row's quotient coefficient");
            assert_eq!(tr.ins[i][0], NO_VALUE);
        }
        let i = stops[0];
        let wrong = |f: &dyn Fn(&mut Solved)| {
            let mut b = s4_without_pretest(DEFAULT_LIMITS);
            f(&mut b);
            check_trace(&b.arena, &b.trace, &b.calls)
        };
        // The four pos-0 tests, on the stop row
        assert_eq!(wrong(&|b| b.trace.outs[i][1] = b.trace.outs[i][0]), V_WRONG, "a bound not the checker's");
        assert_eq!(
            wrong(&|b| {
                let bound = b.trace.outs[i][1];
                b.trace.outs[i][0] = bound;
                let div = b.trace.parent[i] as usize;
                b.trace.outs[div][0] = bound;
            }),
            V_WRONG,
            "a coefficient equal to the bound is not past it"
        );
        assert_eq!(wrong(&|b| b.trace.ins[i][1] += 1), V_WRONG, "another m");
        assert_eq!(
            wrong(&|b| {
                let rec = b.trace.parent[b.trace.parent[i] as usize];
                b.trace.parent[i] = rec;
            }),
            V_WRONG,
            "the row moved under a non-division row"
        );
        // The links the rows add: the parent's quotient coefficient, ins[0], the subset's outcome
        assert_eq!(
            wrong(&|b| {
                let div = b.trace.parent[i] as usize;
                let other = (0..b.trace.kind.len()).find(|&j| b.trace.kind[j] == K_POLY_DIV_STEP && j != div).unwrap();
                b.trace.outs[div][0] = b.trace.outs[other][0];
            }),
            V_WRONG,
            "a coefficient that is not the parent's quotient"
        );
        assert_eq!(wrong(&|b| b.trace.ins[i][0] = 0), V_WRONG, "ins[0] not NO_VALUE");
        assert_eq!(
            wrong(&|b| {
                let rec = b.trace.parent[b.trace.parent[i] as usize] as usize;
                b.trace.ins[rec][2] = 3;
            }),
            V_WRONG,
            "a stop inside a subset marked accepted"
        );
    }

    /// The caps at which to cut S₄ without the pre-test: around every stop row, its division row and its subset row, or every row
    /// from the first subset on.
    fn cuts_judged_wrong(every: bool) -> (usize, Vec<u32>) {
        let full = s4_without_pretest(DEFAULT_LIMITS);
        let tr = &full.trace;
        let first = tr.kind.iter().position(|&k| k == K_RECOMBINE).unwrap();
        let mut caps: Vec<usize> = if every { (first..tr.kind.len()).collect() } else { Vec::new() };
        for i in (0..tr.kind.len()).filter(|&i| !every && tr.kind[i] == K_COEFF_BOUND) {
            let div = tr.parent[i] as usize;
            let rec = tr.parent[div] as usize;
            caps.extend([rec, rec + 1, div, div + 1, i, i + 1]);
        }
        caps.sort_unstable();
        caps.dedup();
        let wrong = caps.iter().map(|&c| c as u32).filter(|&c| {
            let s = s4_without_pretest(Limits { max_steps: c, ..DEFAULT_LIMITS });
            check_trace(&s.arena, &s.trace, &s.calls) == V_WRONG
        });
        (caps.len(), wrong.collect())
    }

    #[test]
    fn a_run_cut_at_an_early_stop_is_never_wrong() {
        let (n, wrong) = cuts_judged_wrong(false);
        assert!(n >= 48, "only {n} cuts");
        assert!(wrong.is_empty(), "{} of {n} cuts judged V_WRONG: {wrong:?}", wrong.len());
    }

    /// Every row from the first subset on (release: `-- --ignored --nocapture`).
    #[test]
    #[ignore]
    fn every_cut_with_early_stops() {
        let (n, wrong) = cuts_judged_wrong(true);
        println!("every_cut\tcuts {n}\tV_WRONG {}", wrong.len());
        assert!(wrong.is_empty(), "{wrong:?}");
    }
}
