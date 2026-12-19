//! The cut plan of how many pieces of length L fit one bar of
//! stock S with kerf k and end allowance t, how many bars B the count n needs, and the remainder,
//! offcut and cut count of each kind of bar, with the totals. `cut_plan` runs through the traced engine
//! (every arithmetic step is an `engine::call`); `plan_q` is the same plan in q128 alone; `check_plan_status`
//! recomputes it in q128 and asserts the plan's invariants as written. Lengths are arena
//! indices of exact mm.
//!
//! Why m = floor((S - t + k) / (L + k)): q pieces fit when qL + (q-1)k <= S - t. Dividing by L + k > 0
//! gives q <= (S - t + k) / (L + k), so the largest q is the floor. The kerf sits between pieces, so q
//! pieces take q - 1 cuts of kerf width in the length; the last piece may end at the bar's end.
//!
//! The checker never panics on user input. Its q128 operations are the checked forms; a value or a
//! product that does not fit i128 gives `Check::Unchecked`, which is a statement about the checker, not
//! about the plan. A keep/scrap rule that is not decided (`min_offcut` None) leaves its offcuts in
//! `undecided`, which is neither kept nor waste.

use std::cmp::Ordering;

use crate::engine::Limits;
use crate::q128::{self, Q};
use crate::tools::{ToolError, OP_ADD, OP_DIVMOD, OP_MUL, OP_RAT_ADD, OP_RAT_DIV, OP_RAT_MUL, OP_RAT_SUB, OP_SUB};
use crate::trace::{Calls, Trace, K_CUT_PLAN};
use crate::units::{call_tool, note, to_q};
use crate::value::{push_i128, rat_parts, sign_of, to_i128, Arena, KIND_RAT};

/// One cut command. Lengths are arena indices of exact mm; `count` is a plain integer (at least 1).
/// `min_offcut` None means the keep/scrap rule is not decided, so no offcut is ever kept.
#[derive(Clone, Debug)]
pub struct CutInput {
    pub piece: u32,
    pub count: u32,
    pub stock: u32,
    pub kerf: u32,
    pub end_allowance: u32,
    pub min_offcut: Option<u32>,
}

/// `bars` bars that each carry `pieces` pieces and get `cuts` cuts. The remainder and offcut are those
/// of one such bar.
#[derive(Clone, Debug)]
pub struct BarGroup {
    pub bars: u32,
    pub pieces: u32,
    pub cuts: u32,
    /// r of one such bar (arena index of exact mm).
    pub remainder: u32,
    /// r - k when r > k (arena index); an arena zero otherwise.
    pub offcut: u32,
    /// `offcut >= u` (kept) or scrap; None when there is no offcut or the minimum is not decided.
    pub offcut_kept: Option<bool>,
    /// 0 < r <= k: the last cut consumes the remainder, so there is no offcut and the loss is listed.
    pub last_cut_consumes_remainder: bool,
}

#[derive(Clone, Debug)]
pub struct CutPlan {
    /// m, the pieces per bar.
    pub per_bar: u32,
    /// B = ceil(n / m).
    pub bars: u32,
    /// One group, or two when the last bar is short (or when B = 1, one group of n pieces).
    pub groups: Vec<BarGroup>,
    pub total_cuts: u32,
    /// B x S (arena index).
    pub material: u32,
    /// n x L (arena index).
    pub in_pieces: u32,
    /// Sum of the kept offcuts over all bars (arena index); an arena zero when none are kept.
    pub kept: u32,
    /// Sum of all offcuts over all bars while `min_offcut` is None (arena index); an arena zero otherwise.
    /// Not waste: the keep/scrap rule is not decided, so the explanation says "not decided".
    pub undecided: u32,
    /// material - in_pieces - kept - undecided (arena index): the kerf losses and the scrapped offcuts.
    pub waste: u32,
    /// First and last engine call of this plan, for the explanation.
    pub call_first: u32,
    pub call_last: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanError {
    /// piece or stock <= 0; kerf, end allowance or min offcut < 0. Carries the input's name.
    NonPositive(&'static str),
    CountZero,
    /// S - t <= 0: the end allowance uses the whole bar. Decided before PieceTooLong.
    NoUsableStock,
    /// m = 0: the piece does not fit the stock after the end allowance.
    PieceTooLong,
    /// A tool refused a step (step cap, digit cap); the plan is not complete.
    Tool(ToolError),
}

/// The checker's verdict. `Unchecked` is not a failure: a value or an operation did not fit i128, so
/// q128 could not hold it, and the engine's exact plan stands unverified.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Check {
    Pass,
    Fail,
    Unchecked,
}

/// The plan in q128 alone: the plan that `check_plan` and the sweep compare with. Groups are
/// (bars, pieces per bar, cuts per bar, remainder, offcut, offcut_kept), as in `BarGroup`.
#[derive(Clone, Debug)]
pub struct QPlan {
    pub per_bar: i128,
    pub bars: i128,
    pub groups: Vec<(i128, i128, i128, Q, Q, Option<bool>)>,
    pub kept: Q,
    pub undecided: Q,
    pub waste: Q,
}

/// A q128 operation that does not fit i128: the checker's "unchecked".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Overflow;

type Tq<T> = Result<T, Overflow>;

fn qadd(a: Q, b: Q) -> Tq<Q> {
    q128::checked_add(a, b).ok_or(Overflow)
}

fn qsub(a: Q, b: Q) -> Tq<Q> {
    q128::checked_sub(a, b).ok_or(Overflow)
}

fn qmul(a: Q, b: Q) -> Tq<Q> {
    q128::checked_mul(a, b).ok_or(Overflow)
}

fn qdiv(a: Q, b: Q) -> Tq<Q> {
    q128::checked_div(a, b).ok_or(Overflow)
}

fn qcmp(a: Q, b: Q) -> Tq<Ordering> {
    q128::checked_cmp(a, b).ok_or(Overflow)
}

/// An arena value as Q; a value that does not fit i128 is `Overflow`.
fn arena_q(a: &Arena, v: u32) -> Tq<Q> {
    to_q(a, v).ok_or(Overflow)
}

/// Sign of an arena value. A rational row keeps its sign in the numerator; the row's own sign is 0.
fn sign_q(a: &Arena, v: u32) -> i8 {
    if a.kind[v as usize] == KIND_RAT {
        sign_of(a, rat_parts(a, v).0)
    } else {
        sign_of(a, v)
    }
}

/// An integer row as u32 (counts and per-bar figures); a value past u32 is refused as TooLarge.
fn small(a: &Arena, v: u32) -> Result<u32, PlanError> {
    to_i128(a, v).and_then(|x| u32::try_from(x).ok()).ok_or(PlanError::Tool(ToolError::TooLarge))
}

/// The tables one plan writes into.
struct Tx<'a> {
    a: &'a mut Arena,
    t: &'a mut Trace,
    c: &'a mut Calls,
    lim: &'a Limits,
}

impl Tx<'_> {
    /// One traced engine call; a refusal comes back as `PlanError::Tool`.
    fn op(&mut self, op: u16, x: u32, y: u32) -> Result<u32, PlanError> {
        call_tool(self.a, self.t, self.c, op, x, y, self.lim).map_err(PlanError::Tool)
    }

    /// Sign of x - y: the comparison rule of the traced path is RAT_SUB, then the sign.
    fn cmp_sign(&mut self, x: u32, y: u32) -> Result<i8, PlanError> {
        let d = self.op(OP_RAT_SUB, x, y)?;
        Ok(sign_q(self.a, d))
    }
}

/// Writes one K_CUT_PLAN header, then computes the plan through `engine::call`:
/// X = S - t + k and Y = L + k (RAT_SUB, RAT_ADD), Qt = X / Y (RAT_DIV), m = floor(Qt) (DIVMOD on the
/// rational's numerator and denominator). B = ceil(n / m) by DIVMOD(n + m - 1, m). Per group,
/// r = S - t - qL - (q-1)k (RAT_MUL, RAT_SUB); r is compared with 0 and with k by RAT_SUB and the sign.
/// S - t <= 0 returns NoUsableStock and m = 0 returns PieceTooLong, both after the steps already recorded.
/// The header's count is an arena integer, so every header slot is an arena index.
pub fn cut_plan(a: &mut Arena, t: &mut Trace, c: &mut Calls, input: &CutInput, lim: &Limits) -> Result<CutPlan, PlanError> {
    if sign_q(a, input.piece) <= 0 {
        return Err(PlanError::NonPositive("piece"));
    }
    if sign_q(a, input.stock) <= 0 {
        return Err(PlanError::NonPositive("stock"));
    }
    if sign_q(a, input.kerf) < 0 {
        return Err(PlanError::NonPositive("kerf"));
    }
    if sign_q(a, input.end_allowance) < 0 {
        return Err(PlanError::NonPositive("end_allowance"));
    }
    if let Some(u) = input.min_offcut {
        if sign_q(a, u) < 0 {
            return Err(PlanError::NonPositive("min_offcut"));
        }
    }
    if input.count == 0 {
        return Err(PlanError::CountZero);
    }

    let call_first = c.opcode.len() as u32;
    let n = push_i128(a, input.count as i128);
    note(t, lim, K_CUT_PLAN, [n, input.piece, input.stock], [input.kerf, input.end_allowance]).map_err(PlanError::Tool)?;
    let zero = push_i128(a, 0);
    let one = push_i128(a, 1);
    let mut x = Tx { a, t, c, lim };
    let (piece, stock, kerf, end) = (input.piece, input.stock, input.kerf, input.end_allowance);

    let avail = x.op(OP_RAT_SUB, stock, end)?; // S - t
    if sign_q(x.a, avail) <= 0 {
        return Err(PlanError::NoUsableStock);
    }
    let top = x.op(OP_RAT_ADD, avail, kerf)?; // S - t + k
    let bottom = x.op(OP_RAT_ADD, piece, kerf)?; // L + k
    let qt = x.op(OP_RAT_DIV, top, bottom)?; // (S - t + k) / (L + k)
    let (qn, qd) = rat_parts(x.a, qt);
    let m = x.op(OP_DIVMOD, qn, qd)?; // floor: Euclidean division with a positive divisor
    if sign_of(x.a, m) <= 0 {
        return Err(PlanError::PieceTooLong);
    }
    let per_bar = small(x.a, m)?;

    let np = x.op(OP_ADD, n, m)?; // n + m
    let nm = x.op(OP_SUB, np, one)?; // n + m - 1
    let bars_v = x.op(OP_DIVMOD, nm, m)?; // B = ceil(n / m)
    let bm1 = x.op(OP_SUB, bars_v, one)?; // B - 1
    let full = x.op(OP_MUL, bm1, m)?; // (B - 1) m
    let last = x.op(OP_SUB, n, full)?; // n - (B - 1) m

    // (bars, pieces per bar) of each group, as arena values
    let shape: Vec<(u32, u32)> = if x.cmp_sign(bars_v, one)? == 0 {
        vec![(one, last)]
    } else if x.cmp_sign(last, m)? == 0 {
        vec![(bars_v, m)]
    } else {
        vec![(bm1, m), (one, last)]
    };

    let mut total = zero;
    let mut kept = zero;
    let mut undecided = zero;
    let mut groups = Vec::with_capacity(shape.len());
    for (gb, gp) in shape {
        let gp1 = x.op(OP_SUB, gp, one)?; // q - 1
        let gpl = x.op(OP_RAT_MUL, gp, piece)?; // q L
        let gp1k = x.op(OP_RAT_MUL, gp1, kerf)?; // (q - 1) k
        let r1 = x.op(OP_RAT_SUB, avail, gpl)?; // S - t - q L
        let r = x.op(OP_RAT_SUB, r1, gp1k)?; // r
        let (cuts, offcut, consumes, flag) = if x.cmp_sign(r, zero)? == 0 {
            (gp1, zero, false, None)
        } else {
            let d = x.op(OP_RAT_SUB, r, kerf)?; // r - k
            if sign_q(x.a, d) <= 0 {
                (gp, zero, true, None)
            } else {
                let flag = match input.min_offcut {
                    Some(u) => Some(x.cmp_sign(d, u)? >= 0),
                    None => None,
                };
                (gp, d, false, flag)
            }
        };
        if flag == Some(true) {
            let term = x.op(OP_RAT_MUL, gb, offcut)?; // bars x offcut
            kept = x.op(OP_RAT_ADD, kept, term)?;
        } else if input.min_offcut.is_none() && sign_q(x.a, offcut) > 0 {
            let term = x.op(OP_RAT_MUL, gb, offcut)?; // bars x offcut, the keep/scrap rule not yet decided
            undecided = x.op(OP_RAT_ADD, undecided, term)?;
        }
        let gc = x.op(OP_MUL, gb, cuts)?; // bars x cuts
        total = x.op(OP_ADD, total, gc)?;
        groups.push(BarGroup {
            bars: small(x.a, gb)?,
            pieces: small(x.a, gp)?,
            cuts: small(x.a, cuts)?,
            remainder: r,
            offcut,
            offcut_kept: flag,
            last_cut_consumes_remainder: consumes,
        });
    }

    let material = x.op(OP_RAT_MUL, bars_v, stock)?; // B S
    let in_pieces = x.op(OP_RAT_MUL, n, piece)?; // n L
    let loss = x.op(OP_RAT_SUB, material, in_pieces)?;
    let after_kept = x.op(OP_RAT_SUB, loss, kept)?;
    let waste = x.op(OP_RAT_SUB, after_kept, undecided)?;
    let call_last = x.c.opcode.len() as u32 - 1;

    Ok(CutPlan {
        per_bar,
        bars: small(x.a, bars_v)?,
        groups,
        total_cuts: small(x.a, total)?,
        material,
        in_pieces,
        kept,
        undecided,
        waste,
        call_first,
        call_last,
    })
}

/// The same plan in q128 alone (no engine, no trace). None when m = 0 (the piece does not fit), when
/// count < 1, when L or S is not positive, when k, t or u is negative, when S - t <= 0, and when a value
/// does not fit i128 (the checker reports that as `Check::Unchecked`).
pub fn plan_q(piece: Q, count: i128, stock: Q, kerf: Q, end_allowance: Q, min_offcut: Option<Q>) -> Option<QPlan> {
    plan_try(piece, count, stock, kerf, end_allowance, min_offcut).ok().flatten()
}

/// `plan_q` with the overflow kept apart: Err when an operation does not fit i128, Ok(None) when there is no
/// plan (a sign or count guard, S - t <= 0, or m = 0).
fn plan_try(piece: Q, count: i128, stock: Q, kerf: Q, end: Q, min_offcut: Option<Q>) -> Tq<Option<QPlan>> {
    if count < 1 || piece.num <= 0 || stock.num <= 0 || kerf.num < 0 || end.num < 0 {
        return Ok(None);
    }
    if matches!(min_offcut, Some(u) if u.num < 0) {
        return Ok(None);
    }
    let avail = qsub(stock, end)?;
    if avail.num <= 0 {
        return Ok(None);
    }
    let ratio = qdiv(qadd(avail, kerf)?, qadd(piece, kerf)?)?;
    let per_bar = q128::floor(ratio);
    if per_bar < 1 {
        return Ok(None);
    }
    let bars = q128::ceil_div(count, per_bar);
    // bars >= 2 only when per_bar < count, so (bars - 1) x per_bar < count and nothing here overflows
    let last = count - (bars - 1) * per_bar;
    let shape: Vec<(i128, i128)> = if bars == 1 {
        vec![(1, count)]
    } else if last == per_bar {
        vec![(bars, per_bar)]
    } else {
        vec![(bars - 1, per_bar), (1, last)]
    };
    let mut kept = q128::qi(0);
    let mut undecided = q128::qi(0);
    let mut groups = Vec::with_capacity(shape.len());
    for (gb, gp) in shape {
        let r = qsub(qsub(avail, qmul(q128::qi(gp), piece)?)?, qmul(q128::qi(gp - 1), kerf)?)?;
        let (cuts, offcut) = if r.num == 0 {
            (gp - 1, q128::qi(0))
        } else if qcmp(r, kerf)? != Ordering::Greater {
            (gp, q128::qi(0))
        } else {
            (gp, qsub(r, kerf)?)
        };
        let flag = match min_offcut {
            Some(u) if offcut.num != 0 => Some(qcmp(offcut, u)? != Ordering::Less),
            _ => None,
        };
        let term = qmul(q128::qi(gb), offcut)?;
        if flag == Some(true) {
            kept = qadd(kept, term)?;
        }
        if min_offcut.is_none() {
            undecided = qadd(undecided, term)?;
        }
        groups.push((gb, gp, cuts, r, offcut, flag));
    }
    let material = qmul(q128::qi(bars), stock)?;
    let in_pieces = qmul(q128::qi(count), piece)?;
    let waste = qsub(qsub(qsub(material, in_pieces)?, kept)?, undecided)?;
    Ok(Some(QPlan { per_bar, bars, groups, kept, undecided, waste }))
}

/// The plan's inputs as the checker reads them, in q128.
struct Vals {
    l: Q,
    n: i128,
    s: Q,
    k: Q,
    t: Q,
    u: Option<Q>,
}

/// The checks of the plan as written, against the q128 plan of the same inputs. Ok(false) when a
/// check fails; Err(Overflow) when a value or an operation does not fit i128.
/// qL + (q-1)k <= S - t for every group; (m+1)L + mk > S - t; pieces summed over bars = n; every length
/// non-negative; offcut_kept = Some(offcut >= u) when u is given and there is an offcut, else None; the
/// counts, offcuts, kept, undecided and waste equal the recomputed values.
fn verify(a: &Arena, plan: &CutPlan, v: &Vals) -> Tq<bool> {
    let Some(qp) = plan_try(v.l, v.n, v.s, v.k, v.t, v.u)? else {
        return Ok(false);
    };
    let m = qp.per_bar;
    let avail = qsub(v.s, v.t)?;
    let over = qadd(qmul(q128::qi(m.checked_add(1).ok_or(Overflow)?), v.l)?, qmul(q128::qi(m), v.k)?)?;
    if qcmp(over, avail)? != Ordering::Greater {
        return Ok(false);
    }
    if plan.per_bar as i128 != m || plan.bars as i128 != qp.bars || plan.groups.len() != qp.groups.len() {
        return Ok(false);
    }

    let mut kept = q128::qi(0);
    let mut undecided = q128::qi(0);
    let (mut pieces, mut cuts) = (0i128, 0i128);
    for (g, e) in plan.groups.iter().zip(qp.groups.iter()) {
        let (gb, gp, gc, r, off, _) = *e;
        let (rr, oo) = (arena_q(a, g.remainder)?, arena_q(a, g.offcut)?);
        if (g.bars as i128, g.pieces as i128, g.cuts as i128) != (gb, gp, gc) || rr != r || oo != off {
            return Ok(false);
        }
        let need = qadd(qmul(q128::qi(gp), v.l)?, qmul(q128::qi(gp - 1), v.k)?)?;
        if qcmp(need, avail)? == Ordering::Greater || rr.num < 0 || oo.num < 0 {
            return Ok(false);
        }
        let want = match v.u {
            Some(uu) if oo.num > 0 => Some(qcmp(oo, uu)? != Ordering::Less),
            _ => None,
        };
        if g.offcut_kept != want {
            return Ok(false);
        }
        let consumes = rr.num > 0 && qcmp(rr, v.k)? != Ordering::Greater;
        if g.last_cut_consumes_remainder != consumes {
            return Ok(false);
        }
        let term = qmul(q128::qi(gb), oo)?;
        if want == Some(true) {
            kept = qadd(kept, term)?;
        }
        if v.u.is_none() {
            undecided = qadd(undecided, term)?;
        }
        // bars and pieces are at most n (a u32), so these products fit i128
        pieces += gb * gp;
        cuts += gb * gc;
    }
    if pieces != v.n || cuts != plan.total_cuts as i128 {
        return Ok(false);
    }

    let material = qmul(q128::qi(qp.bars), v.s)?;
    let in_pieces = qmul(q128::qi(v.n), v.l)?;
    let waste = qsub(qsub(qsub(material, in_pieces)?, kept)?, undecided)?;
    Ok(arena_q(a, plan.material)? == material
        && arena_q(a, plan.in_pieces)? == in_pieces
        && arena_q(a, plan.kept)? == kept
        && arena_q(a, plan.undecided)? == undecided
        && arena_q(a, plan.waste)? == waste)
}

/// Independent check (q128 only, never the engine), as `Check`: Pass when every invariant holds on
/// the plan as written (see `verify`); Fail when one does not or an input is outside its sign rule; Unchecked
/// when an input or an operation does not fit i128. Never panics on the plan's or the input's values.
pub fn check_plan_status(a: &Arena, input: &CutInput, plan: &CutPlan) -> Check {
    let (Some(l), Some(s), Some(k), Some(t)) = (
        to_q(a, input.piece),
        to_q(a, input.stock),
        to_q(a, input.kerf),
        to_q(a, input.end_allowance),
    ) else {
        return Check::Unchecked;
    };
    let u = match input.min_offcut {
        Some(v) => match to_q(a, v) {
            Some(x) => Some(x),
            None => return Check::Unchecked,
        },
        None => None,
    };
    if input.count == 0 {
        return Check::Fail;
    }
    let vals = Vals { l, n: input.count as i128, s, k, t, u };
    match verify(a, plan, &vals) {
        Ok(true) => Check::Pass,
        Ok(false) => Check::Fail,
        Err(Overflow) => Check::Unchecked,
    }
}

/// `check_plan_status` is `Pass`: true when every invariant holds, false otherwise (including Unchecked).
pub fn check_plan(a: &Arena, input: &CutInput, plan: &CutPlan) -> bool {
    check_plan_status(a, input, plan) == Check::Pass
}
