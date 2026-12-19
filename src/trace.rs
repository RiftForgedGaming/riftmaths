//! The trace: one append-only row per step, struct-of-arrays, plus the calls table.
//! A call is itself a `K_CALL` step; the steps it made (including nested calls) have it as parent.
//! The trace ID is the SHA-256 of the canonical text serialisation; replay = run again, compare IDs.
//!
//! Step kinds, with what `ins`, `outs` and `pos` hold ("v" = arena index, "n" = small integer,
//! sign codes: 0 zero, 1 positive, 2 negative):
//!
//! | kind | ins | outs | pos |
//! |---|---|---|---|
//! | CALL | n opcode, v arg0, v arg1 | v result (or none), v aux0 (DIVMOD r, GCD a/g) | - |
//! | ERROR | n error code | - | - |
//! | CONST | n value | v value | - |
//! | ABS | v x | v abs(x) | - |
//! | NEGATE | v x | v -x | - |
//! | APPLY_SIGN | v size, n sign code | v result | - |
//! | COMPARE | v x, v y (sizes compared) | n 0 smaller, 1 equal, 2 larger | - |
//! | SIGN_RULE | n sign a, n sign b (after negation), n rule + 16 if b was negated | - | - |
//! | COL_ADD | n a_i, n b_i, n carry in | n digit, n carry out | column |
//! | FINAL_CARRY | n carry | n digit | column |
//! | COL_SUB | n a_i, n b_i, n borrow in | n digit, n borrow out | column |
//! | MUL_SIGN | n sign a, n sign b | n sign of product | - |
//! | ZERO_FACTOR | - | v zero | - |
//! | DIGIT_MUL | n a_i, n b_j, n carry in | n digit, n carry out | column i + j |
//! | SKIP_ROW | n place j | - | - |
//! | SHIFT_ROW | n place j, n digit b_j | v row (shifted by j places) | - |
//! | BRING_DOWN | n digit | v current | digit position |
//! | TRIAL_QUOTIENT | v current, n q, v divisor size | - | digit position |
//! | QUOT_REM | v quotient of sizes, v remainder of sizes | - | - |
//! | EUCLID_FIX | n sign a, n sign b, n rule | - | - |
//! | DIVMOD_RESULT | v a, v q, v b | v r | - |
//! | EUCLID_STEP | v r0, v r1 | v q, v r2 | - |
//! | BEZOUT | v s, v t, v g | v a/g, v b/g | - |
//! | GCD_ZERO | - | v zero | - |
//! | PROMOTE | v integer | v rational n/1 | - |
//! | MAKE_RAT | v numerator, v denominator | v rational | - |
//! | POW_TRIVIAL | n rule | v result | - |
//! | POW_BIT | n bit, n bit index | v accumulator | - |
//! | UNIT | v value, v factor, n unit | v result, - | - |
//! | CUT_PLAN | v count, v piece, v stock | v kerf, v end allowance | - |
//! | ROW_SWAP | n row a, n row b | - | - |
//! | PIVOT | n row, n column | v pivot, v previous pivot | - |
//! | BAREISS_UPDATE | v numerator, v divisor (previous pivot), v pivot | v new entry | row * 256 + column |
//! | RREF_SCALE | n row (or null-space column), v factor, n mode (0 clear denominators, 1 read a row, 2 null-space column) | - | - |

use crate::sha256::{sha256, sha256_hex};
use crate::value::{int_text, list_items, mat_cells, poly_coefs, poly_exps, Arena, KIND_EXPR, KIND_INT, KIND_LIST, KIND_MAT, KIND_POLY, KIND_RAT};

pub const NO_PARENT: u32 = u32::MAX;
pub const NO_VALUE: u32 = u32::MAX;

pub const K_CALL: u16 = 0;
pub const K_ERROR: u16 = 1;
pub const K_CONST: u16 = 2;
pub const K_ABS: u16 = 3;
pub const K_NEGATE: u16 = 4;
pub const K_APPLY_SIGN: u16 = 5;
pub const K_COMPARE: u16 = 6;
pub const K_SIGN_RULE: u16 = 7;
pub const K_COL_ADD: u16 = 8;
pub const K_FINAL_CARRY: u16 = 9;
pub const K_COL_SUB: u16 = 10;
pub const K_MUL_SIGN: u16 = 11;
pub const K_ZERO_FACTOR: u16 = 12;
pub const K_DIGIT_MUL: u16 = 13;
pub const K_SKIP_ROW: u16 = 14;
pub const K_SHIFT_ROW: u16 = 15;
pub const K_BRING_DOWN: u16 = 16;
pub const K_TRIAL_QUOTIENT: u16 = 17;
pub const K_QUOT_REM: u16 = 18;
pub const K_EUCLID_FIX: u16 = 19;
pub const K_DIVMOD_RESULT: u16 = 20;
pub const K_EUCLID_STEP: u16 = 21;
pub const K_BEZOUT: u16 = 22;
pub const K_GCD_ZERO: u16 = 23;
pub const K_PROMOTE: u16 = 24;
pub const K_MAKE_RAT: u16 = 25;
pub const K_POW_TRIVIAL: u16 = 26;
pub const K_POW_BIT: u16 = 27;
/// `EVAL_EXPR`: the expression resolved to postfix order by the shunting-yard. `ins` holds
/// the expression index and the node count; the order itself is recoverable from the table, which
/// is what keeps a step row fixed-width.
pub const K_PARSE: u16 = 28;
/// `EVAL_EXPR`: one per operator, in postfix order, each the **parent** of its own traced call, so
/// the sub-calls nest under the operator that asked for them, as the trace format requires.
pub const K_APPLY: u16 = 29;
/// Unit conversion (`units`): one per unit conversion, ins [value, factor, unit], outs [result, none]. The
/// RAT_MUL (LEN_TO_MM) or RAT_DIV (MM_TO_UNIT) call that makes the result is recorded beside it.
pub const K_UNIT: u16 = 30;
/// The header of one cut plan, ins [count, piece, stock], outs [kerf, end
/// allowance]. Every slot is an arena index (the count is an arena integer). The plan's arithmetic follows as engine calls.
pub const K_CUT_PLAN: u16 = 31;
/// elimination (`matrix`). Rows and columns in `ins` and `pos` are 0-based small integers.
/// Two rows of the working matrix exchange places because the pivot column has a 0 where the pivot
/// must be: ins [row a, row b]. A sign flip of the determinant.
pub const K_ROW_SWAP: u16 = 32;
/// One entry of a fraction-free (Bareiss) elimination step: new = (pivot x entry - factor x pivot-row
/// entry) / previous pivot. ins [numerator, divisor (the previous pivot), pivot], outs [new entry], pos
/// row * 256 + column. The arithmetic is traced as MUL, SUB and DIVMOD calls with this row as parent,
/// every one an integer opcode, and the DIVMOD's remainder is 0 (Bareiss's theorem; the engine checks
/// it and refuses with `BadArg` if it ever is not). A division by 1 is not traced.
pub const K_BAREISS_UPDATE: u16 = 33;
/// The pivot of one elimination step: ins [row, column], outs [pivot value, previous pivot value]
/// (the previous pivot is 1 for the first step).
pub const K_PIVOT: u16 = 34;
/// Scaling of a whole row of a working matrix, the arithmetic traced as calls with this row as parent.
/// ins [row (or null-space column), factor, mode]: mode 0 multiplies a rational row by the lcm of its
/// denominators so every entry is an integer; mode 1 divides a pivot row by the last pivot, the one
/// reduction of the answer (RAT_REDUCE per entry); mode 2 does the same for one null-space column.
pub const K_RREF_SCALE: u16 = 35;
/// long division (`poly`), one per quotient term: ins [the remainder's degree (a raw number, not an arena
/// index), the remainder's leading coefficient, the divisor's leading coefficient], outs [the quotient term's
/// coefficient, none]. The term's multiply-and-subtract follows as traced calls with this row as parent; the leading
/// term, which cancels by construction, is not traced.
pub const K_POLY_DIV_STEP: u16 = 36;

/// pseudo-division (`POLY_PREM`, Knuth's Algorithm R), one per quotient position k from deg f − deg g down to 0:
/// ins [n + k (a raw degree), the remainder's coefficient at that degree (`NO_VALUE` when it is 0), lc(g)], outs [the
/// quotient coefficient q_k (`NO_VALUE` when 0), none]. The scaling of the remainder by lc(g) and the subtraction follow
/// as traced calls with this row as parent. Every position is scaled, even when its coefficient is 0, so the identity
/// holds with the full δ.
pub const K_PREM_STEP: u16 = 37;
/// One step of `POLY_GCD`'s subresultant PRS: ins (deg A, deg B, δ), outs (β, the new ψ), pos the step index
/// (1-based; 0 is the row that records a swap of the arguments).
pub const K_SUBRES_STEP: u16 = 38;
/// `POLY_RATROOTS` strips x^k structurally: ins (k, raw), outs none.
pub const K_ZERO_ROOT: u16 = 39;
/// One rational-root candidate of `POLY_RATROOTS`: ins (p, q, none) as arena values (p signed, q > 0,
/// gcd 1), outs (the multiplicity found, a raw number; none). pos says what decided it: 0 tried by synthetic division (its
/// `K_POLY_DIV_STEP` rows and `DIVMOD` children follow under this row; a try ends at a nonzero `DIVMOD` remainder or a
/// nonzero final remainder, with no `K_ERROR` row), 1 dropped by the Cauchy filter, 2 dropped by the g(±1) pre-test.
pub const K_ROOT_CANDIDATE: u16 = 40;
/// One iteration of `POLY_SQFREE`'s Yun loop: ins (i, deg c_i, deg d_i), raw numbers, with `NO_VALUE`
/// for deg d_i when d_i is the zero polynomial; outs (a_i, none); pos i.
pub const K_YUN_STEP: u16 = 41;
/// One prime visited by `POLY_FACTOR`: ins (p, r or `NO_VALUE`, n), raw numbers; outs none. pos: 0 a bad
/// prime (p | lc, or h not square-free mod p), 1 a good prime counted (r its factor count, by Berlekamp's rank), 2 the chosen
/// prime, 3 the early exit (r = 1 proves h irreducible), 4 a square-free shortcut test (r = 1 square-free mod p, 0 not). A claim
/// row, not a checked step: `check_trace` skips it. Its mod-p work is under it as `K_MODP_POLY` rows.
pub const K_FACTOR_PRIME: u16 = 42;
/// One linear Hensel lifting step: ins
/// (p, the power k reached, the factor count r). No values are traced; the result is checked exactly. `check_trace` skips it.
pub const K_HENSEL_STEP: u16 = 43;
/// One recombination subset: ins (s, T's rank among the size-s subsets of the remaining factors, the outcome: 1 dropped
/// by the constant-term test, 2 trial-divided over Z and failed, 3 accepted, 4 dropped by the coefficient bound, its
/// `K_COEFF_BOUND` row under it, which `check_trace` requires); outs (pp(G) when divided, and h, the polynomial being
/// factored at that subset). The work mod p^k is coarse; every trial division over Z is traced
/// under it. `check_trace` ties the rows' h in order (`recombine_chain`).
pub const K_RECOMBINE: u16 = 44;
/// One mod-p micro-operation (the factoring mod a prime, traced row by row): ins (x, y,
/// acc), outs (the result, none), all raw numbers below p, where p is the parent `K_MODP_POLY` row's ins[0]. pos: 0 acc + x·y,
/// 1 acc − x·y, 2 the inverse of x (y and acc unused; checked by x·result ≡ 1, as `DIGIT_MUL` is checked by its product).
/// `check_trace` checks each exactly mod p. A product with a zero factor is not traced (a structural zero).
pub const K_MODP_STEP: u16 = 45;
/// One polynomial-level step mod p: ins (p, the step's kind, its index), raw; its `K_MODP_STEP` rows (and, for kind
/// 0, its traced `DIVMOD` reductions) are its children. Kinds: 0 the coefficients reduced mod p, 1 the derivative, 2 a remainder,
/// 3 a gcd, 4 a product mod h, 5 x^p mod h, 6 a row of Berlekamp's Q, 7 one elimination step of Q − I.
pub const K_MODP_POLY: u16 = 46;
/// A recombination candidate dropped, or a trial division stopped, by Mignotte's coefficient bound.
/// Ins (j or `NO_VALUE`, m, h), j and m raw, h the polynomial being factored at that point; outs (the coefficient, the
/// bound |lc h|·B), both integers. B_j = C(m − 1, j)·N + C(m − 1, j − 1)·|lc h|, N = ⌊√Σ hᵢ²⌋ + 1 (Cohen, Theorem 3.5.1).
/// pos 0: coefficient j of the candidate lc·∏u mod p^k (symmetric) of degree m exceeds |lc h|·B_j, under a `K_RECOMBINE` row of
/// outcome 4. pos 1: a quotient coefficient of the trial division exceeds |lc h|·max_j B_j at m = n − deg of the divisor, under
/// the `K_POLY_DIV_STEP` row that produced it (the division fails there), inside an outcome-2 subset. `check_trace` recomputes the bound from h and checks |coefficient| > bound, and that h is its subset row's h (outs[1], itself tied to the input by the
/// recombination chain). Pos 1 is fully tied: its coefficient is the division row's quotient coefficient and m = deg h − deg pp(G).
/// Pos 0 is not: the coefficient g_j and the degree m are coarse work, checked only for m ≤ deg h / 2;
/// a forged m with its bound recomputed, or an inflated g_j, passes.
pub const K_COEFF_BOUND: u16 = 47;
/// `POLY_REALROOTS`: one row per term of the signed sequence. pos 0: ins none, outs (S₀, S₁). pos i ≥ 1: ins (the
/// degree gap d, σ as `SIGN_RULE` signs are, 0 unfinished / 1 a term / 2 a zero remainder, which ends the sequence), outs (S_{i+1}, β > 0),
/// with β·S_{i+1} = −σ·prem(S_{i−1}, S_i). `check_trace` checks every row of kinds 48-54 but 53 by its own arithmetic.
pub const K_STURM_SEQ: u16 = 48;
/// V at a point: ins (x), outs (the number of sign changes, zeros dropped, raw). pos 1: x is a root of f (one sign row, outs none).
pub const K_STURM_VAR: u16 = 49;
/// The sign of one term at a point, under its `K_STURM_VAR` row: ins (x, i raw, S_i), outs (0 zero, 1 plus, 2 minus).
pub const K_STURM_SIGN: u16 = 50;
/// One interval: ins (a, b, V(a) − V(b) raw), outs (the split point, none). pos 0 unfinished, 1 empty, 2 isolated, 3 split.
pub const K_ROOT_INTERVAL: u16 = 51;
/// The starts: ins (p), outs (l, h) raw: every nonzero root of p has 10^−l < |x| < 10^h, from p's digit counts.
pub const K_ROOT_BOUND: u16 = 52;
/// One Newton step on p′: ins (x₀, p′ and p″ there with their powers of ten cleared), outs (the rounded point's numerator, its decimals
/// raw). It only proposes split points, so `check_trace` skips it; the arithmetic under it is checked as calls.
pub const K_NEWTON_POINT: u16 = 53;
/// One point tried as an interval's split: ins (x, the rule raw: 1 the second point of an attempt, 2 a power of ten, 3 the first point
/// of an attempt, 4 near the middle), outs (0 unfinished, 1 taken, 2 a root of f, rejected). Its `K_STURM_VAR` row is under it.
/// A point taken strictly inside the interval that is not a root is a right split, so the rule is not recomputed.
pub const K_SPLIT_POINT: u16 = 54;
/// One step of Faddeev-LeVerrier in `MAT_CHARPOLY`. pos 0: ins (A, D), outs (B = D·A, N₁ = I). pos k: ins (M = B·N, its
/// trace, N), outs (c, the next N).
pub const K_CHAR_STEP: u16 = 55;
/// A linear factor's root, in `MAT_EIGVALS`: ins (the factor), outs (the eigenvalue).
pub const K_EIGENVALUE: u16 = 56;
/// `MAT_EIGVECS`: ins (A, λ), outs (A − λI).
pub const K_SHIFT: u16 = 57;
/// One rule of `DERIV`: ins (f, the letter, what f is, as in `calc.rs`), outs (f's derivative).
pub const K_DERIVED: u16 = 58;

/// SIGN_RULE rules (low 4 bits; +16 when the second operand was negated, i.e. SUB).
pub const RULE_B_ZERO: u32 = 0;
pub const RULE_A_ZERO: u32 = 1;
pub const RULE_SAME_SIGN: u32 = 2;
pub const RULE_DIFFERENT_SIGN: u32 = 3;
pub const RULE_NEGATED_B: u32 = 16;

/// EUCLID_FIX rules: how the sizes' quotient q0 and remainder r0 become Euclidean q, r.
pub const FIX_KEEP: u32 = 0; // a >= 0, b > 0: q = q0, r = r0
pub const FIX_NEGATE_Q: u32 = 1; // a >= 0, b < 0: q = -q0, r = r0
pub const FIX_EXACT_NEGATIVE: u32 = 2; // a < 0, r0 = 0: q = -sign(b) q0, r = 0
pub const FIX_STEP_UP: u32 = 3; // a < 0, r0 != 0: q = -sign(b) (q0 + 1), r = |b| - r0

/// POW_TRIVIAL rules.
pub const POW_EXP_ZERO: u32 = 0;
pub const POW_BASE_ZERO: u32 = 1;
pub const POW_BASE_ONE: u32 = 2;

/// The step table.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    pub parent: Vec<u32>,
    pub kind: Vec<u16>,
    pub ins: Vec<[u32; 3]>,
    pub outs: Vec<[u32; 2]>,
    pub pos: Vec<u32>,
}

/// The calls table: one row per top-level tool call.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Calls {
    pub opcode: Vec<u16>,
    pub args: Vec<[u32; 3]>,
    pub result: Vec<u32>,
    /// DIVMOD: [r, -, -, -]; GCD: [a/g, b/g, s, t] with s a + t b = g; RREF: [rank, -, -, -];
    /// MAT_SOLVE: [outcome code, null-space basis (outcome "infinite" only), -, -]; otherwise unused.
    pub aux: Vec<[u32; 4]>,
    pub status: Vec<u8>,
    pub first_step: Vec<u32>,
    pub step_count: Vec<u32>,
}

pub fn trace_new() -> Trace {
    Trace::default()
}

pub fn calls_new() -> Calls {
    Calls::default()
}

fn field(s: &mut String, x: u32) {
    s.push(' ');
    if x == u32::MAX {
        s.push('-');
    } else {
        s.push_str(&x.to_string());
    }
}

/// Canonical text: fixed field order, decimal integers, "-" for none, `\n` line ends, every value
/// printed in full.
pub fn serialise(a: &Arena, t: &Trace, c: &Calls) -> Vec<u8> {
    let mut s = String::from("riftmaths trace v1\n");
    s.push_str(&format!("values {}\n", a.kind.len()));
    for v in 0..a.kind.len() as u32 {
        if a.kind[v as usize] == KIND_MAT {
            s.push_str(&format!("v {v} mat"));
            field(&mut s, a.num[v as usize]);
            field(&mut s, a.den[v as usize]);
            for &x in mat_cells(a, v) {
                field(&mut s, x);
            }
        } else if a.kind[v as usize] == KIND_POLY {
            // The exponents are part of the value, so they are part of the hash
            s.push_str(&format!("v {v} poly"));
            field(&mut s, a.num[v as usize]);
            field(&mut s, a.len[v as usize]);
            for &x in poly_coefs(a, v) {
                field(&mut s, x);
            }
            for &e in poly_exps(a, v) {
                field(&mut s, e);
            }
        } else if a.kind[v as usize] == KIND_LIST {
        // The element count, then the element indices
            s.push_str(&format!("v {v} list"));
            field(&mut s, a.len[v as usize]);
            for &x in list_items(a, v) {
                field(&mut s, x);
            }
        } else if a.kind[v as usize] == KIND_EXPR {
            s.push_str(&format!("v {v} expr"));
            field(&mut s, a.num[v as usize]);
            field(&mut s, a.den[v as usize]);
            for &x in crate::calc::expr_parts(a, v) {
                field(&mut s, x);
            }
        } else if a.kind[v as usize] == KIND_RAT {
            s.push_str(&format!("v {v} rat"));
            field(&mut s, a.num[v as usize]);
            field(&mut s, a.den[v as usize]);
        } else if a.kind[v as usize] == KIND_INT {
            s.push_str(&format!("v {v} int {}", int_text(a, v)));
        } else {
            panic!("serialise: value {v} has unknown kind {}", a.kind[v as usize]);
        }
        s.push('\n');
    }
    s.push_str(&format!("steps {}\n", t.kind.len()));
    for i in 0..t.kind.len() {
        s.push_str(&format!("s {i}"));
        field(&mut s, t.parent[i]);
        field(&mut s, t.kind[i] as u32);
        for &x in &t.ins[i] {
            field(&mut s, x);
        }
        for &x in &t.outs[i] {
            field(&mut s, x);
        }
        field(&mut s, t.pos[i]);
        s.push('\n');
    }
    s.push_str(&format!("calls {}\n", c.opcode.len()));
    for i in 0..c.opcode.len() {
        s.push_str(&format!("c {i}"));
        field(&mut s, c.opcode[i] as u32);
        for &x in &c.args[i] {
            field(&mut s, x);
        }
        field(&mut s, c.result[i]);
        for &x in &c.aux[i] {
            field(&mut s, x);
        }
        field(&mut s, c.status[i] as u32);
        field(&mut s, c.first_step[i]);
        field(&mut s, c.step_count[i]);
        s.push('\n');
    }
    s.into_bytes()
}

pub fn trace_id(a: &Arena, t: &Trace, c: &Calls) -> [u8; 32] {
    sha256(&serialise(a, t, c))
}

pub fn trace_id_hex(a: &Arena, t: &Trace, c: &Calls) -> String {
    sha256_hex(&serialise(a, t, c))
}
