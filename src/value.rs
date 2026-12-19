//! Exact values in one arena per problem, struct-of-arrays. An integer row holds a sign
//! (-1, 0, +1) and base-10 digits, least significant first, normalised: no high zeros, and zero has
//! sign 0 and no digits. A rational row points at two integer rows (numerator, denominator > 0).
//! Rows are never changed after they are pushed; everything else refers to them by `u32` index.
//!
//! A third kind is a matrix row (`KIND_MAT`) holding its row count in `num`, its column count
//! in `den`, and `len` row-major cell indices (arena rows, each an integer or a rational) at
//! `cells[off..off + len]`. A matrix is a value like any other, so a call's arguments and result stay
//! arena indices.
//!
//! A fourth kind is a polynomial row
//! (`KIND_POLY`) holds its term count in `len`, its coefficient indices (each an integer, or a rational that is not an
//! integer) at `cells[off..off + len]`, its variable count in `num`, and in `den` an **offset into `exps`, not an
//! arena index**: `num` exponents per term, graded-lex order, highest first. The zero polynomial has no terms.

pub const KIND_INT: u8 = 0;
pub const KIND_RAT: u8 = 1;
pub const KIND_MAT: u8 = 2;
pub const KIND_POLY: u8 = 3;
/// Reserved for rational functions (a pair of polynomial rows); nothing builds one yet.
pub const KIND_RATFN: u8 = 4;
/// A list row holds its element count in `len` and its element indices
/// (arena rows of any kind except a list) at `cells[off..off + len]`; `num` and `den` are 0. A list is a result only,
/// never an argument (`BadArg` in every slot). The empty list has no elements.
pub const KIND_LIST: u8 = 5;
/// An expression with letters or functions; `calc.rs` says what its columns hold.
pub const KIND_EXPR: u8 = 6;

/// All values of one problem. Integer rows use `sign`, `off`, `len`; rational rows use `num`, `den`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Arena {
    /// Parsed expressions, addressed by index exactly as values are. `EVAL_EXPR`'s `args[0]` is an
        /// index into this table, which keeps the rule that a call's `args: [u32; 3]` are arena
    /// indices, also for an opcode whose operand is a tree.
    pub exprs: Vec<crate::expr::Expr>,
    pub kind: Vec<u8>,
    pub sign: Vec<i8>,
    pub off: Vec<u32>,
    pub len: Vec<u32>,
    pub num: Vec<u32>,
    pub den: Vec<u32>,
    pub digits: Vec<u8>,
    /// Cell indices of every matrix row, row-major, each matrix a consecutive run; also the
    /// coefficient indices of every polynomial row.
    pub cells: Vec<u32>,
    /// Exponent vectors of every polynomial row, `num` entries per term, each polynomial a consecutive run.
    pub exps: Vec<u32>,
}

pub fn arena_new() -> Arena {
    Arena::default()
}

/// Pushes an integer from a sign and digits (least significant first); normalises both.
pub fn push_int(a: &mut Arena, sign: i8, mag: &[u8]) -> u32 {
    let mut n = mag.len();
    while n > 0 && mag[n - 1] == 0 {
        n -= 1;
    }
    let id = a.kind.len() as u32;
    a.kind.push(KIND_INT);
    a.sign.push(if n == 0 { 0 } else { sign.signum() });
    a.off.push(a.digits.len() as u32);
    a.len.push(n as u32);
    a.num.push(u32::MAX);
    a.den.push(u32::MAX);
    a.digits.extend_from_slice(&mag[..n]);
    id
}

/// Pushes a rational row over two existing integer rows. No reduction and no sign check here:
/// the engine refuses a denominator <= 0 with `BadArg`, and every rational it makes is reduced.
pub fn push_rat(a: &mut Arena, num: u32, den: u32) -> u32 {
    let id = a.kind.len() as u32;
    a.kind.push(KIND_RAT);
    a.sign.push(0);
    a.off.push(a.digits.len() as u32);
    a.len.push(0);
    a.num.push(num);
    a.den.push(den);
    id
}

pub fn push_i128(a: &mut Arena, x: i128) -> u32 {
    let mut m = x.unsigned_abs();
    let mut d = Vec::new();
    while m > 0 {
        d.push((m % 10) as u8);
        m /= 10;
    }
    push_int(a, x.signum() as i8, &d)
}

/// Pushes a matrix row of `rows` x `cols` over existing cell rows (row-major). Nothing is checked
/// here: the engine refuses a matrix whose cell count is not `rows * cols`, or whose cell is not an
/// integer or a rational, with `BadArg`, so a malformed matrix is a value the tests can build.
pub fn push_mat(a: &mut Arena, rows: u32, cols: u32, cells: &[u32]) -> u32 {
    let id = a.kind.len() as u32;
    a.kind.push(KIND_MAT);
    a.sign.push(0);
    a.off.push(a.cells.len() as u32);
    a.len.push(cells.len() as u32);
    a.num.push(rows);
    a.den.push(cols);
    a.cells.extend_from_slice(cells);
    id
}

/// (rows, columns) of a matrix row.
pub fn mat_dims(a: &Arena, v: u32) -> (u32, u32) {
    (a.num[v as usize], a.den[v as usize])
}

/// The cell indices of a matrix row, row-major (empty for a row that is not a matrix).
pub fn mat_cells(a: &Arena, v: u32) -> &[u32] {
    if a.kind[v as usize] != KIND_MAT {
        return &[];
    }
    let o = a.off[v as usize] as usize;
    &a.cells[o..o + a.len[v as usize] as usize]
}

/// Pushes a polynomial row: `nvars` variables, coefficient rows `coefs`, and `nvars` exponents per term in
/// `exps`. Nothing is checked here (as `push_mat`): the engine refuses a non-canonical polynomial with `BadArg`, so a
/// malformed one is a value the tests can build. Panics only if `exps` does not hold `nvars` entries per term.
pub fn push_poly(a: &mut Arena, nvars: u32, coefs: &[u32], exps: &[u32]) -> u32 {
    assert_eq!(exps.len(), coefs.len() * nvars as usize, "push_poly: {} exponents for {} terms of {} variables", exps.len(), coefs.len(), nvars);
    let id = a.kind.len() as u32;
    a.kind.push(KIND_POLY);
    a.sign.push(0);
    a.off.push(a.cells.len() as u32);
    a.len.push(coefs.len() as u32);
    a.num.push(nvars);
    a.den.push(a.exps.len() as u32);
    a.cells.extend_from_slice(coefs);
    a.exps.extend_from_slice(exps);
    id
}

/// Pushes a list row over existing element rows. Nothing is checked here (as `push_mat`).
pub fn push_list(a: &mut Arena, items: &[u32]) -> u32 {
    let id = a.kind.len() as u32;
    a.kind.push(KIND_LIST);
    a.sign.push(0);
    a.off.push(a.cells.len() as u32);
    a.len.push(items.len() as u32);
    a.num.push(0);
    a.den.push(0);
    a.cells.extend_from_slice(items);
    id
}

/// The element rows of a list row (empty for a row that is not a list).
pub fn list_items(a: &Arena, v: u32) -> &[u32] {
    if a.kind[v as usize] != KIND_LIST {
        return &[];
    }
    let o = a.off[v as usize] as usize;
    &a.cells[o..o + a.len[v as usize] as usize]
}

/// The coefficient rows of a polynomial row, highest term first (empty for a row that is not a polynomial).
pub fn poly_coefs(a: &Arena, v: u32) -> &[u32] {
    if a.kind[v as usize] != KIND_POLY {
        return &[];
    }
    let o = a.off[v as usize] as usize;
    &a.cells[o..o + a.len[v as usize] as usize]
}

/// The exponent vectors of a polynomial row, `num` per term, highest term first (empty for any other row).
pub fn poly_exps(a: &Arena, v: u32) -> &[u32] {
    if a.kind[v as usize] != KIND_POLY {
        return &[];
    }
    let o = a.den[v as usize] as usize;
    &a.exps[o..o + (a.len[v as usize] * a.num[v as usize]) as usize]
}

/// Digits of an integer row, least significant first (empty for zero and for rational, matrix and polynomial rows).
pub fn digits_of(a: &Arena, v: u32) -> &[u8] {
    if a.kind[v as usize] != KIND_INT {
        return &[];
    }
    let o = a.off[v as usize] as usize;
    &a.digits[o..o + a.len[v as usize] as usize]
}

pub fn sign_of(a: &Arena, v: u32) -> i8 {
    a.sign[v as usize]
}

/// (numerator, denominator) rows of a rational row.
pub fn rat_parts(a: &Arena, v: u32) -> (u32, u32) {
    (a.num[v as usize], a.den[v as usize])
}

/// The integer as i128 when it fits.
pub fn to_i128(a: &Arena, v: u32) -> Option<i128> {
    if a.kind[v as usize] != KIND_INT {
        return None;
    }
    let mut m: u128 = 0;
    for &d in digits_of(a, v).iter().rev() {
        m = m.checked_mul(10)?.checked_add(d as u128)?;
    }
    if sign_of(a, v) < 0 {
        if m == 1u128 << 127 {
            return Some(i128::MIN);
        }
        i128::try_from(m).ok().map(|x| -x)
    } else {
        i128::try_from(m).ok()
    }
}

/// Decimal digits of a sign-free decimal string, least significant first; None if not all digits.
fn parse_mag(s: &str) -> Option<Vec<u8>> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    Some(s.bytes().rev().map(|b| b - b'0').collect())
}

/// Parses "123", "-123" or "n/d" (n signed, d unsigned and not zero) into the arena.
pub fn push_text(a: &mut Arena, s: &str) -> Option<u32> {
    let parse_int = |t: &str| -> Option<(i8, Vec<u8>)> {
        match t.strip_prefix('-') {
            Some(rest) => Some((-1, parse_mag(rest)?)),
            None => Some((1, parse_mag(t)?)),
        }
    };
    match s.split_once('/') {
        None => {
            let (sg, m) = parse_int(s)?;
            Some(push_int(a, sg, &m))
        }
        Some((n, d)) => {
            let (sn, mn) = parse_int(n)?;
            let md = parse_mag(d)?;
            if md.iter().all(|&x| x == 0) {
                return None;
            }
            let nv = push_int(a, sn, &mn);
            let dv = push_int(a, 1, &md);
            Some(push_rat(a, nv, dv))
        }
    }
}

/// Decimal text of an integer row: "-120", "0".
pub fn int_text(a: &Arena, v: u32) -> String {
    let d = digits_of(a, v);
    if d.is_empty() {
        return String::from("0");
    }
    let mut s = String::with_capacity(d.len() + 1);
    if sign_of(a, v) < 0 {
        s.push('-');
    }
    for &x in d.iter().rev() {
        s.push((b'0' + x) as char);
    }
    s
}

/// A matrix as "[[a,b],[c,d]]", row-major, each cell as `value_text` writes it; no rows is "". A matrix
/// whose cell count is not rows x cols, or whose cell is not a number, is written as "[malformed...]"
/// (the renderer must be total, and a refused call still shows its arguments).
fn mat_text(a: &Arena, v: u32) -> String {
    let (r, c) = (a.num[v as usize] as usize, a.den[v as usize] as usize);
    let cells = mat_cells(a, v);
    let ok = r.checked_mul(c) == Some(cells.len())
        && cells.iter().all(|&x| (x as usize) < a.kind.len() && a.kind[x as usize] != KIND_MAT);
    if !ok {
        return format!("[malformed {r} x {c} matrix, {} cells]", cells.len());
    }
    let rows: Vec<String> = (0..r)
        .map(|i| {
            let row: Vec<String> = (0..c).map(|j| value_text(a, cells[i * c + j])).collect();
            format!("[{}]", row.join(","))
        })
        .collect();
    format!("[{}]", rows.join(","))
}

/// A polynomial as text: highest term first; " + " / " - " between terms and a leading "-" on the
/// first; a coefficient of magnitude 1 left out unless it is the constant term; a non-integer coefficient of a
/// non-constant term in parentheses, `(1/2)x^3`, so `1/2x` is never written; `x` for x^1, no `x` for x^0; "0" for the
/// zero polynomial. One variable is `x`; more are `x0`, `x1`,... A malformed row is written "[malformed polynomial]".
fn poly_text(a: &Arena, v: u32) -> String {
    let nv = a.num[v as usize] as usize;
    let cs = poly_coefs(a, v);
    let es = poly_exps(a, v);
    if nv == 0 || es.len() != cs.len() * nv || !cs.iter().all(|&x| (x as usize) < a.kind.len() && matches!(a.kind[x as usize], KIND_INT | KIND_RAT)) {
        return String::from("[malformed polynomial]");
    }
    if cs.is_empty() {
        return String::from("0");
    }
    let mut s = String::new();
    for (t, &c) in cs.iter().enumerate() {
        let full = value_text(a, c);
        let neg = full.starts_with('-');
        let mag = full.trim_start_matches('-');
        if t == 0 {
            if neg {
                s.push('-');
            }
        } else {
            s.push_str(if neg { " - " } else { " + " });
        }
        let ex = &es[t * nv..(t + 1) * nv];
        let constant = ex.iter().all(|&e| e == 0);
        if constant {
            s.push_str(mag);
            continue;
        }
        if mag != "1" {
            if mag.contains('/') {
                s.push_str(&format!("({mag})"));
            } else {
                s.push_str(mag);
            }
        }
        let mut first = true;
        for (i, &e) in ex.iter().enumerate() {
            if e == 0 {
                continue;
            }
            if !first {
                s.push('*');
            }
            first = false;
            let name = if nv == 1 { String::from("x") } else { format!("x{i}") };
            s.push_str(&name);
            if e != 1 {
                s.push_str(&format!("^{e}"));
            }
        }
    }
    s
}

/// Text of any row: integers as decimals, rationals as "n/d" (always both parts), matrices as nested
/// brackets, polynomials as `poly_text` writes them, lists as "[a, b]".
pub fn value_text(a: &Arena, v: u32) -> String {
    if a.kind[v as usize] == KIND_LIST {
        // a nested list or a dangling index is written as malformed (the renderer must be total)
        let items = list_items(a, v);
        if !items.iter().all(|&x| (x as usize) < a.kind.len() && a.kind[x as usize] != KIND_LIST) {
            return format!("[malformed list, {} items]", items.len());
        }
        let parts: Vec<String> = items.iter().map(|&x| value_text(a, x)).collect();
        return format!("[{}]", parts.join(", "));
    }
    if a.kind[v as usize] == KIND_MAT {
        return mat_text(a, v);
    }
    if a.kind[v as usize] == KIND_POLY {
        return poly_text(a, v);
    }
    if a.kind[v as usize] == KIND_EXPR {
        return crate::calc::expr_text(a, v, false);
    }
    if a.kind[v as usize] == KIND_RAT {
        let (n, d) = rat_parts(a, v);
        format!("{}/{}", int_text(a, n), int_text(a, d))
    } else {
        int_text(a, v)
    }
}

/// Adds a parsed expression and returns its index, for `EVAL_EXPR`'s `args[0]`.
pub fn push_expr(a: &mut Arena, e: crate::expr::Expr) -> u32 {
    a.exprs.push(e);
    (a.exprs.len() - 1) as u32
}
