//! The matrix problems of the matrix gate. The answer is chosen first. No English and no splits: the
//! problems are for the gate alone, and are not saved.

use super::*;
use crate::check::{mul_big_poly, Big};
use crate::gen::poly::poly_text;
use crate::poly::realroots_cap;

/// The gate's groups, by the number of their random stream: an opcode, or `MAT_SOLVE` with no solution (120) or with many (220).
pub const MAT_GROUPS: [u16; 13] = [
    OP_MAT_ADD, OP_MAT_MUL, OP_MAT_TRANSPOSE, OP_RREF, OP_RANK, OP_DET, OP_INV, OP_MAT_SOLVE, 120, 220, OP_MAT_CHARPOLY, OP_MAT_EIGVALS, OP_MAT_EIGVECS,
];
/// What is set by the tier, 1 to 3. The old opcodes: the fewest and most digits of the largest cell part, the largest size, and the largest factor of a row
/// operation. The new ones: the largest eigenvalue, and the largest size.
const OLD: [(usize, usize, usize, i128); 3] = [(1, 1, 8, 3), (2, 3, 6, 20), (4, 6, 4, 900)];
const NEW: [(i128, usize); 3] = [(9, 6), (99, 6), (999, 5)];
/// No part of a number the generator works with passes this, so its 128-bit arithmetic is exact.
const LARGEST: i128 = 1_000_000_000_000;
/// Nor does a cell of the new opcodes' matrices pass this.
const LARGEST_CELL: i128 = 9_999_999;

#[derive(Clone, Debug)]
pub struct MatProblem {
    pub op: u16,
    /// The cells' texts, row by row.
    pub matrices: Vec<Vec<Vec<String>>>,
    /// The eigenvalue of an `EIGVECS` problem.
    pub value: Option<String>,
    /// The texts of the result and its side results, or the error.
    pub expected: Result<Vec<String>, u8>,
    /// The other factors of an `EIGVALS` problem that are within `POLY_REALROOTS`'s caps, and how many real roots each has.
    pub factors: Vec<(String, usize)>,
    pub fraction: bool,
    pub top: bool,
}

impl MatProblem {
    /// For a matrix with a side of 5 or more, whether over half its cells are not zero.
    pub fn dense(&self) -> Option<bool> {
        let m = &self.matrices[0];
        let cells = m.len() * m[0].len();
        (m.len().max(m[0].len()) >= 5).then(|| 2 * m.iter().flatten().filter(|t| *t != "0").count() > cells)
    }
}

/// An irreducible factor: whole-number coefficients, the constant first, and its real roots.
type Factor = (Vec<i64>, usize);

pub struct MatStream {
    s: u64,
    group: u16,
    tier: usize,
    drawn: [u32; 2],
}

fn cells(m: &Mx) -> Vec<Vec<String>> {
    m.iter().map(|r| r.iter().map(|x| x.text()).collect()).collect()
}

fn matrix_text(m: &Mx) -> String {
    format!("[{}]", cells(m).iter().map(|r| format!("[{}]", r.join(","))).collect::<Vec<_>>().join(","))
}

fn list(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(", "))
}

fn big(p: &[i64]) -> Vec<Big> {
    p.iter().map(|&c| Big::of_i64(c)).collect()
}

/// The basis in `MAT_SOLVE`'s form: each column ends in a 1, in a row where the others are 0. `None` if a number grows too large.
fn reduced_columns(mut columns: Vec<Vec<Fr>>) -> Option<Vec<Vec<Fr>>> {
    let mut done = Vec::new();
    for row in (0..columns[0].len()).rev() {
        let Some(k) = columns.iter().position(|c| c[row].n != 0) else { continue };
        let mut c = columns.remove(k);
        let end = c[row];
        c.iter_mut().for_each(|x| *x = x.div(end));
        for other in columns.iter_mut().chain(done.iter_mut()) {
            let f = other[row];
            (0..c.len()).for_each(|i| other[i] = other[i].sub(f.mul(c[i])));
        }
        done.push(c);
        if !mx_small(&columns, LARGEST) || !mx_small(&done, LARGEST) {
            return None;
        }
        if columns.is_empty() {
            break;
        }
    }
    done.reverse();
    Some(done)
}

impl MatStream {
    /// `m(m(m(seed) ^ group) ^ tier)`, with m(x) the first output of `splitmix64` started at x.
    pub fn new(seed: u64, group: u16, tier: u32) -> MatStream {
        let first = |x: u64| splitmix64(&mut { x });
        MatStream { s: first(first(first(seed) ^ group as u64) ^ tier as u64), group, tier: tier as usize - 1, drawn: [0; 2] }
    }

    fn below(&mut self, n: usize) -> usize {
        below(&mut self.s, n as u64) as usize
    }

    /// 1 to n, with either sign.
    fn signed(&mut self, n: i128) -> i128 {
        (1 + below(&mut self.s, n as u64) as i128) * [1, -1][self.below(2)]
    }

    fn entry(&mut self, most: i128, fraction: bool) -> Fr {
        let n = if self.below(9) == 0 { 0 } else { self.signed(most) };
        Fr::new(n, if fraction && self.below(3) == 0 { 2 + self.below(5) as i128 } else { 1 })
    }

    fn random(&mut self, r: usize, c: usize, most: i128, fraction: bool) -> Mx {
        (0..r).map(|_| (0..c).map(|_| self.entry(most, fraction)).collect()).collect()
    }

    fn elem(&mut self, rows: usize, fraction: bool) -> Elem {
        let largest = if self.below(2) == 0 { 3 } else { OLD[self.tier].3 };
        let i = self.below(rows);
        let j = if rows > 1 { (i + 1 + self.below(rows - 1)) % rows } else { 0 };
        // few rows are multiplied: one that has become large can't be changed any more
        match if rows < 2 { 0 } else { self.below(24) } {
            1..=4 => Elem::Swap(i, j),
            5.. => Elem::AddMul(i, j, Fr::new(self.signed(largest), if fraction && self.below(3) == 0 { 2 } else { 1 })),
            _ => Elem::Scale(i, Fr::new(self.signed(largest), if fraction && self.below(2) == 0 { 2 + self.below(2) as i128 } else { 1 })),
        }
    }

    /// A rank, the largest one half the time: matrices of low rank have columns of zeros.
    fn rank(&mut self, largest: usize) -> usize {
        if self.below(2) == 0 { largest } else { self.below(largest + 1) }
    }

    /// How many row operations: 12 for each row fill the matrix, and 1 in 8 stays nearly empty.
    fn operations(&mut self, rows: usize) -> usize {
        if self.below(8) == 0 { rows + self.below(rows + 1) } else { 12 * rows }
    }

    /// The largest cell part of the tier.
    fn most(&self) -> i128 {
        10i128.pow(OLD[self.tier].1 as u32) - 1
    }

    /// Row operations, without those that make a cell too large. The columns from `sides` on are right-hand sides, and may have two digits more.
    fn mix(&mut self, m: &mut Mx, sides: usize, fraction: bool) {
        for _ in 0..self.operations(m.len()) {
            let before = m.clone();
            apply_rows(m, self.elem(m.len(), fraction));
            let most = self.most();
            if m.iter().any(|r| r.iter().enumerate().any(|(j, x)| !x.small(if j < sides { most } else { 100 * most }))) {
                *m = before;
            }
        }
    }

    /// The next problem. `error` asks for one whose right answer is an error, where this group has any.
    pub fn next(&mut self, error: bool) -> MatProblem {
        if error {
            for _ in 0..1000 {
                if let Some(p) = self.error() {
                    return p;
                }
            }
        }
        let old = self.group != OP_MAT_CHARPOLY && self.group != OP_MAT_EIGVALS && self.group != OP_MAT_EIGVECS;
        let fraction = (self.drawn[0] + self.drawn[1]) % 7 == 0;
        let top = self.drawn[fraction as usize] % 4 == 0;
        self.drawn[fraction as usize] += 1;
        let (fewest, most, largest, _) = OLD[self.tier];
        let largest = if old { largest } else { NEW[self.tier].1 };
        for _ in 0..1_000_000 {
            let size = if top { largest } else { 1 + self.below(largest) };
            let Some(mut p) = (if old { self.old(size, fraction) } else { self.new_op(size, fraction) }) else { continue };
            let measured = if p.op == OP_MAT_SOLVE { 1 } else { 2 };
            let parts = || p.matrices.iter().take(measured).flatten().flatten().flat_map(|t| t.trim_start_matches('-').split('/'));
            let digits = parts().map(str::len).max().unwrap_or(1);
            let has_fraction = p.matrices.iter().flatten().flatten().any(|t| t.contains('/'));
            if has_fraction == fraction && (!old || (fewest..=most).contains(&digits)) {
                (p.fraction, p.top) = (fraction, top);
                return p;
            }
        }
        panic!("no problem for group {} in tier {}", self.group, self.tier + 1)
    }

    fn problem(&self, matrices: &[&Mx], expected: Result<Vec<String>, u8>) -> Option<MatProblem> {
        let matrices = matrices.iter().map(|m| cells(m)).collect();
        Some(MatProblem { op: self.group % 100, matrices, value: None, expected, factors: Vec::new(), fraction: false, top: false })
    }

    /// Sizes up to `size`, one of them `size`.
    fn old(&mut self, size: usize, fraction: bool) -> Option<MatProblem> {
        let most = self.most();
        let (m, n) = if self.below(2) == 0 { (size, 1 + self.below(size)) } else { (1 + self.below(size), size) };
        match self.group {
            OP_MAT_ADD => {
                let (a, b) = (self.random(m, n, most, fraction), self.random(m, n, most, fraction));
                let sum = a.iter().zip(&b).map(|(x, y)| x.iter().zip(y).map(|(x, y)| x.add(*y)).collect()).collect();
                self.problem(&[&a, &b], Ok(vec![matrix_text(&sum)]))
            }
            OP_MAT_MUL => {
                let k = 1 + self.below(size);
                let (a, b) = (self.random(m, n, most, fraction), self.random(n, k, most, fraction));
                self.problem(&[&a, &b], Ok(vec![matrix_text(&mx_mul(&a, &b))]))
            }
            OP_MAT_TRANSPOSE => {
                let a = self.random(m, n, most, fraction);
                self.problem(&[&a], Ok(vec![matrix_text(&mx_t(&a, m, n))]))
            }
            OP_DET | OP_INV => {
                let (mut a, mut inverse, mut det) = (mx_id(size), mx_id(size), Fr::int(1));
                for _ in 0..self.operations(size) {
                    let before = (a.clone(), inverse.clone(), det);
                    grow(self.elem(size, fraction), &mut a, &mut inverse, &mut det);
                    if !mx_small(&a, most) || !mx_small(&inverse, LARGEST) || !det.small(LARGEST) {
                        (a, inverse, det) = before;
                    }
                }
                let singular = self.group == OP_DET && size > 1 && self.below(8) == 0;
                if singular {
                    a[0] = a[1].clone();
                    det = Fr::int(0);
                }
                self.problem(&[&a], Ok(vec![if self.group == OP_DET { det.text() } else { matrix_text(&inverse) }]))
            }
            OP_RREF | OP_RANK => {
                let r = self.rank(m.min(n));
                let (e, _) = rref_by_construction(&mut self.s, m, n, r, fraction);
                let mut a = e.clone();
                self.mix(&mut a, n, fraction);
                let answer = if self.group == OP_RANK { vec![r.to_string()] } else { vec![matrix_text(&e), r.to_string()] };
                self.problem(&[&a], Ok(answer))
            }
            _ => self.solve(size, m, n, fraction),
        }
    }

    /// The reduced system and its solutions first, then row operations on both sides.
    fn solve(&mut self, size: usize, m: usize, n: usize, fraction: bool) -> Option<MatProblem> {
        let (m, n, r) = match self.group {
            OP_MAT_SOLVE => (size, n, n),
            220 => (m, n, self.rank(m.min(n - 1))),
            _ => {
                let m = m.max(2).min(size.max(2));
                (m, n, self.rank((m - 1).min(n)))
            }
        };
        let k = 1 + self.below(3);
        let (e, pivots) = rref_by_construction(&mut self.s, m, n, r, fraction);
        let mut x = mx_zero(n, k);
        for &p in &pivots {
            x[p] = (0..k).map(|_| self.entry(9, fraction)).collect();
        }
        let mut c = mx_mul(&e, &x);
        if self.group == 120 {
            c[r][0] = Fr::int(1);
        }
        let mut both: Mx = e.iter().zip(&c).map(|(a, b)| [&a[..], b].concat()).collect();
        self.mix(&mut both, n, fraction);
        let side = |from: usize, to: usize| -> Mx { both.iter().map(|r| r[from..to].to_vec()).collect() };
        let free: Vec<usize> = (0..n).filter(|j| !pivots.contains(j)).collect();
        let mut null = mx_zero(n, free.len());
        for (j, &f) in free.iter().enumerate() {
            null[f][j] = Fr::int(1);
            pivots.iter().enumerate().for_each(|(i, &p)| null[p][j] = Fr::int(0).sub(e[i][f]));
        }
        let answer = match self.group {
            OP_MAT_SOLVE => vec![matrix_text(&x), SOLVE_UNIQUE.to_string()],
            220 => vec![matrix_text(&x), SOLVE_INFINITE.to_string(), matrix_text(&null)],
            _ => vec![String::from("none"), SOLVE_NONE.to_string()],
        };
        self.problem(&[&side(0, n), &side(n, n + k)], Ok(answer))
    }

    fn factor(&mut self, left: usize, fraction: bool) -> Factor {
        let most = NEW[self.tier].0;
        match self.below(8) {
            0 if left >= 3 => (vec![-2, 0, 0, 1], 1),
            // its roots are ±√2 ± √3, and it can't be proved irreducible modulo primes
            1 if left >= 4 => (vec![1, 0, -10, 0, 1], 4),
            _ => loop {
                let (b, c) = (self.below(2 * most as usize + 1) as i64 - most as i64, self.signed(most) as i64);
                let a = if fraction && self.below(2) == 0 { 2 } else { 1 };
                let d = b * b - 4 * a * c;
                let root = (d.max(0) as f64).sqrt().round() as i64;
                if (a == 1 || b % 2 != 0 || c % 2 != 0) && (d < 0 || root * root != d) {
                    return (vec![c, b, a], if d < 0 { 0 } else { 2 });
                }
            },
        }
    }

    /// A = S·J·S⁻¹, where J has chosen blocks.
    fn new_op(&mut self, n: usize, fraction: bool) -> Option<MatProblem> {
        let most = NEW[self.tier].0;
        let mut values: Vec<(Fr, usize)> = Vec::new();
        let mut rest: Vec<(Factor, usize)> = Vec::new();
        // each block's eigenvalue, and the place of its eigenvector
        let mut firsts: Vec<(Fr, usize)> = Vec::new();
        let mut a = mx_zero(n, n);
        let mut at = 0;
        while at < n {
            let left = n - at;
            let again = self.below(3) == 0;
            if left >= 2 && self.below(3) == 0 {
                let known: Vec<Factor> = rest.iter().map(|r| r.0.clone()).filter(|f| f.0.len() <= left + 1).collect();
                let f = if again && !known.is_empty() { known[self.below(known.len())].clone() } else { self.factor(left, fraction) };
                let size = f.0.len() - 1;
                for i in 0..size {
                    a[at + i][at + size - 1] = Fr::new(-f.0[i] as i128, f.0[size] as i128);
                    if i > 0 {
                        a[at + i][at + i - 1] = Fr::int(1);
                    }
                }
                match rest.iter_mut().find(|r| r.0 == f) {
                    Some(r) => r.1 += 1,
                    None => rest.push((f, 1)),
                }
                at += size;
            } else {
                let size = 1 + self.below(left.min(3));
                let v = if again && !values.is_empty() {
                    values[self.below(values.len())].0
                } else if self.below(6) == 0 {
                    Fr::int(0)
                } else {
                    Fr::new(self.signed(most), if fraction { 1 + self.below(4) as i128 } else { 1 })
                };
                firsts.push((v, at));
                for i in at..at + size {
                    a[i][i] = v;
                    if i > at {
                        a[i - 1][i] = Fr::int(1);
                    }
                }
                match values.iter_mut().find(|x| x.0 == v) {
                    Some(x) => x.1 += size,
                    None => values.push((v, size)),
                }
                at += size;
            }
        }
        // row operations with their opposite on the columns; S's columns alongside
        let mut s = mx_id(n);
        for _ in 0..if n > 1 { n + self.below(n + 1) } else { 0 } {
            let i = self.below(n);
            let j = (i + 1 + self.below(n - 1)) % n;
            if self.below(3) == 0 {
                a.swap(i, j);
                s.swap(i, j);
                a.iter_mut().for_each(|r| r.swap(i, j));
            } else {
                let c = Fr::new(self.signed(2), if fraction && self.below(3) == 0 { 2 } else { 1 });
                apply_rows(&mut a, Elem::AddMul(i, j, c));
                apply_rows(&mut s, Elem::AddMul(i, j, c));
                a.iter_mut().for_each(|r| r[j] = r[j].sub(c.mul(r[i])));
            }
            if !mx_small(&a, LARGEST_CELL) || !mx_small(&s, LARGEST_CELL) {
                return None;
            }
        }
        if self.group == OP_MAT_EIGVECS {
            let v = values.get(self.below(values.len().max(1)))?.0;
            let columns = firsts.iter().filter(|f| f.0 == v).map(|f| s.iter().map(|r| r[f.1]).collect()).collect();
            let basis = reduced_columns(columns)?;
            let mut p = self.problem(&[&a], Ok(vec![matrix_text(&mx_t(&basis, basis.len(), n))]))?;
            p.value = Some(v.text());
            return Some(p);
        }
        // as the engine orders them
        values.sort_by(|x, y| (x.0.n * y.0.d).cmp(&(y.0.n * x.0.d)));
        rest.sort_by(|((x, _), _), ((y, _), _)| x.len().cmp(&y.len()).then_with(|| x.iter().rev().cmp(y.iter().rev())));
        let lines = values.iter().map(|(v, m)| (vec![-v.n as i64, v.d as i64], *m));
        let product = lines.chain(rest.iter().map(|(f, m)| (f.0.clone(), *m))).fold(big(&[1]), |p, (f, m)| (0..m).fold(p, |p, _| mul_big_poly(&p, &big(&f))));
        let polynomial = poly_text(&product, &product[n]);
        if self.group == OP_MAT_CHARPOLY {
            return self.problem(&[&a], Ok(vec![polynomial]));
        }
        let text = |f: &[i64]| poly_text(&big(f), &Big::of_i64(1));
        let answer = vec![
            list(values.iter().map(|v| v.0.text())),
            list(values.iter().map(|v| v.1.to_string())),
            list(rest.iter().map(|r| text(&r.0 .0))),
            list(rest.iter().map(|r| r.1.to_string())),
            polynomial,
        ];
        let mut p = self.problem(&[&a], Ok(answer))?;
        let digits = |f: &[i64]| f.iter().map(|c| c.abs().to_string().len()).max().unwrap() as u32;
        let within = rest.iter().filter(|((f, _), _)| f.len() as u32 - 1 <= realroots_cap(digits(f), false));
        p.factors = within.map(|((f, real), _)| (text(f), *real)).collect();
        Some(p)
    }

    fn error(&mut self) -> Option<MatProblem> {
        let (r, c) = (1 + self.below(3), 4 + self.below(3));
        match self.group {
            OP_DET | OP_MAT_CHARPOLY | OP_MAT_EIGVALS => {
                let a = self.random(r, c, 9, false);
                self.problem(&[&a], Err(ERR_BAD_ARG))
            }
            OP_MAT_ADD | OP_MAT_MUL => {
                let (a, b) = (self.random(r, c, 9, false), self.random(r, c + 1, 9, false));
                self.problem(&[&a, &b], Err(ERR_BAD_ARG))
            }
            OP_INV => {
                let (mut a, _) = rref_by_construction(&mut self.s, c, c, r, false);
                self.mix(&mut a, c, false);
                self.problem(&[&a], Err(ERR_DIV_BY_ZERO))
            }
            OP_MAT_EIGVECS => {
                // half-whole numbers are no eigenvalues of a matrix of whole numbers
                let mut p = self.new_op(r, false)?;
                (p.value, p.expected) = (Some(Fr::new(2 * self.signed(9) + 1, 2).text()), Err(ERR_BAD_ARG));
                Some(p)
            }
            _ => None,
        }
    }
}
