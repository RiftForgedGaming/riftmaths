//! The characteristic polynomial, eigenvalues and eigenvectors.

use riftmaths::check::*;
use riftmaths::engine::{call, Limits, DEFAULT_LIMITS};
use riftmaths::gen::splitmix64;
use riftmaths::poly::parse_poly;
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

const NA: u32 = NO_VALUE;

struct S {
    a: Arena,
    t: Trace,
    c: Calls,
}

fn matrix(a: &mut Arena, text: &str) -> u32 {
    let rows: Vec<Vec<&str>> = text.split(';').map(|r| r.split_whitespace().collect()).filter(|r: &Vec<&str>| !r.is_empty()).collect();
    let cells: Vec<u32> = rows.iter().flatten().map(|x| push_text(a, x).unwrap()).collect();
    push_mat(a, rows.len() as u32, rows.first().map_or(0, |r| r.len()) as u32, &cells)
}

fn run_with(op: u16, m: &str, value: &str, lim: &Limits) -> S {
    let mut s = S { a: arena_new(), t: trace_new(), c: calls_new() };
    let x = matrix(&mut s.a, m);
    let v = if value.is_empty() { NA } else { push_text(&mut s.a, value).unwrap() };
    call(op, [x, v, NA], &mut s.a, &mut s.t, &mut s.c, lim);
    s
}

fn run(op: u16, m: &str, value: &str) -> S {
    run_with(op, m, value, &DEFAULT_LIMITS)
}

impl S {
    fn says(&self, result: u32, aux: [u32; 4]) -> u8 {
        check_call(self.c.opcode[0], self.c.args[0], result, aux, self.c.status[0], &self.a)
    }
    /// The answer, once it and every row are right.
    #[track_caller]
    fn answer(&self, trace: &[u8]) -> Vec<String> {
        assert_eq!(self.c.status[0], ERR_NONE);
        assert_eq!(self.says(self.c.result[0], self.c.aux[0]), V_PASS);
        let t = check_trace(&self.a, &self.t, &self.c);
        assert!(trace.contains(&t), "trace {t}");
        std::iter::once(self.c.result[0]).chain(self.c.aux[0]).filter(|&v| v != NA).map(|v| value_text(&self.a, v)).collect()
    }
}

/// Rows of a nested `POLY_FACTOR` may be divisor-checked, or a factor not proved irreducible.
const FACTORED: [u8; 3] = [V_PASS, V_DIVISOR_CHECKED, V_IRRED_UNPROVED];

fn charpoly(m: &str) -> String {
    run(OP_MAT_CHARPOLY, m, "").answer(&[V_PASS]).remove(0)
}

fn values(m: &str) -> Vec<String> {
    run(OP_MAT_EIGVALS, m, "").answer(&FACTORED)
}

fn vectors(m: &str, v: &str) -> String {
    run(OP_MAT_EIGVECS, m, v).answer(&[V_PASS]).remove(0)
}

#[test]
fn worked_by_hand() {
    assert_eq!(charpoly("2 1; 1 2"), "x^2 - 4x + 3");
    assert_eq!(charpoly("0 -1; 1 0"), "x^2 + 1");
    assert_eq!(charpoly("0 1/2; 1 0"), "x^2 - 1/2");
    assert_eq!(charpoly("1/2 1/3; 1/4 1/5"), "x^2 - (7/10)x + 1/60");
    assert_eq!(charpoly("0 0; 0 0"), "x^2");
    assert_eq!(charpoly("1 2 3; 4 5 6; 7 8 10"), "x^3 - 16x^2 - 12x + 3");
    assert_eq!(charpoly("7"), "x - 7");
    assert_eq!(charpoly(""), "1");
    assert_eq!(values("2 1; 1 2")[..4], ["[1, 3]", "[1, 1]", "[]", "[]"]);
    assert_eq!(values("0 -1; 1 0")[..4], ["[]", "[]", "[x^2 + 1]", "[1]"]);
    assert_eq!(values("1 1; 1 0")[..4], ["[]", "[]", "[x^2 - x - 1]", "[1]"]);
    assert_eq!(values("1 1; 0 1")[..4], ["[1]", "[2]", "[]", "[]"]);
    assert_eq!(values("0 1/2; 1 0")[..4], ["[]", "[]", "[2x^2 - 1]", "[1]"]);
    assert_eq!(values("1/2")[0], "[1/2]");
    assert_eq!(values("")[..4], ["[]", "[]", "[]", "[]"]);
    assert_eq!(values("0 0; 0 -5/3")[..2], ["[-5/3, 0]", "[1, 1]"]);
    // (x² − 2)² once as a whole, so only "x² − 2, twice" is right
    assert_eq!(values("0 2 0 0; 1 0 0 0; 0 0 0 2; 0 0 1 0")[..4], ["[]", "[]", "[x^2 - 2]", "[2]"]);
    assert_eq!(vectors("2 1; 1 2", "3"), "[[1],[1]]");
    assert_eq!(vectors("2 1; 1 2", "1"), "[[-1],[1]]");
    assert_eq!(vectors("1 1; 0 1", "1"), "[[1],[0]]");
    assert_eq!(vectors("1 0; 0 1", "1"), "[[1,0],[0,1]]");
    assert_eq!(vectors("1/2 0; 1 1/3", "1/2"), "[[1/6],[1]]");
}

#[test]
fn refusals() {
    for (op, m, v) in [(OP_MAT_CHARPOLY, "1 2 3; 4 5 6", ""), (OP_MAT_EIGVALS, "1 2", ""), (OP_MAT_EIGVECS, "1 2", "1"), (OP_MAT_EIGVECS, "2 1; 1 2", "2"), (OP_MAT_EIGVECS, "", "0")] {
        let s = run(op, m, v);
        assert_eq!(s.c.status[0], ERR_BAD_ARG, "{m}");
        assert_eq!(s.says(NA, [NA; 4]), V_ERROR_CONFIRMED, "{m}");
        assert_eq!(check_trace(&s.a, &s.t, &s.c), V_PASS, "{m}");
    }
    // an eigenvalue refused
    let mut s = run(OP_MAT_EIGVECS, "2 1; 1 2", "3");
    s.c.status[0] = ERR_BAD_ARG;
    assert_eq!(s.says(NA, [NA; 4]), V_WRONG);
    // 33 × 33
    let s = run(OP_MAT_CHARPOLY, &vec![vec!["0"; 33].join(" "); 33].join(";"), "");
    assert_eq!(s.c.status[0], ERR_TOO_LARGE);
}

/// A factor the checker can't prove irreducible still has no rational root.
#[test]
fn irrational_for_certain() {
    // x⁴ − 10x² + 1, whose roots are ±√2 ± √3
    assert_eq!(values("0 0 0 -1; 1 0 0 0; 0 1 0 10; 0 0 1 0")[..4], ["[]", "[]", "[x^4 - 10x^2 + 1]", "[1]"]);
}

#[test]
fn wrong_answers() {
    let m = "1 1 0 0 0 0; 0 1 0 0 0 0; 0 0 0 2 0 0; 0 0 1 0 0 0; 0 0 0 0 0 2; 0 0 0 0 1 0";
    let mut s = run(OP_MAT_EIGVALS, m, "");
    let right = s.answer(&FACTORED);
    assert_eq!(right[..4], ["[1]", "[2]", "[x^2 - 2]", "[2]"]);
    let (res, aux) = (s.c.result[0], s.c.aux[0]);
    let mut list = |polys: bool, t: &[&str]| {
        let items: Vec<u32> = t.iter().map(|t| if polys { parse_poly(&mut s.a, t).unwrap() } else { push_text(&mut s.a, t).unwrap() }).collect();
        push_list(&mut s.a, &items)
    };
    let mut wrong: Vec<(&str, u32, [u32; 4])> = Vec::new();
    let mut answer = |name, v: [&[&str]; 4], poly| {
        let aux = [list(false, v[1]), list(true, v[2]), list(false, v[3]), poly];
        wrong.push((name, list(false, v[0]), aux));
    };
    answer("dropped", [&[], &[], &["x^2 - 2"], &["2"]], aux[3]);
    answer("added", [&["1", "2"], &["2", "1"], &["x^2 - 2"], &["2"]], aux[3]);
    answer("another multiplicity", [&["1"], &["1"], &["x^2 - 2"], &["2"]], aux[3]);
    answer("a wrong multiplicity of an irrational one", [&["1"], &["2"], &["x^4 - 4x^2 + 4"], &["1"]], aux[3]);
    answer("shared between factors", [&["1"], &["2"], &["x^2 - 2", "x^2 - 2"], &["1", "1"]], aux[3]);
    answer("left among the others", [&[], &[], &["x - 1", "x^2 - 2"], &["2", "2"]], aux[3]);
    answer("hidden in a factor", [&["1"], &["1"], &["x^3 - x^2 - 2x + 2", "x^2 - 2"], &["1", "1"]], aux[3]);
    answer("hidden in one square-free factor", [&["1"], &["1"], &["x^2 - 2", "x^3 - x^2 - 2x + 2"], &["1", "1"]], aux[3]);
    answer("not in lowest terms", [&["1"], &["2"], &["2x^2 - 4"], &["2"]], aux[3]);
    answer("a constant", [&["1"], &["2"], &["1", "x^2 - 2"], &["1", "2"]], aux[3]);
    answer("no times", [&["1"], &["2"], &["x^2 - 2", "x^2 - 3"], &["2", "0"]], aux[3]);
    for (name, r, x) in wrong {
        assert_eq!(s.says(r, x), V_WRONG, "{name}");
    }
    assert_eq!(s.says(res, [aux[0], aux[1], aux[2], aux[1]]), V_WRONG);

    // a coefficient changed, also by a multiple of the three fixed primes
    let mut s = run(OP_MAT_CHARPOLY, "2 1; 1 2", "");
    let off = ((1u128 << 61) - 1) * 1_000_000_007 * 998_244_353;
    for t in ["x^2 - 4x + 4".to_string(), "x^2 - 3x + 3".into(), "2x^2 - 8x + 6".into(), "x^3 - 4x + 3".into(), "x - 3".into(), format!("x^2 - 4x + {}", off + 3)] {
        let p = parse_poly(&mut s.a, &t).unwrap();
        assert_eq!(s.says(p, [NA; 4]), V_WRONG, "{t}");
    }

    // a basis column dropped, scaled, doubled or from another eigenvalue
    let mut s = run(OP_MAT_EIGVECS, "1 0 0; 0 1 0; 0 0 2", "1");
    assert_eq!(s.answer(&[V_PASS]), ["[[1,0],[0,1],[0,0]]"]);
    for t in ["1; 0; 0", "2 0; 0 1; 0 0", "1 1; 0 0; 0 0", "1 0; 0 0; 0 1", "0 1; 1 0; 0 0", "1 0 0; 0 1 0; 0 0 1"] {
        let m = matrix(&mut s.a, t);
        assert_eq!(s.says(m, [NA; 4]), V_WRONG, "{t}");
    }
}

/// Every value in every new row, moved by one or swapped for another row's, is found.
#[test]
fn wrong_rows() {
    for (op, m, v) in [(OP_MAT_CHARPOLY, "1/2 1 3; 4 5 -1; 2 7 1/3", ""), (OP_MAT_EIGVALS, "2 1 0; 1 2 0; 0 0 1/2", ""), (OP_MAT_EIGVECS, "2 1; 1 2", "3")] {
        let mut s = run(op, m, v);
        s.answer(&FACTORED);
        let nine = push_text(&mut s.a, "77").unwrap();
        let other = matrix(&mut s.a, "1 0 0; 0 1 0; 0 0 9");
        let rows: Vec<usize> = (0..s.t.kind.len()).filter(|&i| [K_CHAR_STEP, K_EIGENVALUE, K_SHIFT].contains(&s.t.kind[i])).collect();
        assert!(!rows.is_empty());
        let mut tried = 0;
        for &i in &rows {
            for slot in 0..5 {
                let old = if slot < 3 { s.t.ins[i][slot] } else { s.t.outs[i][slot - 3] };
                if old == NA {
                    continue;
                }
                for new in [nine, other, NA, u32::MAX - 1] {
                    if slot < 3 { s.t.ins[i][slot] = new } else { s.t.outs[i][slot - 3] = new }
                    assert_eq!(check_trace(&s.a, &s.t, &s.c), V_WRONG, "{} row {i} slot {slot}", tool_name(op));
                    tried += 1;
                }
                if slot < 3 { s.t.ins[i][slot] = old } else { s.t.outs[i][slot - 3] = old }
            }
            // the row gone, or under another number
            let kind = s.t.kind[i];
            s.t.kind[i] = K_CONST;
            assert_eq!(check_trace(&s.a, &s.t, &s.c), V_WRONG);
            s.t.kind[i] = kind;
            if kind == K_CHAR_STEP {
                s.t.pos[i] += 1;
                assert_eq!(check_trace(&s.a, &s.t, &s.c), V_WRONG);
                s.t.pos[i] -= 1;
            }
        }
        assert!(tried >= 8);
    }
}

/// Another matrix with the same polynomial: its rows don't pass for this one's.
#[test]
fn rows_of_a_similar_matrix() {
    let mut s = run(OP_MAT_CHARPOLY, "2 1; 1 2", "");
    let other = matrix(&mut s.a, "1 0; 0 3");
    let call = s.c.first_step[0] as usize;
    s.t.ins[call][1] = other;
    s.c.args[0][0] = other;
    assert_eq!(s.says(s.c.result[0], s.c.aux[0]), V_PASS);
    assert_eq!(check_trace(&s.a, &s.t, &s.c), V_WRONG);
}

#[test]
fn stopped_anywhere() {
    for (op, m, v) in [(OP_MAT_CHARPOLY, "1/2 1; 4 5", ""), (OP_MAT_EIGVALS, "2 1 0; 1 2 0; 0 0 3", ""), (OP_MAT_EIGVECS, "2 1; 1 2", "3"), (OP_MAT_EIGVECS, "2 1; 1 2", "2")] {
        let all = run(op, m, v).t.kind.len() as u32;
        for max_steps in 0..all {
            let s = run_with(op, m, v, &Limits { max_steps, ..DEFAULT_LIMITS });
            if s.c.status[0] == ERR_STEP_CAP {
                assert_eq!(s.says(NA, [NA; 4]), V_ERROR_UNCHECKED, "{m} at {max_steps}");
                assert_ne!(check_trace(&s.a, &s.t, &s.c), V_WRONG, "{m} at {max_steps}");
            }
        }
    }
}

fn random(s: &mut u64, n: usize, digits: u32) -> Vec<Vec<i64>> {
    let top = 10i64.pow(digits);
    (0..n).map(|_| (0..n).map(|_| splitmix64(s) as i64 % top).collect()).collect()
}

fn text(m: &[Vec<i64>]) -> String {
    m.iter().map(|r| r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).collect::<Vec<_>>().join(";")
}

#[test]
fn a_matrix_and_its_transpose() {
    let mut s = 4;
    for k in 0..40 {
        let m = random(&mut s, 1 + k % 6, 1 + k as u32 % 4);
        let t: Vec<Vec<i64>> = (0..m.len()).map(|i| m.iter().map(|r| r[i]).collect()).collect();
        assert_eq!(charpoly(&text(&m)), charpoly(&text(&t)));
        assert_eq!(values(&text(&m)), values(&text(&t)));
    }
}

/// Repeated eigenvalues past `POLY_FACTOR`'s own cap for them, with fractions.
#[test]
fn many_repeated_eigenvalues() {
    for n in [5usize, 8, 10] {
        // 1/2 on the diagonal, −3 at its end, 1s above it
        let cell = |i: usize, j: usize| if i == j { if i + 1 == n { "-3" } else { "1/2" } } else if j == i + 1 { "1" } else { "0" };
        let m: Vec<String> = (0..n).map(|i| (0..n).map(|j| cell(i, j)).collect::<Vec<_>>().join(" ")).collect();
        let s = run(OP_MAT_EIGVALS, &m.join(";"), "");
        assert_eq!(s.answer(&FACTORED)[..3], ["[-3, 1/2]".to_string(), format!("[1, {}]", n - 1), "[]".into()]);
    }
}

/// The largest size within the step limit, by digits. `--release -- --ignored --nocapture`
#[test]
#[ignore]
fn largest_sizes() {
    for (digits, expected) in [(1u32, 14usize), (2, 12), (3, 10), (5, 9), (10, 7), (18, 5)] {
        let mut s = digits as u64;
        for n in expected - 1..=expected + 2 {
            let steps: Vec<String> = (0..3)
                .map(|_| {
                    let r = run(OP_MAT_EIGVALS, &text(&random(&mut s, n, digits)), "");
                    if r.c.status[0] == ERR_NONE { assert_eq!(r.says(r.c.result[0], r.c.aux[0]), V_PASS) }
                    format!("{}{}", r.t.kind.len(), if r.c.status[0] == ERR_NONE { "" } else { " refused" })
                })
                .collect();
            println!("{digits} digits, {n} x {n} (expected {expected}): {}", steps.join(", "));
        }
    }
}

/// The steps of `MAT_EIGVALS` in its two parts, where all eigenvalues are 2 or -3. `--release -- --ignored --nocapture`
#[test]
#[ignore]
fn costliest_part() {
    for n in 2..=10usize {
        let mut m = vec![vec![0i64; n]; n];
        (0..n).for_each(|i| m[i][i] = if i % 2 == 0 { 2 } else { -3 });
        let mut s = n as u64;
        for _ in 0..2 * n {
            // row i += row j, then column j -= column i
            let i = splitmix64(&mut s) as usize % n;
            let j = (i + 1 + splitmix64(&mut s) as usize % (n - 1)) % n;
            (0..n).for_each(|k| m[i][k] += m[j][k]);
            (0..n).for_each(|k| m[k][j] -= m[k][i]);
        }
        let r = run(OP_MAT_EIGVALS, &text(&m), "");
        let start = |op: u16| (0..r.t.kind.len()).find(|&i| r.t.kind[i] == K_CALL && r.t.parent[i] == 0 && r.t.ins[i][0] == op as u32).unwrap();
        let (poly, factor) = (start(OP_MAT_CHARPOLY), start(OP_POLY_FACTOR));
        println!("{n} x {n}: polynomial {}, factors and eigenvalues {}", factor - poly, r.t.kind.len() - factor);
    }
}
