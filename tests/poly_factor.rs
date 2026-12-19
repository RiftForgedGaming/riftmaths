//! `POLY_FACTOR` with Berlekamp's splitting (traced), linear Hensel lifting and
//! recombination, every trial division over Z traced, and Yun's path for inputs whose square-free shortcut fails.

use riftmaths::check::{check_call, check_trace, V_DIVISOR_CHECKED, V_IRRED_UNPROVED, V_PASS, V_WRONG};
use riftmaths::engine::DEFAULT_LIMITS;
use riftmaths::poly::{factor_yun_cap, parse_poly};
use riftmaths::run::{answer_text, limits_for, solve, verdict, Solved};
use riftmaths::tools::*;
use riftmaths::trace::{calls_new, trace_id, trace_new, K_ERROR, K_FACTOR_PRIME, K_HENSEL_STEP, K_COEFF_BOUND, K_POLY_DIV_STEP, K_RECOMBINE, NO_VALUE};
use riftmaths::value::*;

fn run(f: &str) -> Solved {
    solve(OP_POLY_FACTOR, f, "", &limits_for(OP_POLY_FACTOR))
}

/// (factors, multiplicities, c) as text, after asserting the call computed, the whole trace's verdict is `want`, and no error row.
fn fac_v(f: &str, want: u8) -> [String; 3] {
    let s = run(f);
    assert_eq!(s.calls.status[0], ERR_NONE, "{f}: {}", answer_text(&s));
    assert_eq!(verdict(&s), want, "{f}: {}", answer_text(&s));
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), want, "{f}");
    assert!(!s.trace.kind.contains(&K_ERROR), "{f}: an error row");
    let t = |v: u32| value_text(&s.arena, v);
    [t(s.calls.result[0]), t(s.calls.aux[0][0]), t(s.calls.aux[0][1])]
}

fn fac(f: &str) -> [String; 3] {
    fac_v(f, V_PASS)
}

/// On Yun's path the nested `POLY_SQFREE` nests `POLY_GCD`, so the trace is at best divisor-checked so the trace is at best divisor-checked; the call passes.
fn fac_yun(f: &str) -> [String; 3] {
    let s = run(f);
    assert_eq!(s.calls.status[0], ERR_NONE, "{f}: {}", answer_text(&s));
    assert_eq!(verdict(&s), V_PASS, "{f}");
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_DIVISOR_CHECKED, "{f}");
    let t = |v: u32| value_text(&s.arena, v);
    [t(s.calls.result[0]), t(s.calls.aux[0][0]), t(s.calls.aux[0][1])]
}

fn three(l: &str, m: &str, c: &str) -> [String; 3] {
    [l.to_string(), m.to_string(), c.to_string()]
}

fn judge(f: &str, factors: &[&str], mults: &[&str], c: &str) -> u8 {
    let mut a = arena_new();
    let fx = parse_poly(&mut a, f).unwrap();
    let fs: Vec<u32> = factors.iter().map(|t| parse_poly(&mut a, t).unwrap()).collect();
    let ms: Vec<u32> = mults.iter().map(|t| push_text(&mut a, t).unwrap()).collect();
    let fl = push_list(&mut a, &fs);
    let ml = push_list(&mut a, &ms);
    let cx = push_text(&mut a, c).unwrap();
    check_call(OP_POLY_FACTOR, [fx, NO_VALUE, NO_VALUE], fl, [ml, cx, NO_VALUE, NO_VALUE], ERR_NONE, &a)
}

/// The engine's status; asserts the checker accepts its refusal or rejects a fabricated one.
fn agree(f_text: &str) -> u8 {
    let mut a = arena_new();
    let f = parse_poly(&mut a, f_text).unwrap_or_else(|e| panic!("{f_text}: {e}"));
    let fabricated = check_call(OP_POLY_FACTOR, [f, NO_VALUE, NO_VALUE], NO_VALUE, [NO_VALUE; 4], ERR_TOO_LARGE, &a);
    let (mut t, mut calls) = (trace_new(), calls_new());
    riftmaths::engine::call(OP_POLY_FACTOR, [f, NO_VALUE, NO_VALUE], &mut a, &mut t, &mut calls, &DEFAULT_LIMITS);
    let status = *calls.status.last().unwrap();
    if status == ERR_TOO_LARGE {
        assert_ne!(fabricated, V_WRONG, "the checker should accept the refusal: {f_text}");
    } else {
        assert_eq!(fabricated, V_WRONG, "the checker should reject a refusal the engine did not make: {f_text}");
    }
    status
}

// dense integer polynomials, lowest degree first, for building inputs
fn pmul(x: &[i128], y: &[i128]) -> Vec<i128> {
    let mut out = vec![0i128; x.len() + y.len() - 1];
    for (i, &a) in x.iter().enumerate() {
        for (j, &b) in y.iter().enumerate() {
            out[i + j] += a * b;
        }
    }
    out
}

fn pshift(x: &[i128], a: i128) -> Vec<i128> {
    // x(t + a)
    let mut out = vec![0i128];
    for &c in x.iter().rev() {
        out = pmul(&out, &[a, 1]);
        out[0] += c;
    }
    out
}

fn ptext(x: &[i128]) -> String {
    let mut s = String::new();
    for e in (0..x.len()).rev() {
        let c = x[e];
        if c == 0 {
            continue;
        }
        let (neg, m) = (c < 0, c.unsigned_abs());
        if s.is_empty() {
            if neg {
                s.push('-');
            }
        } else {
            s.push_str(if neg { " - " } else { " + " });
        }
        let mono = match e {
            0 => String::new(),
            1 => "x".to_string(),
            _ => format!("x^{e}"),
        };
        if m != 1 || e == 0 {
            s.push_str(&m.to_string());
        }
        s.push_str(&mono);
    }
    s
}

#[test]
fn products_split_and_pass() {
    assert_eq!(fac("x^2 - 1"), three("[x - 1, x + 1]", "[1, 1]", "1"));
    assert_eq!(fac("x^4 + 4"), three("[x^2 - 2x + 2, x^2 + 2x + 2]", "[1, 1]", "1"));
    assert_eq!(fac("6x^2 - x - 2"), three("[2x + 1, 3x - 2]", "[1, 1]", "1"));
    assert_eq!(fac("x^3 - x"), three("[x - 1, x, x + 1]", "[1, 1, 1]", "1"));
    assert_eq!(answer_text(&run("2x^2 - 2")), "factors 2 · (x - 1) · (x + 1)");
    // irreducible over Q though reducible mod every prime: answered whole, proved by Eisenstein (x⁴ + 1) or left unproved (S₂)
    assert_eq!(fac("x^4 + 1"), three("[x^4 + 1]", "[1]", "1"));
    assert_eq!(fac_v("x^4 - 10x^2 + 1", V_IRRED_UNPROVED), three("[x^4 - 10x^2 + 1]", "[1]", "1"));
    // three irreducibles of degrees 2, 3, 4 (x⁴ + x + 1 is irreducible mod 2, so over Q)
    let f = pmul(&pmul(&[-2, 0, 1], &[-3, 0, 0, 1]), &[1, 1, 0, 0, 1]);
    assert_eq!(fac(&ptext(&f)), three("[x^2 - 2, x^3 - 3, x^4 + x + 1]", "[1, 1, 1]", "1"));
}

#[test]
fn the_yun_path() {
    // not square-free: the shortcut fails, a nested POLY_SQFREE runs, each part is factored with its multiplicity
    assert_eq!(fac_yun("x^4 + 2x^2 + 1"), three("[x^2 + 1]", "[2]", "1"));
    assert_eq!(fac_yun("x^3 - x^2 - x + 1"), three("[x - 1, x + 1]", "[2, 1]", "1"));
    // square-free over Q but not mod 3, 5 or 7 (disc = −420): since the shortcut tries all 24 scan primes it is
    // square-free mod 11 and takes the square-free path; with K = 3 it went to Yun's
    assert_eq!(fac("x^2 + 105"), three("[x^2 + 105]", "[1]", "1"));
    // above the Yun cap (5 digits: 9), refused and restated; at the cap, answered
    let cap = factor_yun_cap(1, false);
    let at = pmul(&pmul(&[1, 0, 1], &[1, 0, 1]), &vec![1i128; cap as usize - 3]);
    assert_eq!(agree(&ptext(&at)), ERR_NONE, "{}", ptext(&at));
    let over = pmul(&pmul(&[1, 0, 1], &[1, 0, 1]), &vec![1i128; cap as usize - 2]);
    assert_eq!(agree(&ptext(&over)), ERR_TOO_LARGE, "{}", ptext(&over));
}

fn pw(b: u128, mut e: u128, m: u128) -> u128 {
    let (mut b, mut y) = (b % m, 1u128);
    while e > 0 {
        if e & 1 == 1 {
            y = y * b % m;
        }
        b = b * b % m;
        e >>= 1;
    }
    y
}

/// L = 3·5·…·53 and c = t·59·61·67·71·73: L·x² + c has only 79, 83, 89 and 97 good below 100, and t is the least making −c·L a
/// square mod each of them (t coprime to L), so it splits there (r = 2) and the early exit at r = 1 never comes.
fn few_good() -> Vec<i128> {
    let l: i128 = [3i128, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].iter().product();
    let q: i128 = [59i128, 61, 67, 71, 73].iter().product();
    let t = (1i128..)
        .find(|&t| {
            // t shares no prime with L, so the content step leaves L whole
            [3i128, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].iter().all(|&d| t % d != 0)
                && [79u128, 83, 89, 97].iter().all(|&p| {
                let v = ((-(t * q) % p as i128 + p as i128) as u128 * (l as u128 % p)) % p;
                v != 0 && pw(v, (p - 1) / 2, p) == 1
            })
        })
        .unwrap();
    vec![t * q, 0, l]
}

/// (x − 1)…(x − 7) times the first `m` monic quadratics irreducible mod 7 (coefficients 0 … 6, so irreducible over Q too):
/// square-free mod 7, so the shortcut passes; at 7 the factor count is 7 + m, and at every other good prime at least that, so the
/// chosen r is exactly 7 + m.
fn r_exact(m: usize) -> Vec<i128> {
    let quads: Vec<[i128; 3]> = (0..7i128)
        .flat_map(|b| (0..7i128).map(move |c| [c, b, 1]))
        .filter(|q| {
            let disc = ((q[1] * q[1] - 4 * q[0]) % 7 + 7) % 7;
            disc != 0 && ![1, 2, 4].contains(&disc)
        })
        .collect();
    let mut f = (1..=7).fold(vec![1i128], |acc, i| pmul(&acc, &[-i, 1]));
    for q in &quads[..m] {
        f = pmul(&f, q);
    }
    f
}

#[test]
fn refusals_are_restated_on_both_paths() {
    // fewer than 5 good primes below 100, on Yun's path as one part (the shortcut fails at 59, 61, 67)
    let f = few_good();
    assert_eq!(agree(&ptext(&f)), ERR_TOO_LARGE);
    // the same part inside a non-square-free input: the refusal arises inside a part, restated by the checker's own decomposition
    let g = pmul(&f, &[1, 2, 1]);
    assert_eq!(agree(&ptext(&g)), ERR_TOO_LARGE);
    // the prime cap at the scan: every prime row is below 100, and 97 is reached
    let s = run(&ptext(&f));
    let ps: Vec<u32> = (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == K_FACTOR_PRIME).map(|i| s.trace.ins[i][0]).collect();
    assert!(ps.iter().all(|&p| p < 100), "{ps:?}");
    assert!(ps.contains(&97), "{ps:?}");
    // r = FACTOR_MAX_R (16) is answered, r + 1 refused, both restated
    assert_eq!(agree(&ptext(&r_exact(9))), ERR_NONE);
    assert_eq!(agree(&ptext(&r_exact(10))), ERR_TOO_LARGE);
    // ∏(x − i), n = 12: not square-free mod 3, 5, 7 or 11, but square-free mod 13, so with K = 24 it is answered (with K = 3 it was
    // refused by the Yun cap)
    let prod = (1..=12).fold(vec![1i128], |acc, i| pmul(&acc, &[-i, 1]));
    assert_eq!(agree(&ptext(&prod)), ERR_NONE);
    // answered inputs: a fabricated refusal is wrong
    for f in ["x^2 - 1", "x^4 + 4", "x^4 + 2x^2 + 1", "x^2 + 105", "x^4 - 10x^2 + 1"] {
        assert_eq!(agree(f), ERR_NONE, "{f}");
    }
}

#[test]
fn the_coarse_rows_and_the_traced_divisions() {
    // r = 12 (7 linears, 5 quadratics): Hensel rows, recombination rows, each division traced under its row
    let f = r_exact(5);
    let s = run(&ptext(&f));
    assert_eq!(s.calls.status[0], ERR_NONE);
    assert_eq!(check_trace(&s.arena, &s.trace, &s.calls), V_PASS);
    let rows = |k: u16| (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == k).collect::<Vec<_>>();
    assert!(!rows(K_HENSEL_STEP).is_empty());
    let rec = rows(K_RECOMBINE);
    assert_eq!(rec.iter().filter(|&&i| s.trace.ins[i][2] == 3).count(), 11, "11 accepted, the last factor is the rest");
    for &i in rec.iter().filter(|&&i| s.trace.ins[i][2] >= 2) {
        assert!(
            (i + 1..s.trace.kind.len()).any(|j| s.trace.parent[j] == i as u32 && s.trace.kind[j] == K_POLY_DIV_STEP),
            "a trial division is traced under its recombination row"
        );
    }
    // a failed trial division (outcome 2) is shown and checked: S₂ = x⁴ − 10x² + 1 times shifts, searched over a few inputs
    let mut shown = false;
    for f in ["x^4 - 10x^2 + 1", "x^4 + 64", "x^4 - 4x^2 + 16", "x^6 + 108", "x^4 + 324", "x^6 - 2", "x^8 + 16"] {
        let s = run(f);
        if s.calls.status[0] != ERR_NONE {
            continue;
        }
        assert_ne!(check_trace(&s.arena, &s.trace, &s.calls), V_WRONG, "{f}");
        for i in 0..s.trace.kind.len() {
            if s.trace.kind[i] == K_RECOMBINE && s.trace.ins[i][2] == 2 {
                assert!((i + 1..s.trace.kind.len()).any(|j| s.trace.parent[j] == i as u32 && s.trace.kind[j] == K_POLY_DIV_STEP));
                shown = true;
            }
        }
    }
    assert!(shown, "no failed trial division among the probes");
}

#[test]
fn regression_m1_a_reducible_factor_left_whole_is_six_not_wrong() {
    // (x² + 2)(x² + 3) returned whole: no rational root, degree 4, so verdict 6
    assert_eq!(judge("x^4 + 5x^2 + 6", &["x^4 + 5x^2 + 6"], &["1"], "1"), V_IRRED_UNPROVED);
    // S₃·S₃(x + 1) returned whole at degree 16
    let s3: Vec<i128> = vec![576, 0, -960, 0, 352, 0, -40, 0, 1];
    let p = pmul(&s3, &pshift(&s3, 1));
    let t = ptext(&p);
    assert_eq!(judge(&t, &[&t], &["1"], "1"), V_IRRED_UNPROVED);
    // and V_WRONG where the checker can show reducibility: a rational root, a reducible quadratic
    assert_eq!(judge("x^4 - 1", &["x^4 - 1"], &["1"], "1"), V_WRONG);
    assert_eq!(judge("x^2 - 4x + 3", &["x^2 - 4x + 3"], &["1"], "1"), V_WRONG);
}

#[test]
fn replay_is_identical() {
    for f in ["x^4 + 4", "x^4 + 2x^2 + 1", "6x^2 - x - 2", "x^4 - 10x^2 + 1"] {
        let (s1, s2) = (run(f), run(f));
        assert_eq!(trace_id(&s1.arena, &s1.trace, &s1.calls), trace_id(&s2.arena, &s2.trace, &s2.calls), "{f}");
    }
}

// ---------------------------------------------------------------- The comparison by construction
//
// Inputs are products of factors whose irreducibility over Q is proved where they are generated, without the engine:
// - linears a·x + b, gcd(a, b) = 1;
// - quadratics x² + b·x + c whose discriminant b² − 4c is negative (no real root, so none rational, and a quadratic with no rational
// root is irreducible);
// - Eisenstein polynomials at 2: monic, every lower coefficient even, the constant ≡ 2 mod 4 (Eisenstein's criterion);
// - x⁴ + 1 and (x + 1)⁴ + 1 (Eisenstein at 2 after x → x + 1, resp. as written after x → x − 1), Φ₉ = x⁶ + x³ + 1 (Eisenstein at 3
// after x → x + 1), Φ₁₂ = x⁴ − x² + 1 (irreducible as a cyclotomic polynomial);
// - S₂ = x⁴ − 10x² + 1 and S₂(x + 1) (Swinnerton-Dyer: irreducible, the minimal polynomials of √2 + √3 and √2 + √3 − 1).
// So the true factor list is known; the engine's list must equal it as a multiset, at verdict 0, or 6 where a factor is one the
// checker cannot prove (Φ₁₂, S₂).

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

/// A monic Eisenstein polynomial at 2 of degree n: lower coefficients 2·(−3 … 3), the constant 2·odd.
fn eisenstein(s: &mut u64, n: usize) -> Vec<i128> {
    let mut v: Vec<i128> = (0..n).map(|_| 2 * (lcg(s) % 7) as i128 - 6).collect();
    v[0] = 2 * (2 * (lcg(s) % 3) as i128 + 1) * if lcg(s) % 2 == 0 { 1 } else { -1 };
    v.push(1);
    v
}

/// The engine's (factor text, multiplicity) multiset for f, and its trace verdict.
fn engine_factors(f: &[i128]) -> (Vec<(String, String)>, u8, u8) {
    let s = run(&ptext(f));
    assert_eq!(s.calls.status[0], ERR_NONE, "{}: {}", ptext(f), answer_text(&s));
    let fl = list_items(&s.arena, s.calls.result[0]).to_vec();
    let ml = list_items(&s.arena, s.calls.aux[0][0]).to_vec();
    let mut out: Vec<(String, String)> = fl.iter().zip(ml.iter()).map(|(&x, &m)| (value_text(&s.arena, x), value_text(&s.arena, m))).collect();
    out.sort();
    (out, verdict(&s), check_trace(&s.arena, &s.trace, &s.calls))
}

fn expected(factors: &[(Vec<i128>, u32)]) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = factors.iter().map(|(f, m)| (ptext(f), m.to_string())).collect();
    out.sort();
    out
}

fn product(factors: &[(Vec<i128>, u32)]) -> Vec<i128> {
    let mut f = vec![1i128];
    for (g, m) in factors {
        for _ in 0..*m {
            f = pmul(&f, g);
        }
    }
    f
}

#[test]
fn regression_h1_an_irreducible_factor_above_half_beside_a_reducible_cofactor() {
    // A₉·(x⁴ + 1)·((x + 1)⁴ + 1), A₉ Eisenstein of degree 9 > 17/2: before fix (a) the engine returned the cofactor whole
    let q1: Vec<i128> = vec![1, 0, 0, 0, 1];
    let q2: Vec<i128> = vec![2, 4, 6, 4, 1];
    let mut seed = 20261203u64;
    for case in 0..8 {
        let a9 = eisenstein(&mut seed, 9);
        let fs = vec![(a9, 1u32), (q1.clone(), 1), (q2.clone(), 1)];
        let (got, v, _) = engine_factors(&product(&fs));
        assert_eq!(got, expected(&fs), "case {case}: {}", ptext(&product(&fs)));
        assert_eq!(v, V_PASS, "case {case}");
    }
    // A₁₁·S₂·S₂(x + 1): equal, at 6 for the S₂ factors
    let s2: Vec<i128> = vec![1, 0, -10, 0, 1];
    for case in 0..4 {
        let a11 = eisenstein(&mut seed, 11);
        let fs = vec![(a11, 1u32), (s2.clone(), 1), (pshift(&s2, 1), 1)];
        let (got, v, _) = engine_factors(&product(&fs));
        assert_eq!(got, expected(&fs), "case {case}: {}", ptext(&product(&fs)));
        assert_eq!(v, V_IRRED_UNPROVED, "case {case}");
    }
}

#[test]
fn the_comparison_by_construction() {
    // one case of every family above, products of 2-6 proven factors; a few with repeats (Yun's path)
    let mut seed = 7u64;
    let lin = |s: &mut u64| -> Vec<i128> {
        loop {
            let (a, b) = (1 + (lcg(s) % 4) as i128, (lcg(s) % 11) as i128 - 5);
            let g = (1..=a).rev().find(|d| a % d == 0 && b % d == 0).unwrap();
            if g == 1 {
                return vec![b, a];
            }
        }
    };
    let quad = |s: &mut u64| -> Vec<i128> {
        loop {
            let (b, c) = ((lcg(s) % 7) as i128 - 3, (lcg(s) % 9) as i128 + 1);
            if b * b - 4 * c < 0 {
                return vec![c, b, 1];
            }
        }
    };
    let fixed: Vec<(Vec<i128>, bool)> = vec![
        (vec![1, 0, 0, 0, 1], true),
        (vec![2, 4, 6, 4, 1], true),
        (vec![1, 0, 0, 1, 0, 0, 1], true),
        (vec![1, 0, -1, 0, 1], false),
        (vec![1, 0, -10, 0, 1], false),
        (pshift(&[1, 0, -10, 0, 1], 1), false),
    ];
    let mut checked = 0;
    for case in 0..24 {
        let mut fs: Vec<(Vec<i128>, u32)> = Vec::new();
        let mut provable = true;
        let k = 2 + case % 5;
        for j in 0..k {
            let g = match (case + j) % 4 {
                0 => lin(&mut seed),
                1 => quad(&mut seed),
                2 => {
                    let n = 3 + (lcg(&mut seed) % 5) as usize;
                    eisenstein(&mut seed, n)
                }
                _ => {
                    let (g, p) = fixed[(lcg(&mut seed) % 6) as usize].clone();
                    provable &= p;
                    g
                }
            };
            if fs.iter().any(|(h, _)| *h == g) {
                continue;
            }
            let m = if case % 6 == 5 && j == 0 { 2 } else { 1 };
            fs.push((g, m));
        }
        let f = product(&fs);
        let s = run(&ptext(&f));
        if s.calls.status[0] == ERR_TOO_LARGE {
            // over a cap (the checker restates it); not a comparison
            assert_eq!(agree(&ptext(&f)), ERR_TOO_LARGE);
            continue;
        }
        let (got, v, _) = engine_factors(&f);
        assert_eq!(got, expected(&fs), "case {case}: {}", ptext(&f));
        if provable {
            assert_eq!(v, V_PASS, "case {case}");
        } else {
            assert!(v == V_PASS || v == V_IRRED_UNPROVED, "case {case}: {v}");
        }
        checked += 1;
    }
    assert!(checked >= 18, "only {checked} compared");
}

#[test]
fn regression_m2_the_refusals_of_k3_are_answered() {
        // the shapes of nine refusals: square-free over Z, not square-free mod the first 3 usable primes, so put on Yun's caps
    // with K = 3; with K = 24 the shortcut finds a square-free prime (11-37) and they are answered on the square-free path
    for n in [8i128, 12, 16] {
        let fs: Vec<(Vec<i128>, u32)> = (1..=n).map(|i| (vec![-i, 1], 1)).collect();
        let (got, v, t) = engine_factors(&product(&fs));
        assert_eq!(got, expected(&fs), "n = {n}");
        assert_eq!((v, t), (V_PASS, V_PASS), "n = {n}");
    }
    let s3: Vec<i128> = vec![576, 0, -960, 0, 352, 0, -40, 0, 1];
    let fs = vec![(s3.clone(), 1u32), (pshift(&s3, 1), 1)];
    let (got, v, _) = engine_factors(&product(&fs));
    assert_eq!(got, expected(&fs));
    assert_eq!(v, V_IRRED_UNPROVED, "S₃ is irreducible but not provable by the checker's tests");
}

// ---------------------------------------------------------------- The coefficient bound
//
// More proven factors for the comparison: the Swinnerton-Dyer polynomials S₃ (√2 + √3 + √5), S₄ (… + √7) and SD(2, 3, 7),
// irreducible as minimal polynomials of a sum of square roots of distinct primes, and their shifts; Φ₂₄ = x⁸ − x⁴ + 1, irreducible as
// a cyclotomic polynomial; Eisenstein polynomials at 3 with lc 5 or 7 (3 ∤ lc, 3 | the rest, 9 ∤ the constant 3u, u in {1, 2, 4},
// so primitive too).

/// The minimal polynomial of √q₀ + √q₁ + … (distinct primes): S(x) from S'(x ± √q), S' over the first primes.
fn sd_of(qs: &[i128]) -> Vec<i128> {
    let mut s: Vec<i128> = vec![-qs[0], 0, 1];
    for &q in &qs[1..] {
        // S'(x + y) = A(x) + y·B(x) with y² = q; the product with its conjugate is A² − q·B²
        let n = s.len() - 1;
        let (mut a, mut b) = (vec![0i128; n + 1], vec![0i128; n + 1]);
        for (j, &c) in s.iter().enumerate() {
            let mut binom = 1i128;
            for i in 0..=j {
                let t = c * binom * q.pow((i / 2) as u32);
                if i % 2 == 0 {
                    a[j - i] += t;
                } else {
                    b[j - i] += t;
                }
                binom = binom * (j - i) as i128 / (i + 1) as i128;
            }
        }
        let (a2, b2) = (pmul(&a, &a), pmul(&b, &b));
        s = a2.iter().zip(b2.iter()).map(|(x, y)| x - q * y).collect();
        while s.last() == Some(&0) {
            s.pop();
        }
    }
    s
}

fn trim(mut v: Vec<i128>) -> Vec<i128> {
    while v.len() > 1 && v.last() == Some(&0) {
        v.pop();
    }
    v
}

/// An Eisenstein polynomial at 3 of degree n with lc 5 or 7.
fn eisenstein3(s: &mut u64, n: usize) -> Vec<i128> {
    let mut v: Vec<i128> = (0..n).map(|_| 3 * ((lcg(s) % 5) as i128 - 2)).collect();
    v[0] = 3 * [1i128, 2, 4][(lcg(s) % 3) as usize] * if lcg(s) % 2 == 0 { 1 } else { -1 };
    v.push(if lcg(s) % 2 == 0 { 5 } else { 7 });
    v
}

#[test]
fn the_comparison_with_special_factors() {
    let s3 = sd_of(&[2, 3, 5]);
    let s4 = sd_of(&[2, 3, 5, 7]);
    let sd237 = sd_of(&[2, 3, 7]);
    let phi24: Vec<i128> = vec![1, 0, 0, 0, -1, 0, 0, 0, 1];
    let sh = |f: &Vec<i128>, a: i128| trim(pshift(f, a));
    let mut seed = 24u64;
    let mut cases: Vec<Vec<(Vec<i128>, u32)>> = vec![
        vec![(s3.clone(), 1)],
        vec![(sh(&s3, 1), 1)],
        vec![(s4.clone(), 1)],
        vec![(sh(&s4, -1), 1)],
        vec![(phi24.clone(), 1)],
        vec![(sh(&phi24, 1), 1)],
        vec![(s3.clone(), 1), (sh(&s3, 1), 1)],
        vec![(s3.clone(), 1), (sh(&phi24, 1), 1)],
        vec![(s3.clone(), 1), (sh(&s3, 1), 1), (sh(&s3, 2), 1)],
        vec![(s3.clone(), 1), (phi24.clone(), 1), (sd237.clone(), 1)],
        vec![(s4.clone(), 1), (sh(&s3, 1), 1)],
    ];
        // The costliest shape: an Eisenstein factor beside Φ₂₄ and S₃; and Eisenstein factors with lc ≠ 1 beside small ones
    for n in [5usize, 8, 12] {
        cases.push(vec![(eisenstein3(&mut seed, n), 1), (phi24.clone(), 1), (s3.clone(), 1)]);
    }
    for n in [3usize, 4, 6] {
        cases.push(vec![(eisenstein3(&mut seed, n), 1), (vec![-1, 2], 1), (vec![3, 1, 1], 1)]);
    }
    let mut compared = 0;
    for (k, fs) in cases.iter().enumerate() {
        let f = trim(product(fs));
        let s = run(&ptext(&f));
        if s.calls.status[0] == ERR_TOO_LARGE {
            assert_eq!(agree(&ptext(&f)), ERR_TOO_LARGE, "case {k}");
            continue;
        }
        let (got, v, t) = engine_factors(&f);
        assert_eq!(got, expected(fs), "case {k}: {}", ptext(&f));
        assert!(v == V_PASS || v == V_IRRED_UNPROVED, "case {k}: verdict {v}");
        assert_ne!(t, V_WRONG, "case {k}");
        compared += 1;
    }
    assert!(compared >= 14, "only {compared} of {} compared", cases.len());
}

#[test]
fn b5_6_the_coefficient_bound_drops_are_traced_and_checked() {
    // S₄ (r = 8 at every prime): its false candidates pass the constant-term test and are dropped by the bound, one
    // `K_COEFF_BOUND` row (pos 0) under each `K_RECOMBINE` row of outcome 4
    let s4 = sd_of(&[2, 3, 5, 7]);
    let s = run(&ptext(&s4));
    assert_eq!(s.calls.status[0], ERR_NONE);
    let t0 = check_trace(&s.arena, &s.trace, &s.calls);
    assert_ne!(t0, V_WRONG);
    let drops: Vec<usize> = (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == K_COEFF_BOUND).collect();
    assert!(!drops.is_empty(), "S₄ has candidates past the bound");
    for &i in &drops {
        let par = s.trace.parent[i] as usize;
        assert_eq!((s.trace.kind[par], s.trace.ins[par][2], s.trace.pos[i]), (K_RECOMBINE, 4, 0));
        assert_ne!(s.trace.ins[i][0], NO_VALUE);
    }
    assert_eq!(
        drops.len(),
        (0..s.trace.kind.len()).filter(|&i| s.trace.kind[i] == K_RECOMBINE && s.trace.ins[i][2] == 4).count(),
        "one drop row per outcome-4 subset"
    );
    // a wrong bound, a coefficient not past it, and a drop moved off its outcome are each caught
    let i = drops[0];
    let mut bad = run(&ptext(&s4));
    bad.trace.outs[i][1] = bad.trace.outs[i][0];
    assert_eq!(check_trace(&bad.arena, &bad.trace, &bad.calls), V_WRONG, "a bound not the checker's");
    let mut bad = run(&ptext(&s4));
    bad.trace.outs[i][0] = bad.trace.outs[i][1];
    assert_eq!(check_trace(&bad.arena, &bad.trace, &bad.calls), V_WRONG, "a coefficient equal to the bound is not past it");
    let mut bad = run(&ptext(&s4));
    let par = bad.trace.parent[i] as usize;
    bad.trace.ins[par][2] = 2;
    assert_eq!(check_trace(&bad.arena, &bad.trace, &bad.calls), V_WRONG, "a drop under a row that says divided");
    let mut bad = run(&ptext(&s4));
    bad.trace.ins[i][1] += 1;
    assert_eq!(check_trace(&bad.arena, &bad.trace, &bad.calls), V_WRONG, "the bound of another degree");
}

// ---------------------------------------------------------------- The links the checker ties: the early stop's tests are in
// `poly::early_stop`, where the test-only switch exists.

#[test]
fn b5_7_each_recombination_row_carries_its_h_tied_to_the_input() {
    let s4 = sd_of(&[2, 3, 5, 7]);
    let base = run(&ptext(&s4));
    let tr = &base.trace;
    let drops: Vec<usize> = (0..tr.kind.len()).filter(|&i| tr.kind[i] == K_COEFF_BOUND && tr.pos[i] == 0).collect();
    assert!(!drops.is_empty());
    let recs: Vec<usize> = (0..tr.kind.len()).filter(|&i| tr.kind[i] == K_RECOMBINE).collect();
    assert!(recs.iter().all(|&i| tr.outs[i][1] != NO_VALUE), "every subset row carries h");
    let wrong = |f: &dyn Fn(&mut Solved)| {
        let mut b = run(&ptext(&s4));
        f(&mut b);
        check_trace(&b.arena, &b.trace, &b.calls)
    };
    let i = drops[0];
    // An outcome-4 subset without its evidence row
    assert_eq!(wrong(&|b| b.trace.kind[i] = K_HENSEL_STEP), V_WRONG, "a drop without its row");
    // The drop row's h must be its subset's h, and the subset's h the input's part
    // a polynomial of h's degree that is not S₄ (so only the links, not the degree checks, can catch it)
    let other = |b: &mut Solved| parse_poly(&mut b.arena, "x^16 + 3").unwrap();
    assert_eq!(wrong(&|b| b.trace.ins[i][2] = other(b)), V_WRONG, "a drop row naming another polynomial");
    assert_eq!(
        wrong(&|b| {
            let v = other(b);
            for &r in &recs {
                b.trace.outs[r][1] = v;
            }
            for j in 0..b.trace.kind.len() {
                if b.trace.kind[j] == K_COEFF_BOUND {
                    b.trace.ins[j][2] = v;
                }
            }
        }),
        V_WRONG,
        "every h replaced by a polynomial that is not the input's part"
    );
    assert_eq!(wrong(&|b| b.trace.outs[recs[recs.len() - 1]][1] = other(b)), V_WRONG, "h changed after a subset not accepted");
    // the degree of a pre-test drop stays coarse, but never more than half of h
    assert_eq!(wrong(&|b| b.trace.ins[i][1] = 9), V_WRONG, "a candidate of degree 9 in a degree-16 h");
}

// ---------------------------------------------------------------- A run cut short by the step cap is never V_WRONG

#[test]
fn a_step_capped_run_is_never_wrong() {
    // S₄ cut at every row from its first subset on (its 16 drop rows included), and a splitting input likewise
    for (f, drops) in [(ptext(&sd_of(&[2, 3, 5, 7])), 16usize), ("x^4 + 4".to_string(), 0)] {
        let full = run(&f);
        let tr = &full.trace;
        let first = tr.kind.iter().position(|&k| k == K_RECOMBINE).unwrap();
        assert_eq!(tr.kind.iter().filter(|&&k| k == K_COEFF_BOUND).count(), drops, "{f}");
        let mut wrong = Vec::new();
        for cap in first..tr.kind.len() {
            let lim = riftmaths::engine::Limits { max_steps: cap as u32, ..DEFAULT_LIMITS };
            let s = solve(OP_POLY_FACTOR, &f, "", &lim);
            assert_ne!(s.calls.status[0], ERR_NONE, "{f}: cut at {cap}");
            if check_trace(&s.arena, &s.trace, &s.calls) == V_WRONG {
                wrong.push(cap);
            }
        }
        assert!(wrong.is_empty(), "{f}: {} of {} cuts judged V_WRONG: {wrong:?}", wrong.len(), tr.kind.len() - first);
    }
}
