//! The polynomial problem generator and its gate.

use riftmaths::check::Big;
use riftmaths::gate::*;
use riftmaths::gen::poly::*;
use riftmaths::poly::run_text;
use riftmaths::run::limits_for;
use riftmaths::tools::*;

fn p(cs: &[i64]) -> Poly {
    cs.iter().map(|&c| Big::of_i64(c)).collect()
}

#[test]
fn polynomials_are_written_as_the_engine_writes_them() {
    for (cs, d, want) in [
        (&[][..], 1, "0"),
        (&[-3], 1, "-3"),
        (&[1, -1, 0, 5], 1, "5x^3 - x + 1"),
        (&[1, 2, -4], 4, "-x^2 + (1/2)x + 1/4"),
        (&[0, -1], 2, "-(1/2)x"),
    ] {
        assert_eq!(poly_text(&p(cs), &Big::of_i64(d)), want);
        assert!(run_text(want, &limits_for(OP_POLY_ADD)).is_ok());
    }
    let big = Big::of_digits(&[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]);
    assert_eq!(poly_text(&vec![big], &Big::of_i64(1)), "300000000000");
}

#[test]
fn roots_are_counted_by_signs() {
    let at = |n, d| (Big::of_i64(n), Big::of_i64(d));
    let two = p(&[-2, 0, 1]); // x² − 2
    for (a, b, n) in [(at(-2, 1), at(2, 1), 2), (at(0, 1), at(3, 2), 1), (at(2, 1), at(3, 1), 0), (at(-1, 1), at(1, 1), 0)] {
        assert_eq!(roots_between(&two, &a, &b), n);
    }
    assert_eq!((real_roots(&two), real_roots(&p(&[1, 0, 1])), real_roots(&p(&[1, 2]))), (2, 0, 1));
    assert_eq!(roots_between(&p(&[1, 2]), &at(-1, 1), &at(0, 1)), 1); // −1/2
    assert_eq!(roots_between(&p(&[-1, 0, -1]), &at(-9, 1), &at(9, 1)), 0);
}

/// Every draw asks for the highest degree of its kind at least once in four, and each group's stream is its own.
#[test]
fn draws_are_spread_as_registered() {
    for op in POLY_GROUPS {
        for tier in TIERS {
            let mut s = Stream::new(1, op, tier);
            let mut n = [[0u32; 2]; 4];
            let mut texts = Vec::new();
            for _ in 0..100 {
                let p = s.next(None);
                n[p.kind][p.top as usize] += 1;
                texts.push(p.text);
            }
            assert!(n.iter().all(|k| 3 * k[1] >= k[0]), "{} {tier}: {n:?}", tool_name(op));
            let mut again = Stream::new(1, op, tier);
            assert!(texts.iter().all(|t| *t == again.next(None).text));
        }
    }
}

/// A small run passes but for the rare paths, and its ID never changes: the same in debug and release builds.
#[test]
fn a_small_run_is_pinned() {
    let r = run_gate(1, 4, &POLY_GROUPS, |j| assert_eq!(j.fault, None, "{} {} {}", tool_name(j.op), j.tier, j.problem.text));
    assert!(r.groups.iter().all(|g| g.answered == 4));
    assert_eq!(r.run_id, "cfc291902c900a41f04ee0de43dae41baf4401dae4147cb1d95d484023801acb");
}

/// Development runs (seeds 1 to 99): `cargo test -p riftmaths --release --test poly_gate develop -- --ignored --nocapture`, with
/// `GATE_SEED`, `GATE_EACH` and `GATE_OP` (an opcode's number, for that group alone).
#[test]
#[ignore]
fn develop() {
    let set = |name: &str, or: u32| std::env::var(name).map_or(or, |v| v.parse().unwrap());
    let (seed, each, op) = (set("GATE_SEED", 2), set("GATE_EACH", 60), set("GATE_OP", 99));
    assert!((1..=99).contains(&seed), "development seeds are 1 to 99: this test prints problems");
    let groups: Vec<u16> = POLY_GROUPS.into_iter().filter(|&g| op == 99 || g as u32 == op).collect();
    let (mut shown, t) = (0, std::time::Instant::now());
    let r = run_gate(seed as u64, each, &groups, |j| {
        if (j.fault.is_some() || j.refused) && shown < 20 {
            shown += 1;
            println!("{:?} {} {}
  want {:?}
  got  {:?}", j.fault, tool_name(j.op), j.problem.text, j.problem.expected, j.run.map(answer));
        }
    });
    println!("{}
{}
{:?}", r.text(), r.failures(each).join("
"), t.elapsed());
}
