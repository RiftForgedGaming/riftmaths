//! The matrix problem generator and the matrix gate.

use riftmaths::gate::matrix::*;
use riftmaths::gen::matrix::*;
use riftmaths::tools::tool_name;

/// A small run has no fault, and its ID never changes: the same in debug and release builds.
#[test]
fn a_small_run_is_pinned() {
    let r = run_matrix_gate(1, 33, &MAT_GROUPS, &mut |_, _, p, _, fault| assert_eq!(fault, None, "{p:?}"));
    assert!(r.groups.iter().all(|g| g.answered == 33));
    assert_eq!(r.run_id, "a59728fdc2c6d4550fee2d80d7b30bdabcf20d09e1f45570b883066340ec8d5e");
}

/// The table: the sizes, the digits, at least 1 draw in 4 at the largest size and 1 in 8 with fractions.
#[test]
fn problems_fit_their_tier() {
    for group in MAT_GROUPS {
        let new = (35..=37).contains(&group);
        for (tier, (sizes, digits)) in (1..).zip([([8, 6], 1..=1), ([6, 6], 2..=3), ([4, 5], 4..=6)]) {
            let (largest, mut stream, mut top, mut fractions) = (sizes[new as usize], MatStream::new(4, group, tier), 0, 0);
            for _ in 0..240 {
                let p = stream.next(false);
                let size = p.matrices.iter().map(|m| m.len().max(m[0].len())).max().unwrap();
                let cells: Vec<&String> = p.matrices.iter().flatten().flatten().collect();
                let part = |t: &String| t.trim_start_matches('-').split('/').map(str::len).max().unwrap();
                // `MAT_SOLVE` may have up to 3 right-hand sides
                // nor are their digits counted
                let measured = if p.matrices.len() == 2 && p.op == 20 { p.matrices[0].len() * p.matrices[0][0].len() } else { cells.len() };
                assert!(size <= largest.max(3) && (new || digits.contains(&cells[..measured].iter().map(|t| part(t)).max().unwrap())), "{p:?}");
                top += (size >= largest) as u32;
                fractions += cells.iter().any(|t| t.contains('/')) as u32;
            }
            assert!(top >= 60 && fractions >= 30, "{group} {tier}: {top} {fractions}");
        }
    }
}

/// Development runs (seeds 1 to 99):, with
/// `GATE_SEED`, `GATE_EACH` and `GATE_OP` (a group's number, for that group alone).
#[test]
#[ignore]
fn develop() {
    let set = |name: &str, or: u32| std::env::var(name).map_or(or, |v| v.parse().unwrap());
    let (seed, each, op) = (set("GATE_SEED", 2), set("GATE_EACH", 64), set("GATE_OP", 99));
    assert!((1..=99).contains(&seed), "development seeds are 1 to 99: this test prints problems");
    let groups: Vec<u16> = MAT_GROUPS.into_iter().filter(|&g| op == 99 || g as u32 == op).collect();
    let (mut shown, t) = ([0; 300], std::time::Instant::now());
    let r = run_matrix_gate(seed as u64, each, &groups, &mut |group, tier, p, s, fault| {
        let refused = s.calls.status[0] != 0 && p.expected.is_ok();
        if (fault.is_some() || refused) && shown[group as usize] < 4 {
            shown[group as usize] += 1;
            println!("{fault:?} {group} {} tier {tier} {:?} {:?}\n  want {:?}\n  got  {:?}", tool_name(p.op), p.matrices, p.value, p.expected, values(s));
        }
    });
    println!("{}\n{}\n{:?}", r.text(), r.failures(each).join("\n"), t.elapsed());
}
