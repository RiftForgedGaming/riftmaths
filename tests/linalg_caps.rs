//! How close a caller's cases come to the engine's caps (`max_steps` 4,000,000 per
//! trace, `max_digits` 10,000). Added beside `linalg.rs`, which pins the answers; this file pins
//! the cost, so a change that makes the 3 x 3 and 4 x 4 solves expensive fails here and not in a caller.
//! The counts are the length of the trace of one call on a fresh trace.

use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

fn mat(ar: &mut Arena, rows: &[&[&str]]) -> u32 {
    let mut cells: Vec<u32> = Vec::new();
    for r in rows {
        for t in r.iter() {
            cells.push(push_text(ar, t).unwrap());
        }
    }
    push_mat(ar, rows.len() as u32, rows.first().map_or(0, |r| r.len()) as u32, &cells)
}

/// Steps of one call on a fresh trace, and its status.
fn steps(op: u16, build: impl Fn(&mut Arena) -> [u32; 3]) -> (usize, u8) {
    let mut ar = arena_new();
    let (mut tr, mut cl) = (trace_new(), calls_new());
    let args = build(&mut ar);
    let c = call(op, args, &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS) as usize;
    (tr.kind.len(), cl.status[c])
}

const G: [&[&str]; 3] = [&["1048", "94", "124"], &["94", "27", "7"], &["124", "7", "40"]];
const S: [&[&str]; 3] = [&["44", "36", "20"], &["1", "1", "7"], &["1", "12", "1"]];
const G4: [&[&str]; 4] = [&["1048", "94", "124", "100"], &["94", "27", "7", "9"], &["124", "7", "40", "14"], &["100", "9", "14", "10"]];
const S4: [&[&str]; 4] = [&["44", "36", "20"], &["1", "1", "7"], &["1", "12", "1"], &["4", "4", "2"]];

#[test]
fn normal_equations_cases_use_a_small_fraction_of_the_step_cap() {
    let cap = DEFAULT_LIMITS.max_steps as usize;
    let (solve3, st) = steps(OP_MAT_SOLVE, |ar| [mat(ar, &G), mat(ar, &S), NO_VALUE]);
    assert_eq!(st, ERR_NONE);
    let (inv3, st) = steps(OP_INV, |ar| [mat(ar, &G), NO_VALUE, NO_VALUE]);
    assert_eq!(st, ERR_NONE);
    let (solve4, st) = steps(OP_MAT_SOLVE, |ar| [mat(ar, &G4), mat(ar, &S4), NO_VALUE]);
    assert_eq!(st, ERR_NONE);
    let (inv4, st) = steps(OP_INV, |ar| [mat(ar, &G4), NO_VALUE, NO_VALUE]);
    assert_eq!(st, ERR_NONE);
    println!("steps: G solve {solve3}, G inverse {inv3}, 4x4 solve {solve4}, 4x4 inverse {inv4}, cap {cap}");
    for (name, n) in [("3x3 solve", solve3), ("3x3 inverse", inv3), ("4x4 solve", solve4), ("4x4 inverse", inv4)] {
        assert!(n * 20 < cap, "{name}: {n} steps is over 5% of the cap {cap}");
    }
}

/// The 6 x 6 stress matrix of `linalg.rs` (entries up to 1084, determinant 17 digits).
fn six(ar: &mut Arena) -> u32 {
    let mut cells = Vec::new();
    for i in 0..6u64 {
        for j in 0..6u64 {
            let v = ((i * i + 1) * (j + 3) * 211 + (i + 2) * (j * j + 1) * 149 + 7 * i * j + i + 2 * j) % 1100 + 1;
            cells.push(push_text(ar, &v.to_string()).unwrap());
        }
    }
    push_mat(ar, 6, 6, &cells)
}

#[test]
fn six_by_six_inverse_and_determinant_stay_under_a_fifth_of_the_step_cap() {
    let cap = DEFAULT_LIMITS.max_steps as usize;
    let (inv, st) = steps(OP_INV, |ar| [six(ar), NO_VALUE, NO_VALUE]);
    assert_eq!(st, ERR_NONE);
    let (det, st) = steps(OP_DET, |ar| [six(ar), NO_VALUE, NO_VALUE]);
    assert_eq!(st, ERR_NONE);
    println!("steps: 6x6 inverse {inv}, 6x6 determinant {det}, cap {cap}");
    assert!(inv * 5 < cap && det * 5 < cap);
}
