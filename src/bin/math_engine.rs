//! Command-line driver. Without a gate flag it generates problems, computes each with a trace,
//! checks each one independently, and prints counts and the run ID. The same flags give the same run ID.
//!
//! math_engine --problems 10000 --seed 1 [--split all|train|validation|sealed]
//! [--show N] [--ids FILE] [--expr]
//! math_engine --poly --seed 1 [--each 240]
//! math_engine --matrix --seed 1 --each 770
//! math_engine --calc --seed 1 --each 1000
//!
//! `--poly` is the poly gate (`gate.rs`): `--each` problems in each of 42 groups. `--matrix` is the matrix gate, with 13 groups, and `--calc`
//! is the calc gate's, with `--each` problems in each of three tiers. They print counts and
//! hashes only, never a problem, and exit with 1 if the gate is not passed.
//!
//! `--show N` prints the first N problems with their summary and full explanation;
//! `--ids FILE` writes "id verdict trace-id" lines; `--expr` generates EVAL_EXPR expression problems
//! instead of the families. Every run prints `render_id`, the SHA-256 of every
//! problem's summary and full explanation in id order, framed as described at `absorb`.

use riftmaths::check::*;
use riftmaths::gen::*;
use riftmaths::render::{render_full, render_summary};
use riftmaths::run::*;
use riftmaths::sha256::Sha256;
use riftmaths::tools::{OP_ADD, OP_EVAL_EXPR};

/// render_id framing. For each problem in id order, the summary and the full
/// rendering are each hashed as an 8-byte big-endian byte count followed by their bytes. So the
/// render_id is SHA-256 of len(summary) summary len(full) full, repeated per problem. A text that
/// shifts across a problem boundary changes a length, so it cannot hash the same unnoticed.
fn absorb(h: &mut Sha256, text: &str) {
    h.update(&(text.len() as u64).to_be_bytes());
    h.update(text.as_bytes());
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut problems = 10_000u32;
    let mut seed = 1u64;
    let mut split = SPLIT_ALL;
    let mut show = 0u32;
    let mut ids: Option<String> = None;
    let mut expr = false;
    let mut poly = false;
    let mut matrix = false;
    let mut calc = false;
    let mut each = 240u32;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--expr" || args[i] == "--poly" || args[i] == "--matrix" || args[i] == "--calc" {
            calc |= args[i] == "--calc";
            expr |= args[i] == "--expr";
            poly |= args[i] == "--poly";
            matrix |= args[i] == "--matrix";
            i += 1;
            continue;
        }
        let v = args.get(i + 1).cloned().unwrap_or_default();
        match args[i].as_str() {
            "--problems" => problems = v.parse().expect("--problems N"),
            "--seed" => seed = v.parse().expect("--seed S"),
            "--split" => {
                split = match v.as_str() {
                    "all" => SPLIT_ALL,
                    "train" => SPLIT_TRAIN,
                    "validation" => SPLIT_VALIDATION,
                    "sealed" => SPLIT_SEALED,
                    _ => panic!("--split all|train|validation|sealed"),
                }
            }
            "--show" => show = v.parse().expect("--show N"),
            "--each" => each = v.parse().expect("--each N"),
            "--ids" => ids = Some(v),
            other => panic!("unknown flag {other}"),
        }
        i += 2;
    }
    if calc {
        let r = riftmaths::gate::calc::run(seed, each, &mut |_, _| {});
        let failures = r.failures();
        println!("calc seed {seed} each {each}\n{}", r.text());
        failures.iter().for_each(|f| println!("FAILED {f}"));
        println!("{}", if failures.is_empty() { "PASSED" } else { "NOT PASSED" });
        std::process::exit(!failures.is_empty() as i32);
    }
    if poly || matrix {
        let r = if matrix {
            riftmaths::gate::matrix::run_all(seed, each)
        } else {
            riftmaths::gate::run_gate(seed, each, &riftmaths::gen::poly::POLY_GROUPS, |_| {})
        };
        let failures = r.failures(each);
        println!("{} seed {seed} each {each}
{}", if matrix { "matrix" } else { "poly" }, r.text());
        failures.iter().for_each(|f| println!("FAILED {f}"));
        println!("{}", if failures.is_empty() { "PASSED" } else { "NOT PASSED" });
        std::process::exit(!failures.is_empty() as i32);
    }
    let p = if expr { generate_expr(seed, problems, split) } else { generate(seed, problems, split) };
    // one run is one family (the generators emit a single family), and `run_problems_with` takes one
    // limit set, so every problem must share the first problem's family limits; a mixed set is a bug
    let family = p.family.first().copied().unwrap_or(if expr { OP_EVAL_EXPR } else { OP_ADD });
    let limits = limits_for(family);
    assert!(p.family.iter().all(|&f| limits_for(f) == limits), "every problem in a run must share its family's limits");
    for k in 0..show.min(problems) as usize {
        let s = solve(p.family[k], &p.a_text[k], &p.b_text[k], &limits);
        println!("problem {k}: {}", p.text[k]);
        print!("summary: {}", render_summary(&s.arena, &s.trace));
        print!("{}", render_full(&s.arena, &s.trace));
        println!();
    }
    // render_id hashes each problem's summary and full rendering in id order, as the run goes, so
    // the text of a 10,000-problem run is never held at once (framing: see `absorb`)
    let mut render = Sha256::new();
    let r = run_problems_with(&p, &limits, |s| {
        absorb(&mut render, &render_summary(&s.arena, &s.trace));
        absorb(&mut render, &render_full(&s.arena, &s.trace));
    });
    let count = |v: u8| r.verdict.iter().filter(|&&x| x == v).count();
    let steps: u64 = r.steps.iter().map(|&x| x as u64).sum();
    let generator = if expr { " generator expr" } else { "" };
    println!("problems {problems} seed {seed} split {split}{generator}");
    println!(
        "pass {} residue_checked {} divisor_checked {} irred_unproved {} wrong {} error_confirmed {} error_unchecked {}",
        count(V_PASS),
        count(V_RESIDUE_CHECKED),
        count(V_DIVISOR_CHECKED),
        count(V_IRRED_UNPROVED),
        count(V_WRONG),
        count(V_ERROR_CONFIRMED),
        count(V_ERROR_UNCHECKED)
    );
    // Every problem has exactly one of the seven verdicts. "divisor-checked" was added for a trace tally,
    // and "irred-unproved" for POLY_FACTOR. Run verdicts are top-level today, so the divisor_checked count reads 0 until a gate tallies `check_trace`.
    let counted = count(V_PASS)
        + count(V_RESIDUE_CHECKED)
        + count(V_DIVISOR_CHECKED)
        + count(V_IRRED_UNPROVED)
        + count(V_WRONG)
        + count(V_ERROR_CONFIRMED)
        + count(V_ERROR_UNCHECKED);
    assert_eq!(counted, r.verdict.len(), "a verdict outside the seven");
    println!("steps {steps} max_steps_per_problem {}", r.steps.iter().max().copied().unwrap_or(0));
    println!("run_id {}", run_id_hex(&r));
    println!("render_id {}", render.finish_hex());
    if let Some(path) = ids {
        std::fs::write(&path, id_lines(&r)).expect("write --ids file");
    }
    if count(V_WRONG) > 0 {
        for k in 0..r.verdict.len() {
            if r.verdict[k] == V_WRONG {
                println!("WRONG {k}: {} -> {}", p.text[k], r.answer[k]);
            }
        }
        std::process::exit(1);
    }
}
