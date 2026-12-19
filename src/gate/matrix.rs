//! The matrix gate, by the rules of `run_gate`.

use super::*;
use crate::engine::call;
use crate::gen::matrix::{MatProblem, MatStream, MAT_GROUPS};
use crate::run::{solve, Solved};
use crate::value::{arena_new, push_mat, push_text};

const FAULT_INTERVALS: &str = "not the expected number of real roots";

/// Every path of the matrix rows. The rows of a nested `POLY_FACTOR` belong to that call, and are counted in its gate.
pub const PATHS: &[(u16, u32, &str)] = &[
    (K_CALL, 1, "a determinant of 0"),
    (K_CALL, 2, "a matrix of rank 0"),
    (K_CALL, 3, "a rational eigenvalue more than once"),
    (K_CALL, 4, "a factor without rational roots more than once"),
    (K_CALL, 5, "several eigenvectors of one eigenvalue"),
    (K_CALL, 6, "a second call for a factor's real roots"),
    (K_ROW_SWAP, 0, "elimination: rows swapped"),
    (K_BAREISS_UPDATE, 0, "elimination: a cell worked out"),
    (K_PIVOT, 0, "elimination: a pivot"),
    (K_RREF_SCALE, 0, "elimination: denominators cleared"),
    (K_RREF_SCALE, 1, "elimination: a row read"),
    (K_RREF_SCALE, 2, "elimination: a null-space column read"),
    (K_CHAR_STEP, 0, "characteristic polynomial: the start"),
    (K_CHAR_STEP, 1, "characteristic polynomial: a step"),
    (K_EIGENVALUE, 0, "an eigenvalue"),
    (K_SHIFT, 0, "an eigenvalue subtracted"),
];

/// A drawn problem, judged: its group, tier, the problem, the run and the fault.
pub type See<'a> = &'a mut dyn FnMut(u16, usize, &MatProblem, &Solved, Option<&'static str>);

fn run(p: &MatProblem) -> Solved {
    let mut s = Solved { arena: arena_new(), trace: trace_new(), calls: calls_new(), args: [NO_VALUE; 3], expr: String::new() };
    for (i, m) in p.matrices.iter().enumerate() {
        let cells: Vec<u32> = m.iter().flatten().map(|t| push_text(&mut s.arena, t).unwrap()).collect();
        s.args[i] = push_mat(&mut s.arena, m.len() as u32, m[0].len() as u32, &cells);
    }
    if let Some(v) = &p.value {
        s.args[1] = push_text(&mut s.arena, v).unwrap();
    }
    call(p.op, s.args, &mut s.arena, &mut s.trace, &mut s.calls, &limits_for(p.op));
    s
}

/// The result and its side results, as text.
pub fn values(s: &Solved) -> Result<Vec<String>, u8> {
    let c = &s.calls;
    if c.status[0] != ERR_NONE {
        return Err(c.status[0]);
    }
    let text = |v| if v == NO_VALUE { String::from("none") } else { value_text(&s.arena, v) };
    Ok(std::iter::once(text(c.result[0])).chain(c.aux[0].iter().take_while(|&&v| v != NO_VALUE).map(|&v| text(v))).collect())
}

fn paths(p: &MatProblem, s: &Solved, seen: &mut BTreeMap<(u16, u32), u64>) {
    let t = &s.trace;
    let mut seen = |kind, outcome| *seen.entry((kind, outcome)).or_default() += 1;
    for i in 0..t.kind.len() {
        match t.kind[i] {
            K_RREF_SCALE => seen(K_RREF_SCALE, t.ins[i][2]),
            K_CHAR_STEP => seen(K_CHAR_STEP, (t.pos[i] > 0) as u32),
            k if PATHS.iter().any(|p| p.0 == k && k != K_CALL) => seen(k, 0),
            _ => {}
        }
    }
    let Ok(v) = &p.expected else { return };
    let repeated = |list: &str| list.trim_matches(['[', ']']).split(", ").any(|m| !matches!(m, "" | "1"));
    match p.op {
        OP_DET if v[0] == "0" => seen(K_CALL, 1),
        OP_RANK if v[0] == "0" => seen(K_CALL, 2),
        OP_MAT_EIGVALS => {
            if repeated(&v[1]) {
                seen(K_CALL, 3);
            }
            if repeated(&v[3]) {
                seen(K_CALL, 4);
            }
            p.factors.iter().for_each(|_| seen(K_CALL, 6));
        }
        OP_MAT_EIGVECS if v[0].starts_with("[[") && v[0].split("],").next().unwrap().contains(',') => seen(K_CALL, 5),
        _ => {}
    }
}

/// Why the answer is not the expected one.
fn fault(p: &MatProblem, s: &Solved, last: u8, trace: u8) -> Option<&'static str> {
    if last == V_WRONG || trace == V_WRONG {
        return Some(FAULT_WRONG);
    }
    if values(s) != p.expected {
        return Some(FAULT_ANSWER);
    }
    let factored = p.op == OP_MAT_EIGVALS && matches!(trace, V_DIVISOR_CHECKED | V_IRRED_UNPROVED);
    if last != if p.expected.is_ok() { V_PASS } else { V_ERROR_CONFIRMED } || trace != V_PASS && !factored {
        return Some(FAULT_VERDICT);
    }
    for (f, roots) in &p.factors {
        let s = solve(OP_POLY_REALROOTS, f, "", &limits_for(OP_POLY_REALROOTS));
        let c = &s.calls;
        if c.status[0] != ERR_NONE || check_call(c.opcode[0], s.args, c.result[0], c.aux[0], c.status[0], &s.arena) != V_PASS {
            return Some(FAULT_VERDICT);
        }
        if list_items(&s.arena, c.result[0]).len() != *roots {
            return Some(FAULT_INTERVALS);
        }
    }
    None
}

/// `each` problems in every group of `groups`, the three tiers by turns, with every draw handed to `see`.
pub fn run_matrix_gate(seed: u64, each: u32, groups: &[u16], see: See) -> GateReport {
    let mut report = GateReport { matrix: true, ..GateReport::default() };
    let mut id = Sha256::new();
    for &group in groups {
        let mut streams = [1, 2, 3].map(|tier| MatStream::new(seed, group, tier));
        let mut g = Group { op: group, ..Group::default() };
        while g.answered < each && g.draws() < 4 * each {
            let tier = g.answered as usize % 3;
            let p = streams[tier].next(g.answered % 32 == 31);
            absorb(&mut id, &format!("{group} {} {:?}", tier + 1, p));
            report.fraction_draws += p.fraction as u32;
            let s = run(&p);
            let c = &s.calls;
            let last = check_call(p.op, s.args, c.result[0], c.aux[0], c.status[0], &s.arena);
            let trace = check_trace(&s.arena, &s.trace, c);
            absorb(&mut id, &format!("{last} {trace} {:?}", values(&s)));
            id.update(&trace_id(&s.arena, &s.trace, c));
            report.steps += s.trace.kind.len() as u64;
            report.most_steps = report.most_steps.max(s.trace.kind.len() as u32);
            let refused = matches!(c.status[0], ERR_TOO_LARGE | ERR_STEP_CAP);
            let fault = if refused && last != V_WRONG && trace != V_WRONG { None } else { fault(&p, &s, last, trace) };
            if refused {
                g.over_cap += (c.status[0] == ERR_TOO_LARGE) as u32;
                g.step_cap += (c.status[0] == ERR_STEP_CAP) as u32;
                report.fraction_refused += p.fraction as u32;
            } else {
                g.answered += 1;
                g.errors += p.expected.is_err() as u32;
                if let Some(dense) = p.dense() {
                    g.large[0] += 1;
                    g.large[1] += dense as u32;
                }
                g.answers[last as usize] += 1;
                g.traces[trace as usize] += 1;
                paths(&p, &s, &mut report.paths);
            }
            if let Some(f) = fault {
                *g.faults.entry(f).or_default() += 1;
            }
            see(group, tier + 1, &p, &s, fault);
        }
        report.groups.push(g);
    }
    report.run_id = id.finish_hex();
    report
}

/// The whole gate.
pub fn run_all(seed: u64, each: u32) -> GateReport {
    run_matrix_gate(seed, each, &MAT_GROUPS, &mut |_, _, _, _, _| {})
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The gate's own comparisons must be able to fail.
    #[test]
    fn a_wrong_expectation_is_a_fault() {
        let judge = |p: &MatProblem, s: &Solved| {
            let c = &s.calls;
            fault(p, s, check_call(p.op, s.args, c.result[0], c.aux[0], c.status[0], &s.arena), check_trace(&s.arena, &s.trace, c))
        };
        for group in MAT_GROUPS {
            for error in [false, true] {
                let p = MatStream::new(3, group, 1).next(error);
                let s = run(&p);
                assert_eq!(judge(&p, &s), None, "{p:?}");
                let values = p.expected.clone().unwrap_or_default();
                for i in 0..values.len() {
                    let mut wrong = values.clone();
                    wrong[i].push('0');
                    assert_eq!(judge(&MatProblem { expected: Ok(wrong), ..p.clone() }, &s), Some(FAULT_ANSWER));
                }
                let other = if p.expected == Err(ERR_BAD_ARG) { ERR_DIV_BY_ZERO } else { ERR_BAD_ARG };
                assert_eq!(judge(&MatProblem { expected: Err(other), ..p.clone() }, &s), Some(FAULT_ANSWER));
                assert_eq!(fault(&p, &s, V_PASS, V_WRONG), Some(FAULT_WRONG));
                assert_eq!(fault(&p, &s, V_ERROR_UNCHECKED, V_PASS), Some(FAULT_VERDICT));
                assert_eq!(fault(&p, &s, V_RESIDUE_CHECKED, V_PASS), Some(FAULT_VERDICT));
            }
        }
        let mut stream = MatStream::new(3, OP_MAT_EIGVALS, 1);
        let mut p = std::iter::repeat_with(|| stream.next(false)).find(|p| !p.factors.is_empty()).unwrap();
        p.factors[0].1 += 1;
        assert_eq!(judge(&p, &run(&p)), Some(FAULT_INTERVALS));
    }
}
