//! The engine rows of the gate. Every group's problems are made, read, worked out, checked and compared
//! with the generator's own answer. The report holds counts and hashes, never a problem.

use std::collections::BTreeMap;

pub mod calc;
pub mod matrix;

use crate::check::*;
use crate::gen::poly::*;
use crate::poly::{run_text, PolyRun};
use crate::run::limits_for;
use crate::sha256::Sha256;
use crate::tools::*;
use crate::trace::*;
use crate::value::{list_items, poly_coefs, poly_exps, value_text};

/// Why a drawn problem did not pass.
pub const FAULT_TEXT: &str = "the text was refused";
pub const FAULT_WRONG: &str = "judged wrong";
pub const FAULT_ANSWER: &str = "not the expected answer";
pub const FAULT_VERDICT: &str = "a verdict that is not allowed";

/// One drawn problem, judged.
pub struct Judged<'a> {
    pub op: u16,
    pub tier: u32,
    pub problem: &'a PolyProblem,
    pub run: Option<&'a PolyRun>,
    /// Refused by a cap or the step limit; another is drawn in its place.
    pub refused: bool,
    pub fault: Option<&'static str>,
}

#[derive(Clone, Debug, Default)]
pub struct Group {
    pub op: u16,
    pub tier: u32,
    pub answered: u32,
    pub over_cap: u32,
    pub step_cap: u32,
    pub errors: u32,
    /// Matrices with a side of 5 or more, and those with over half their cells not zero.
    pub large: [u32; 2],
    /// By verdict: the last call, and the whole trace.
    pub answers: [u32; 7],
    pub traces: [u32; 7],
    pub faults: BTreeMap<&'static str, u32>,
}

#[derive(Clone, Debug, Default)]
pub struct GateReport {
        /// Counted in the matrix gate (`matrix`), not in this one.
    pub matrix: bool,
    pub groups: Vec<Group>,
    pub fraction_draws: u32,
    pub fraction_refused: u32,
    pub paths: BTreeMap<(u16, u32), u64>,
    pub steps: u64,
    pub most_steps: u32,
    pub run_id: String,
}

/// Every path a problem can take through the polynomial rows: the row kind, its outcome (`outcome`), and what it is. Kind `K_CALL` holds shapes
/// of arguments and answers.
pub const PATHS: &[(u16, u32, &str)] = &[
    (K_CALL, 1, "gcd: no common factor"),
    (K_CALL, 2, "gcd: the second argument has the higher degree"),
    (K_CALL, 3, "add or subtract: the leading terms cancel"),
    (K_CALL, 4, "a division with the smaller degree on top"),
    (K_CALL, 5, "a constant as an argument"),
    (K_POLY_DIV_STEP, 0, "a division step"),
    (K_PREM_STEP, 0, "a pseudo-division step with a zero coefficient"),
    (K_PREM_STEP, 1, "a pseudo-division step"),
    (K_SUBRES_STEP, 0, "gcd: the arguments swapped"),
    (K_SUBRES_STEP, 1, "gcd: a step between equal degrees"),
    (K_SUBRES_STEP, 2, "gcd: a step down one degree"),
    (K_SUBRES_STEP, 3, "gcd: a step down several degrees"),
    (K_ZERO_ROOT, 0, "a factor x"),
    (K_ROOT_CANDIDATE, 0, "a rational root tried, and not one"),
    (K_ROOT_CANDIDATE, 1, "a rational root found"),
    (K_ROOT_CANDIDATE, 2, "a rational root too large to be one"),
    (K_ROOT_CANDIDATE, 3, "a rational root dropped by the test at 1 and -1"),
    (K_YUN_STEP, 0, "a square-free step"),
    (K_FACTOR_PRIME, 0, "factor: a prime that does not do"),
    (K_FACTOR_PRIME, 1, "factor: a prime counted"),
    (K_FACTOR_PRIME, 2, "factor: the prime chosen"),
    (K_FACTOR_PRIME, 3, "factor: one factor modulo a prime, so irreducible"),
    (K_FACTOR_PRIME, 4, "factor: the square-free test"),
    (K_HENSEL_STEP, 0, "factor: a lifting step"),
    (K_RECOMBINE, 1, "factor: a subset dropped by its constant term"),
    (K_RECOMBINE, 2, "factor: a subset that does not divide"),
    (K_RECOMBINE, 3, "factor: a subset that is a factor"),
    (K_RECOMBINE, 4, "factor: a subset dropped by the coefficient bound"),
    (K_COEFF_BOUND, 0, "factor: the coefficient bound on a subset"),
    (K_COEFF_BOUND, 1, "factor: a trial division stopped by the coefficient bound"),
    (K_MODP_STEP, 0, "modulo a prime: a product added"),
    (K_MODP_STEP, 1, "modulo a prime: a product subtracted"),
    (K_MODP_STEP, 2, "modulo a prime: an inverse"),
    (K_MODP_POLY, 0, "modulo a prime: reduced"),
    (K_MODP_POLY, 1, "modulo a prime: a derivative"),
    (K_MODP_POLY, 2, "modulo a prime: a remainder"),
    (K_MODP_POLY, 3, "modulo a prime: a gcd"),
    (K_MODP_POLY, 4, "modulo a prime: a product"),
    (K_MODP_POLY, 5, "modulo a prime: a power of x"),
    (K_MODP_POLY, 6, "modulo a prime: a row of Berlekamp's matrix"),
    (K_MODP_POLY, 7, "modulo a prime: an elimination step"),
    (K_MODP_POLY, 8, "modulo a prime: a null vector"),
    (K_MODP_POLY, 9, "modulo a prime: a factor split"),
    (K_STURM_SEQ, 0, "real roots: the first two terms"),
    (K_STURM_SEQ, 1, "real roots: a further term"),
    (K_STURM_SEQ, 2, "real roots: the last, a zero remainder"),
    (K_STURM_VAR, 0, "real roots: sign changes at a point"),
    (K_STURM_VAR, 1, "real roots: a point that is a root"),
    (K_STURM_SIGN, 0, "real roots: a term that is zero"),
    (K_STURM_SIGN, 1, "real roots: a term above zero"),
    (K_STURM_SIGN, 2, "real roots: a term below zero"),
    (K_ROOT_INTERVAL, 1, "real roots: an empty interval"),
    (K_ROOT_INTERVAL, 2, "real roots: an interval with one root"),
    (K_ROOT_INTERVAL, 3, "real roots: an interval split"),
    (K_ROOT_BOUND, 0, "real roots: the bounds"),
    (K_NEWTON_POINT, 0, "real roots: a Newton step"),
    (K_SPLIT_POINT, 11, "real roots: the second point of an attempt taken"),
    (K_SPLIT_POINT, 12, "real roots: the second point of an attempt is a root"),
    (K_SPLIT_POINT, 21, "real roots: a power of ten taken"),
    (K_SPLIT_POINT, 22, "real roots: a power of ten is a root"),
    (K_SPLIT_POINT, 31, "real roots: the first point of an attempt taken"),
    (K_SPLIT_POINT, 32, "real roots: the first point of an attempt is a root"),
    (K_SPLIT_POINT, 41, "real roots: a point near the middle taken"),
    (K_SPLIT_POINT, 42, "real roots: a point near the middle is a root"),
];

/// Paths the gate's problems do not reach, with the reason.
pub const NOT_COVERED: &[(u16, u32, &str)] = &[(K_ROOT_CANDIDATE, 3, "the test is switched off (`RATROOTS_PRETEST`)")];

fn outcome(t: &Trace, i: usize) -> u32 {
    let (ins, pos) = (t.ins[i], t.pos[i]);
    match t.kind[i] {
        K_PREM_STEP => (ins[1] != NO_VALUE) as u32,
        K_SUBRES_STEP if pos == 0 => 0,
        K_SUBRES_STEP => 1 + ins[2].min(2),
        K_ROOT_CANDIDATE if pos == 0 => (t.outs[i][0] > 0) as u32,
        K_ROOT_CANDIDATE => pos + 1,
        K_RECOMBINE => ins[2],
        K_MODP_POLY => ins[1],
        K_STURM_SEQ if pos == 0 => 0,
        K_STURM_SEQ => ins[2],
        K_STURM_SIGN => t.outs[i][0],
        K_SPLIT_POINT => ins[1] * 10 + t.outs[i][0],
        K_FACTOR_PRIME | K_COEFF_BOUND | K_MODP_STEP | K_STURM_VAR | K_ROOT_INTERVAL => pos,
        _ => 0,
    }
}

fn count_paths(run: &PolyRun, paths: &mut BTreeMap<(u16, u32), u64>) {
    let (a, t) = (&run.arena, &run.trace);
    let mut seen = |kind, outcome| *paths.entry((kind, outcome)).or_default() += 1;
    for i in 0..t.kind.len() {
        if t.kind[i] >= K_POLY_DIV_STEP {
            seen(t.kind[i], outcome(t, i));
        }
    }
    let Some(k) = run.calls.opcode.len().checked_sub(1) else { return };
    let degree = |v: u32| poly_exps(a, v).first().copied().unwrap_or(0);
    let args = run.calls.args[k];
    let (x, y) = (degree(args[0]), if args[1] == NO_VALUE { 0 } else { degree(args[1]) });
    match run.op {
        OP_POLY_GCD => {
            if value_text(a, run.value) == "1" {
                seen(K_CALL, 1);
            }
            if y > x {
                seen(K_CALL, 2);
            }
        }
        OP_POLY_ADD | OP_POLY_SUB if x == y && !poly_coefs(a, run.value).is_empty() && degree(run.value) < x => seen(K_CALL, 3),
        OP_POLY_DIVMOD | OP_POLY_PREM if x < y => seen(K_CALL, 4),
        _ => {}
    }
    if run.op != OP_NONE && (x == 0 || args[1] != NO_VALUE && y == 0) {
        seen(K_CALL, 5);
    }
}

/// The answer and its side results, as text.
pub fn answer(run: &PolyRun) -> Vec<String> {
    if run.status != ERR_NONE {
        return vec![format!("error: {}", error_text(run.status))];
    }
    let mut out = vec![value_text(&run.arena, run.value)];
    if run.op != OP_NONE {
        out.extend(run.calls.aux.last().unwrap().iter().take_while(|&&x| x != NO_VALUE).map(|&x| value_text(&run.arena, x)));
    }
    out
}

fn as_expected(run: &PolyRun, want: &Expected) -> bool {
    match want {
        Expected::Error(status) => run.status == *status,
        Expected::Values(v) => run.status == ERR_NONE && answer(run) == *v,
        Expected::Roots(factors, product) => {
            if run.status != ERR_NONE {
                return false;
            }
            let (a, aux) = (&run.arena, run.calls.aux.last().unwrap());
            let ends = |v| -> Vec<(Big, Big)> { list_items(a, v).iter().map(|&x| Big::of_number(a, x)).collect() };
            let (lo, hi) = (ends(run.value), ends(aux[0]));
            // one root in each, and as many as there are; in order, so no two intervals share one
            let one_each = lo.iter().zip(&hi).all(|(l, h)| factors.iter().map(|f| roots_between(f, l, h)).sum::<usize>() == 1);
            let apart = hi.iter().zip(lo.iter().skip(1)).all(|(h, l)| h.0.mul(&l.1).add(&l.0.mul(&h.1).neg()).sign() <= 0);
            lo.len() == hi.len() && one_each && apart && lo.len() == factors.iter().map(real_roots).sum::<usize>() && value_text(a, aux[1]) == *product
        }
    }
}

/// The verdicts an answered problem may have.
fn allowed(op: u16, error: bool, answer: u8, trace: u8) -> bool {
    let answer_ok = match answer {
        V_PASS | V_RESIDUE_CHECKED => !error,
        V_IRRED_UNPROVED => op == OP_POLY_FACTOR,
        V_ERROR_CONFIRMED => error,
        _ => false,
    };
    answer_ok && (matches!(trace, V_PASS | V_RESIDUE_CHECKED | V_DIVISOR_CHECKED) || trace == V_IRRED_UNPROVED && op == OP_POLY_FACTOR)
}

fn absorb(h: &mut Sha256, text: &str) {
    h.update(&(text.len() as u64).to_be_bytes());
    h.update(text.as_bytes());
}

/// `each` problems in every group of `groups`, with every draw handed to `see`.
pub fn run_gate(seed: u64, each: u32, groups: &[u16], mut see: impl FnMut(&Judged)) -> GateReport {
    let mut report = GateReport::default();
    let mut id = Sha256::new();
    for &op in groups {
        for tier in TIERS {
            let mut stream = Stream::new(seed, op, tier);
            let mut g = Group { op, tier, ..Group::default() };
            let mut draws = 0;
            // a group that refuses most of its draws has failed, and need not finish
            while g.answered < each && draws < 4 * each {
                draws += 1;
                let error = (g.answered % 20 == 19).then_some(g.answered / 20);
                let p = stream.next(error);
                absorb(&mut id, &format!("{op} {tier} {} {:?}", p.text, p.expected));
                report.fraction_draws += p.fraction as u32;
                let run = match run_text(&p.text, &limits_for(op)) {
                    Ok(run) => run,
                    Err(why) => {
                        absorb(&mut id, &why);
                        g.answered += 1;
                        *g.faults.entry(FAULT_TEXT).or_default() += 1;
                        see(&Judged { op, tier, problem: &p, run: None, refused: false, fault: Some(FAULT_TEXT) });
                        continue;
                    }
                };
                let (c, k) = (&run.calls, run.calls.opcode.len() - 1);
                let last = check_call(c.opcode[k], c.args[k], c.result[k], c.aux[k], c.status[k], &run.arena);
                let trace = check_trace(&run.arena, &run.trace, c);
                let reading = check_poly_text(&p.text, &run);
                absorb(&mut id, &format!("{last} {trace} {reading} {}", answer(&run).join(" | ")));
                id.update(&trace_id(&run.arena, &run.trace, c));
                report.steps += run.trace.kind.len() as u64;
                report.most_steps = report.most_steps.max(run.trace.kind.len() as u32);
                let refused = matches!(run.status, ERR_TOO_LARGE | ERR_STEP_CAP);
                let error = matches!(p.expected, Expected::Error(_));
                let fault = if [last, trace, reading].contains(&V_WRONG) {
                    Some(FAULT_WRONG)
                } else if refused {
                    None
                } else if !as_expected(&run, &p.expected) {
                    Some(FAULT_ANSWER)
                } else if reading != V_PASS || !allowed(op, error, last, trace) {
                    Some(FAULT_VERDICT)
                } else {
                    None
                };
                if refused {
                    g.over_cap += (run.status == ERR_TOO_LARGE) as u32;
                    g.step_cap += (run.status == ERR_STEP_CAP) as u32;
                    report.fraction_refused += p.fraction as u32;
                } else {
                    g.answered += 1;
                    g.errors += error as u32;
                    g.answers[last as usize] += 1;
                    g.traces[trace as usize] += 1;
                    count_paths(&run, &mut report.paths);
                }
                if let Some(f) = fault {
                    *g.faults.entry(f).or_default() += 1;
                }
                see(&Judged { op, tier, problem: &p, run: Some(&run), refused, fault });
            }
            report.groups.push(g);
        }
    }
    report.run_id = id.finish_hex();
    report
}

impl Group {
    pub fn refused(&self) -> u32 {
        self.over_cap + self.step_cap
    }
    pub fn draws(&self) -> u32 {
        self.answered + self.refused()
    }
}

impl GateReport {
    /// Why the gate is not passed; empty when it is.
    pub fn failures(&self, each: u32) -> Vec<String> {
        let mut out = Vec::new();
        for g in &self.groups {
            let name = if self.matrix { name(g.op).to_string() } else { format!("{} at {} digits", name(g.op), g.tier) };
            if g.answered < each {
                out.push(format!("{name}: {} answered of {each}", g.answered));
            }
            if 10 * g.refused() >= g.draws() {
                out.push(format!("{name}: {} of {} draws refused", g.refused(), g.draws()));
            }
            if 2 * g.large[1] < g.large[0] {
                out.push(format!("{name}: only {} of {} large matrices are over half full", g.large[1], g.large[0]));
            }
            out.extend(g.faults.iter().map(|(f, n)| format!("{name}: {n} {f}")));
        }
        let (refused, draws) = self.refusals();
        if 100 * refused >= 3 * draws {
            out.push(format!("{refused} of {draws} draws refused overall"));
        }
        if self.fraction_draws > 0 && 10 * self.fraction_refused >= self.fraction_draws {
            out.push(format!("{} of {} fraction problems refused", self.fraction_refused, self.fraction_draws));
        }
        let named = |k: &(u16, u32)| self.listed().iter().any(|p| (p.0, p.1) == *k);
        out.extend(self.paths.keys().filter(|k| !named(k)).map(|k| format!("a path with no name: {k:?}")));
        for p in self.listed() {
            let reached = self.paths.contains_key(&(p.0, p.1));
            if !reached && !NOT_COVERED.iter().any(|q| (q.0, q.1) == (p.0, p.1)) {
                out.push(format!("not reached: {}", p.2));
            }
        }
        out
    }

    fn listed(&self) -> &'static [(u16, u32, &'static str)] {
        if self.matrix { matrix::PATHS } else { PATHS }
    }

    pub fn refusals(&self) -> (u32, u32) {
        (self.groups.iter().map(Group::refused).sum(), self.groups.iter().map(Group::draws).sum())
    }

    /// Counts and hashes only.
    pub fn text(&self) -> String {
        let mut s = String::from("group\tdigits\tanswered\terrors\tover_cap\tstep_cap\tanswers(pass,err,unchecked,wrong,residue,divisor,irred)\ttraces(same)\n");
        let row = |v: &[u32; 7]| v.map(|x| x.to_string()).join(",");
        for g in &self.groups {
            s += &format!(
                "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                name(g.op), if self.matrix { String::from("all") } else { g.tier.to_string() }, g.answered, g.errors, g.over_cap, g.step_cap, row(&g.answers), row(&g.traces)
            );
        }
        for g in self.groups.iter().filter(|g| g.large[0] > 0) {
            s += &format!("over half full	{} of {} large matrices	{}
", g.large[1], g.large[0], name(g.op));
        }
        for p in self.listed() {
            s += &format!("path\t{}\t{}\n", self.paths.get(&(p.0, p.1)).copied().unwrap_or(0), p.2);
        }
        let (refused, draws) = self.refusals();
        s += &format!("refused {refused} of {draws} draws; fractions {} of {}\n", self.fraction_refused, self.fraction_draws);
        s + &format!("steps {} max_steps_per_problem {}\nrun_id {}\n", self.steps, self.most_steps, self.run_id)
    }
}

fn name(op: u16) -> &'static str {
    match op {
        OP_NONE => "expansion",
        120 => "MAT_SOLVE without a solution",
        220 => "MAT_SOLVE with many solutions",
        _ => tool_name(op),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The gate's own comparisons must be able to fail.
    #[test]
    fn a_wrong_answer_is_not_expected() {
        let run = |t: &str| run_text(t, &limits_for(OP_POLY_ADD)).unwrap();
        let values = |v: &[&str]| Expected::Values(v.iter().map(|s| s.to_string()).collect());
        let r = run("POLY_DIVMOD(x^2 + 1; x - 1)");
        assert!(as_expected(&r, &values(&["x + 1", "2"])));
        for v in [&["x + 1"][..], &["x + 1", "-2"], &["2", "x + 1"], &["x + 1", "2", "1"]] {
            assert!(!as_expected(&r, &values(v)));
        }
        assert!(!as_expected(&r, &Expected::Error(ERR_BAD_ARG)));
        let zero = run("POLY_DIVMOD(x; 0)");
        assert!(as_expected(&zero, &Expected::Error(ERR_DIV_BY_ZERO)) && !as_expected(&zero, &Expected::Error(ERR_BAD_ARG)));

        // (x - 1)(x^2 - 2)
        let r = run("POLY_REALROOTS(x^3 - x^2 - 2x + 2)");
        let f = |c: &[i64]| -> Poly { c.iter().map(|&c| Big::of_i64(c)).collect() };
        let roots = |fs: &[&[i64]], p: &str| Expected::Roots(fs.iter().map(|c| f(c)).collect(), String::from(p));
        let p = "x^3 - x^2 - 2x + 2";
        assert!(as_expected(&r, &roots(&[&[-1, 1], &[-2, 0, 1]], p)));
        for (fs, p) in [(&[&[-1, 1][..]][..], p), (&[&[-1, 1], &[-2, 0, 1], &[-7, 1]], p), (&[&[-9, 1], &[-2, 0, 1]], p), (&[&[-1, 1], &[-2, 0, 1]], "x")] {
            assert!(!as_expected(&r, &roots(fs, p)));
        }
    }

    #[test]
    fn each_limit_fails_the_gate() {
        let paths = PATHS.iter().map(|p| ((p.0, p.1), 1)).collect();
        let group = |over_cap| Group { op: OP_POLY_ADD, tier: 5, answered: 100, over_cap, ..Group::default() };
        let good = GateReport { groups: vec![group(3)], fraction_draws: 100, fraction_refused: 9, paths, ..GateReport::default() };
        assert_eq!(good.failures(100), Vec::<String>::new());
        let fails = |f: &dyn Fn(&mut GateReport)| {
            let mut r = good.clone();
            f(&mut r);
            r.failures(100).len()
        };
        assert_eq!(fails(&|r| r.groups[0].answered = 99), 1);
        assert_eq!(fails(&|r| r.groups[0].over_cap = 4), 1); // a few refusals, over the overall share
        assert_eq!(fails(&|r| r.groups = vec![group(12), Group { answered: 1000, ..group(0) }]), 1); // one group over its share
        assert_eq!(fails(&|r| r.fraction_refused = 10), 1);
        assert_eq!(fails(&|r| r.groups[0].large = [10, 4]), 1);
        assert_eq!(fails(&|r| r.groups[0].large = [10, 5]), 0);
        assert_eq!(fails(&|r| { r.groups[0].faults.insert(FAULT_ANSWER, 1); }), 1);
        assert_eq!(fails(&|r| { r.paths.remove(&(K_ZERO_ROOT, 0)); }), 1);
        assert_eq!(fails(&|r| { r.paths.insert((K_ZERO_ROOT, 9), 1); }), 1);
        assert_eq!(fails(&|r| { r.paths.remove(&(K_ROOT_CANDIDATE, 3)); }), 0);
        // an unchecked answer or trace is never allowed, and "irreducibility not proved" only for FACTOR
        assert!(allowed(OP_POLY_FACTOR, false, V_IRRED_UNPROVED, V_IRRED_UNPROVED) && !allowed(OP_POLY_GCD, false, V_IRRED_UNPROVED, V_PASS));
        assert!(!allowed(OP_POLY_GCD, false, V_PASS, V_ERROR_UNCHECKED) && !allowed(OP_POLY_GCD, false, V_ERROR_UNCHECKED, V_PASS));
        assert!(!allowed(OP_POLY_GCD, false, V_ERROR_CONFIRMED, V_PASS) && !allowed(OP_POLY_SQFREE, true, V_PASS, V_PASS));
    }
}
