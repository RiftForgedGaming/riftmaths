//! The derivative gate: derivatives with letters, and formulas that are right or wrong.

use super::*;
use crate::calc::notation::read;
use crate::calc::{E_FUNCTION, E_POWER, E_PRODUCT, E_SUM, FUNCTIONS};
use crate::check::calc::{answer, formula, reasons, Verdict, TOO_LARGE};
use crate::engine::{call, DEFAULT_LIMITS};
use crate::gen::calc::*;
use crate::value::{arena_new, Arena};

/// How many problems of a tier may be too large to check, in hundredths.
const LARGE: [u32; 3] = [1, 5, 20];
/// The least share of each of `TRAITS` in tiers 2 and 3.
const SHARES: [u32; TRAITS.len()] = [10, 10, 10, 10, 10, 10, 20, 50, 30];

#[derive(Clone, Debug, Default)]
pub struct CalcTier {
    pub problems: u32,
    pub too_large: u32,
    pub large: u32,
    pub has: [u32; TRAITS.len()],
    pub wrong: [u32; WRONG.len()],
    pub redrawn: [u32; REDRAWN.len()],
    pub faults: BTreeMap<String, u32>,
}

#[derive(Clone, Debug, Default)]
pub struct CalcReport {
    pub tiers: [CalcTier; 3],
    pub rules: BTreeMap<u32, u64>,
    pub verdicts: BTreeMap<&'static str, u64>,
    pub run_id: String,
}

fn name(v: &Option<Verdict>) -> &'static str {
    match v {
        Some(Verdict::Proved) => "proved",
        Some(Verdict::Wrong(_)) => "wrong",
        Some(Verdict::CannotTell(why)) => why,
        Some(Verdict::Disagree(_)) => "the two methods disagree",
        None => "not read",
    }
}

/// A problem worked out and checked.
struct Judged {
    a: Arena,
    t: Trace,
    c: Calls,
    trace: u8,
    /// The verdicts on the engine's derivative, the right formula and the wrong one.
    names: [&'static str; 3],
    large: bool,
    fault: Option<String>,
}

fn judge(p: &CalcProblem) -> Judged {
    let (mut t, mut c) = (trace_new(), calls_new());
    let Ok(q) = read(&p.question) else {
        return Judged { a: arena_new(), t, c, trace: V_WRONG, names: ["not read"; 3], large: false, fault: Some("the question is not read".into()) };
    };
    let mut a = q.arena;
    call(OP_DERIV, [q.left, q.letter.unwrap(), NO_VALUE], &mut a, &mut t, &mut c, &DEFAULT_LIMITS);
    let trace = check_trace(&a, &t, &c);
    let engine = if c.status[0] == ERR_NONE { answer(&p.question, &a, c.result[0]) } else { None };
    let [right, wrong] = [&p.right, &p.wrong].map(|g| formula(&format!("{} = {g}", p.question)));
    let names = [name(&engine), name(&right), name(&wrong)];
    let rows_large = trace == V_ERROR_UNCHECKED && reasons(&a, &t).into_iter().eq([TOO_LARGE]);
    let fault = if c.status[0] != ERR_NONE {
        Some(format!("refused: {}", error_text(c.status[0])))
    } else if trace != V_PASS && !rows_large {
        Some(format!("a row or a fixed form has the verdict {trace}"))
    } else if let Some(n) = names[..2].iter().find(|n| !["proved", TOO_LARGE].contains(*n)) {
        Some(format!("a right derivative: {n}"))
    } else if names[2] != "wrong" && (names[1] == "proved" || names[2] != TOO_LARGE) {
        Some(format!("a wrong formula: {}", names[2]))
    } else {
        None
    };
    Judged { a, t, c, trace, names, large: rows_large || names[..2].contains(&TOO_LARGE), fault }
}

/// `each` problems in each tier, with every one handed to `see` beside its fault.
pub fn run(seed: u64, each: u32, see: &mut dyn FnMut(&CalcProblem, Option<&str>)) -> CalcReport {
    let mut report = CalcReport::default();
    let mut id = Sha256::new();
    for tier in 0..3 {
        let mut stream = CalcStream::new(seed, tier);
        for _ in 0..each {
            let p = stream.next();
            let Judged { a, t, c, trace, names, large, fault } = judge(&p);
            let g = &mut report.tiers[tier];
            g.problems += 1;
            g.too_large += large as u32;
            g.large += (p.size >= 50) as u32;
            g.wrong[p.kind] += 1;
            g.has.iter_mut().zip(p.has).for_each(|(n, has)| *n += has as u32);
            if let Some(f) = &fault {
                *g.faults.entry(f.clone()).or_default() += 1;
            }
            names.iter().for_each(|n| *report.verdicts.entry(n).or_default() += 1);
            (0..t.kind.len()).filter(|&i| t.kind[i] == K_DERIVED).for_each(|i| *report.rules.entry(t.ins[i][2]).or_default() += 1);
            absorb(&mut id, &format!("{tier} {p:?} {names:?} {trace}"));
            id.update(&trace_id(&a, &t, &c));
            see(&p, fault.as_deref());
        }
        report.tiers[tier].redrawn = stream.redrawn;
    }
    report.run_id = id.finish_hex();
    report
}

fn rules() -> impl Iterator<Item = (u32, &'static str)> {
    [(E_SUM, "sum"), (E_PRODUCT, "product"), (E_POWER, "power")].into_iter().chain((E_FUNCTION..).zip(FUNCTIONS))
}

impl CalcReport {
    pub fn text(&self) -> String {
        let mut s = String::new();
        let list = |names: &[&str], counts: &[u32]| names.iter().zip(counts).map(|(n, c)| format!("{n} {c}")).collect::<Vec<_>>().join(", ");
        for (i, g) in self.tiers.iter().enumerate() {
            s += &format!("tier {}: {} problems, {} too large to check, {} with 50 parts or more\n", i + 1, g.problems, g.too_large, g.large);
            s += &format!("  with {}\n  wrong by {}\n  drawn again: {}\n", list(&TRAITS, &g.has), list(&WRONG, &g.wrong), list(&REDRAWN, &g.redrawn));
            g.faults.iter().for_each(|(f, n)| s += &format!("  FAULT {f}: {n}\n"));
        }
        s += &format!("rules {:?}\n", rules().map(|(r, n)| (n, self.rules.get(&r).copied().unwrap_or(0))).collect::<Vec<_>>());
        s + &format!("verdicts {:?}\nrun ID {}", self.verdicts, self.run_id)
    }

    /// Why the gate is not passed.
    pub fn failures(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (i, g) in self.tiers.iter().enumerate() {
            let mut check = |fine: bool, what: String| {
                if !fine {
                    out.push(format!("tier {}: {what}", i + 1));
                }
            };
            g.faults.iter().for_each(|(f, n)| check(false, format!("{f}: {n}")));
            check(100 * g.too_large <= LARGE[i] * g.problems, format!("{} too large to check", g.too_large));
            if i > 0 {
                (0..TRAITS.len()).for_each(|k| check(100 * g.has[k] >= SHARES[k] * g.problems, format!("too few with {}", TRAITS[k])));
            }
            check(i < 2 || 4 * g.large >= g.problems, "too few with 50 parts or more".into());
            (0..WRONG.len()).for_each(|k| check(g.wrong[k] > 0, format!("none wrong by {}", WRONG[k])));
        }
        out.extend(rules().filter(|r| !self.rules.contains_key(&r.0)).map(|r| format!("no {} rule", r.1)));
        out.extend(["proved", "wrong", TOO_LARGE].iter().filter(|v| !self.verdicts.contains_key(*v)).map(|v| format!("no verdict \"{v}\"")));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The gate's own comparisons must be able to fail.
    #[test]
    fn a_wrong_expectation_is_a_fault() {
        let mut stream = CalcStream::new(3, 0);
        for _ in 0..20 {
            let p = stream.next();
            assert_eq!(judge(&p).fault, None, "{p:?}");
            let fault = |p: CalcProblem| judge(&p).fault.unwrap();
            assert_eq!(fault(CalcProblem { right: p.wrong.clone(), ..p.clone() }), "a right derivative: wrong");
            assert_eq!(fault(CalcProblem { question: "d/dx xy".into(), ..p.clone() }), "the question is not read");
            assert_eq!(fault(CalcProblem { right: "xy".into(), ..p.clone() }), "a right derivative: not read");
            assert_eq!(fault(CalcProblem { wrong: p.right.clone(), ..p.clone() }), "a wrong formula: proved");
        }
    }
}
