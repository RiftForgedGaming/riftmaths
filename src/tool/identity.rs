//! `math_identity`: two expressions in named variables, with optional `given`
//! substitutions, proved equal or shown different. The engine's route is `crate::identity` (expansion); the checker's is
//! `check/identity.rs` (a grid, written separately). This file only reads the question, asks both and writes the reply: `proved` and
//! `disproved` are set from the checker's verdict, never from the engine's.

use super::*;
use crate::identity as engine;

/// The reply when nothing is proved either way because of a limit (or a checker that could not settle it): `ok` false, `not checked`.
fn not_checked(read: Option<String>, why: impl Into<String>) -> Reply {
    let r = Reply::new(false);
    let r = match read {
        Some(t) => r.text("read", t),
        None => r,
    };
    r.text("error", why).bare("proved", false).bare("disproved", false).text("verdict", "not checked")
}

fn json_list(items: &[String]) -> String {
    format!("[{}]", items.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(","))
}

fn json_object(items: &[(String, String)]) -> String {
    format!("{{{}}}", items.iter().map(|(k, v)| format!("{}:{}", json_str(k), json_str(v))).collect::<Vec<_>>().join(","))
}

/// The point as the pairs the checker takes.
fn named(names: &[String], values: &[i64]) -> Vec<(String, i64)> {
    names.iter().cloned().zip(values.iter().copied()).collect()
}

/// The fields every answer about a readable question has.
fn shown(reply: Reply, s: &engine::Solved) -> Reply {
    reply.text("substituted_left", &s.substituted[0]).text("substituted_right", &s.substituted[1]).bare("denominators", json_list(&s.denominators))
}

pub(super) fn identity(left: &str, right: &str, given: &[String]) -> R<Reply> {
    if given.len() > engine::MAX_GIVEN {
        return Ok(not_checked(None, format!("more than {} given entries", engine::MAX_GIVEN)));
    }
    let l = rewrite_vars(left).map_err(|e| format!("left side: {e}"))?;
    let r = rewrite_vars(right).map_err(|e| format!("right side: {e}"))?;
    let mut entries: Vec<(String, String)> = Vec::new();
    for g in given {
        let Some((v, e)) = g.split_once('=') else {
            return no(format!("a given entry is `variable = expression`, not {g:?}"));
        };
        if e.contains('=') {
            return no(format!("a given entry has one `=`: {g:?}"));
        }
        let v = v.trim();
        engine::valid_name(v).map_err(|why| format!("given {g:?}: {why}"))?;
        let e = rewrite_vars(e).map_err(|why| format!("given {g:?}: {why}"))?;
        entries.push((v.to_string(), e));
    }
    let solved = match engine::solve(&engine::Input { left: &l, right: &r, given: &entries }) {
        Ok(s) => s,
        Err(engine::Fail::Refused(why)) => return no(why),
        Err(engine::Fail::NotChecked(why, read)) => return Ok(not_checked(read, why)),
    };
    let read = solved.read.clone();
    let q = IdentityQuestion {
        left: l.as_str(),
        right: r.as_str(),
        given: &entries,
        read: solved.read.as_str(),
        substituted: [solved.substituted[0].as_str(), solved.substituted[1].as_str()],
        denominators: &solved.denominators,
    };
    let disagree = |reply: Reply| judged(reply, V_WRONG);
    Ok(match &solved.outcome {
        engine::Outcome::NotChecked(why) => not_checked(Some(read), why.clone()),
        engine::Outcome::ZeroDivisor { index } => {
            let v = check_identity(&q, &IdentityClaim::ZeroDivisor { index: *index });
            let divisor = solved.denominators.get(*index).cloned().unwrap_or_default();
            let why = format!("division by zero for every value: the divisor {divisor} is zero whatever the variables are");
            match v {
                V_ERROR_CONFIRMED | V_ERROR_UNCHECKED => {
                    judged(Reply::new(false).text("read", read).text("error", why), v).bare("disproved", false)
                }
                _ => disagree(Reply::new(false).text("read", read)),
            }
        }
        engine::Outcome::Equal { witness } => {
            let point = named(&solved.free, witness);
            match check_identity(&q, &IdentityClaim::Equal { witness: &point }) {
                V_PASS => {
                    let reply = Reply::new(true).text("read", read).bare("equal", true).bare("proved", true).bare("disproved", false);
                    shown(reply.text("verdict", "proved true").text("checked_by", "grid"), &solved)
                }
                // the engine has an answer (equal) that the checker cannot confirm: `ok` false like every `not checked`, nothing proved, no `equal`
                V_ERROR_UNCHECKED => {
                    let why = "the engine found the sides equal, but the checker's grid is over its limit (or its work is), so it is not proved";
                    let reply = Reply::new(false).text("read", read).bare("proved", false).bare("disproved", false);
                    shown(reply.text("verdict", "not checked").text("why", why), &solved)
                }
                _ => disagree(Reply::new(false).text("read", read)),
            }
        }
        engine::Outcome::Differs(d) => {
            let point = named(&solved.free, &d.free);
            let claim = IdentityClaim::Differs { free: &point, given: &d.given, left: d.left.as_str(), right: d.right.as_str() };
            match check_identity(&q, &claim) {
                V_PASS => {
                    let free: Vec<(String, String)> = point.iter().map(|(n, v)| (n.clone(), v.to_string())).collect();
                    let at = format!(
                        "{{\"free\":{},\"given\":{},\"left\":{},\"right\":{}}}",
                        json_object(&free),
                        json_object(&d.given),
                        json_str(&d.left),
                        json_str(&d.right)
                    );
                    let reply = Reply::new(true).text("read", read).bare("equal", false).bare("proved", false).bare("disproved", true);
                    shown(reply.text("verdict", "proved false").text("checked_by", "point"), &solved).bare("differs_at", at)
                }
                V_ERROR_UNCHECKED => not_checked(Some(read), "the sides differ, but the checker could not confirm the point"),
                _ => disagree(Reply::new(false).text("read", read)),
            }
        }
    })
}
