//! `math_compare` with a function call on a side.
//! A side with no call follows `math_eval`'s rules exactly, as before. A side with calls is worked out by `numeric/calls.rs` into an exact number
//! or two ends, with its certificate; the checker works both sides out again from the text and from `read`, and decides the statement from
//! its own ends. Nothing is called proved unless the checker passes.

use super::*;
use crate::numeric::calls as engine;
use crate::numeric::Answer;

/// One side, as the engine takes it.
struct Side {
    label: &'static str,
    /// The rewritten text.
    text: String,
    /// The reading printed in `read`: fully bracketed.
    shown: String,
    /// Set for a side with function calls.
    tree: Option<engine::Tree>,
}

/// What the engine found for a side.
struct Done {
    answer: Answer,
    certificate: Vec<engine::Entry>,
}

fn read_side(label: &'static str, typed: &str) -> R<Side> {
    if has_call(typed) {
        let text = rewrite_with(typed, true).map_err(|e| format!("{label} side: {e}"))?;
        let tree = engine::parse(&text).map_err(|e| format!("{label} side: {e}"))?;
        if tree.calls() > 0 {
            let shown = tree.show();
            return Ok(Side { label, text, shown, tree: Some(tree) });
        }
    }
    let (text, e) = side(label, typed)?;
    let shown = show(&e, e.root);
    Ok(Side { label, text, shown, tree: None })
}

/// The side's value, or the reply that ends the question (a refusal, or "cannot tell").
fn work(s: &Side, read: &str) -> Result<Done, Reply> {
    let named = |why: &str| format!("{} side: {why}", s.label);
    if let Some(tree) = &s.tree {
        return match engine::solve(tree) {
            Ok(x) => Ok(Done { answer: x.answer, certificate: x.certificate }),
            Err(f) => Err(match f.why {
                engine::Why::Cannot(why) => Reply::new(true).text("read", read).bare("proved", false).text("verdict", "cannot tell").text("why", named(&why)),
                engine::Why::Limit(why) => judged(Reply::new(false).text("read", read).text("error", named(&why)), V_ERROR_UNCHECKED),
                engine::Why::Error(code, why) => {
                    let v = check_expr_calls_error(&s.text, &format!("expr: {}", s.shown), code, &f.certificate);
                    judged(Reply::new(false).text("read", read).text("error", named(&why)), v)
                }
            }),
        };
    }
    let run = solve(OP_EVAL_EXPR, &s.text, "", &limits_for(OP_EVAL_EXPR));
    let (r, status) = (run.calls.result[0], run.calls.status[0]);
    if status != ERR_NONE {
        // the question shown must have this answer too
        let v = weaker(check_expr(&s.text, r, status, &run.arena), check_expr(&s.shown, r, status, &run.arena));
        let why = match status {
            ERR_DIV_BY_ZERO => "division by zero",
            ERR_TOO_LARGE => "the numbers get too large",
            ERR_STEP_CAP => "it takes too many steps",
            _ => POWER,
        };
        return Err(judged(Reply::new(false).text("read", read).text("error", named(why)), v));
    }
    Ok(Done { answer: Answer::Exact(number(&run.arena, r)), certificate: Vec::new() })
}

/// The statement as the sides' own ends decide it.
pub(super) fn compare(left: &str, op: &str, right: &str) -> R<Reply> {
    let (l, r) = (read_side("left", left)?, read_side("right", right)?);
    let read = format!("({} {op} {})", l.shown, r.shown);
    let a = match work(&l, &read) {
        Ok(d) => d,
        Err(reply) => return Ok(reply),
    };
    let b = match work(&r, &read) {
        Ok(d) => d,
        Err(reply) => return Ok(reply),
    };
    let Some(judged_by_ends) = engine::decide(&a.answer, op, &b.answer) else {
        return Ok(judged(Reply::new(false).text("read", read).text("error", "the two sides could not be compared"), V_ERROR_UNCHECKED));
    };
    let holds = match judged_by_ends {
        engine::Judged::True => Some(true),
        engine::Judged::False => Some(false),
        engine::Judged::Cannot => None,
    };
    let Some(diff) = engine::difference(&a.answer, &b.answer) else {
        return Ok(judged(Reply::new(false).text("read", read).text("error", "the difference could not be worked out"), V_ERROR_UNCHECKED));
    };
    let sides = [(&l, &a), (&r, &b)].map(|(s, d)| CmpSide { text: &s.text, answer: &d.answer, certificate: &d.certificate, calls: s.tree.is_some() });
    let v = check_compare_calls(&read, op, &sides[0], &sides[1], holds, &diff);
    if v != V_PASS {
        let reply = Reply::new(false).text("read", read).text("error", "the statement could not be proved either way");
        return Ok(judged(reply, v));
    }
    let reply = match holds {
        Some(h) => {
            let reply = Reply::new(true).text("read", read).bare("holds", h).bare("proved", h).bare("disproved", !h);
            reply.text("verdict", if h { "proved true" } else { "proved false" })
        }
        None => {
            let [(l1, u1), (l2, u2)] = [&a.answer, &b.answer].map(|x| {
                let [lo, hi] = engine::shown(x);
                (lo, hi)
            });
            let why = format!("the two sides overlap: the left is between {l1} and {u1}, the right between {l2} and {u2}");
            Reply::new(true).text("read", read).bare("proved", false).bare("disproved", false).text("verdict", "cannot tell").text("why", why)
        }
    };
    Ok(match diff {
        engine::Diff::Exact(t) => {
            let reply = reply.text("difference", &t);
            match decimal(&t) {
                Some((d, exact)) => reply.text("decimal", d).bare("decimal_exact", exact),
                None => reply,
            }
        }
        engine::Diff::Within(b) => reply.text("difference_lower", &b.shown[0]).text("difference_upper", &b.shown[1]),
    })
}
