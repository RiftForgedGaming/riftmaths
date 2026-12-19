//! Expressions with letters and functions, in one fixed form.
//!
//! An expression is an arena row: a number, or a `KIND_EXPR` row. The row holds its kind in `num` (`E_*`), its letter or its power in `den`, and its
//! parts in `cells`. `a - b` is the sum of a and -1 times b; `a/b` is a times b to the power -1. `EXPR_FORM` gives the fixed form:
//! - sums and products aren't nested, and their parts are in a fixed order;
//! - numbers are worked out (traced calls), like terms added, and powers of the same thing joined;
//! - a product is not multiplied out, and no function is taken apart.

pub mod notation;

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::engine::{apply_op, constant, demote, exec, negate, step, Cx, Limits, Out, NA, NA4, R};
use crate::tools::*;
use crate::trace::K_DERIVED;
use crate::value::*;

pub const E_LETTER: u32 = 0;
pub const E_SUM: u32 = 1;
pub const E_PRODUCT: u32 = 2;
pub const E_POWER: u32 = 3;
/// A function row is `E_FUNCTION` plus its index in `FUNCTIONS`.
pub const E_FUNCTION: u32 = 4;
pub const FUNCTIONS: [&str; 6] = ["exp", "log", "sin", "cos", "tan", "sqrt"];

pub const MAX_POWER: i32 = 64;
/// The most parts an argument may have, each part counted as often as it occurs.
const MAX_PARTS: usize = 5_000;
/// The deepest nesting of parts an argument may have.
const MAX_DEPTH: usize = 300;

pub fn expr_parts(a: &Arena, v: u32) -> &[u32] {
    let o = a.off[v as usize] as usize;
    &a.cells[o..o + a.len[v as usize] as usize]
}

/// What an expression row is; `None` for a number.
pub fn expr_kind(a: &Arena, v: u32) -> Option<u32> {
    (a.kind[v as usize] == KIND_EXPR).then(|| a.num[v as usize])
}

pub fn exponent(a: &Arena, v: u32) -> i32 {
    a.den[v as usize] as i32
}

pub fn push_node(a: &mut Arena, what: u32, data: u32, parts: &[u32]) -> u32 {
    let id = a.kind.len() as u32;
    a.kind.push(KIND_EXPR);
    a.sign.push(0);
    a.off.push(a.cells.len() as u32);
    a.len.push(parts.len() as u32);
    a.num.push(what);
    a.den.push(data);
    a.cells.extend_from_slice(parts);
    id
}

/// The name of a letter code: `a` to `z` for codes 0 to 25, then `a_0`, `b_0` and so on, with the number rising by one for each 26.
pub fn letter_name(code: u32) -> String {
    let c = (b'a' + (code % 26) as u8) as char;
    if code < 26 { c.to_string() } else { format!("{c}_{}", code / 26 - 1) }
}

// ------------------------------------------------------------------ text

/// A row as text that `notation` reads back to the same expression; with `all`, every bracket is written.
pub fn expr_text(a: &Arena, v: u32, all: bool) -> String {
    let mut left = MAX_PARTS;
    match parts_ok(a, &Limits { max_digits: u32::MAX, max_steps: 0 }, v, &mut left, MAX_DEPTH) {
        Ok(()) => write(a, v, all).0,
        Err(ToolError::TooLarge) => String::from("[an expression too long to write]"),
        _ => String::from("[malformed expression]"),
    }
}

/// The text, and how tightly it binds: 0 a sum or a minus sign in front, 1 a product or fraction, 2 a power, 3 anything else.
fn write(a: &Arena, v: u32, all: bool) -> (String, u8) {
    let Some(what) = expr_kind(a, v) else {
        let t = value_text(a, v);
        let binds = if t.starts_with('-') { 0 } else if t.contains('/') { 1 } else { 3 };
        return (t, binds);
    };
    let parts = expr_parts(a, v);
    let inside = |v: u32, least: u8| {
        let (t, binds) = write(a, v, all);
        if binds < least { format!("({t})") } else { t }
    };
    match what {
        E_LETTER => (letter_name(a.den[v as usize]), 3),
        E_SUM => {
            let mut s = String::new();
            for (i, &p) in parts.iter().enumerate() {
                let (t, binds) = write(a, p, all);
                let minus = t.starts_with('-') && expr_kind(a, p) != Some(E_SUM);
                let t = if minus { t[1..].to_string() } else { t };
                let bare = if minus { binds_without_minus(&t) } else { binds };
                let t = if bare == 0 || all && bare < 3 { format!("({t})") } else { t };
                s += match (i, minus) { (0, false) => "", (0, true) => "-", (_, false) => " + ", _ => " - " };
                s += &t;
            }
            (s, 0)
        }
        E_PRODUCT | E_POWER if what == E_PRODUCT || exponent(a, v) < 0 => {
            let parts = if what == E_POWER { std::slice::from_ref(&v) } else { parts };
            let (mut minus, mut over, mut under) = (false, Vec::new(), Vec::new());
            for (i, &p) in parts.iter().enumerate() {
                if expr_kind(a, p) == Some(E_POWER) && exponent(a, p) < 0 {
                    let (base, n) = (expr_parts(a, p)[0], -exponent(a, p));
                    under.push(if n == 1 { inside(base, 3) } else { format!("{}^{n}", inside(base, 3)) });
                } else if expr_kind(a, p).is_none() {
                    let mut t = value_text(a, p);
                    if i == 0 && t.starts_with('-') {
                        minus = true;
                        t.remove(0);
                    }
                    if t.starts_with('-') {
                        over.push(format!("({t})"));
                    } else if let Some((n, d)) = t.split_once('/') {
                        over.push(n.to_string());
                        under.insert(0, d.to_string());
                    } else {
                        over.push(t);
                    }
                } else {
                    over.push(inside(p, 2));
                }
            }
            if over.len() > 1 && over[0] == "1" {
                over.remove(0);
            }
            let top = if over.is_empty() { String::from("1") } else { over.join("*") };
            let binds = if over.len() > 1 || !under.is_empty() { 1 } else { 2 };
            let top = if all && over.len() > 1 && !under.is_empty() { format!("({top})") } else { top };
            let t = match &under[..] {
                [] => top,
                [one] => format!("{top}/{one}"),
                many => format!("{top}/({})", many.join("*")),
            };
            // -3^2 can be read two ways, so a square is written as -(3^2)
            let square = t.trim_start_matches(|c: char| c.is_ascii_digit()).starts_with('^');
            match minus {
                true if square => (format!("-({t})"), 0),
                true => (format!("-{t}"), 0),
                false => (t, binds),
            }
        }
        E_POWER => (format!("{}^{}", inside(parts[0], 3), exponent(a, v)), 2),
        _ => (format!("{}({})", FUNCTIONS[(what - E_FUNCTION) as usize], write(a, parts[0], all).0), 3),
    }
}

/// How tightly a product without its minus sign binds: it is a single thing unless it has an operator outside brackets.
fn binds_without_minus(t: &str) -> u8 {
    let mut open = 0;
    let operator = t.chars().any(|c| {
        open += (c == '(') as i32 - (c == ')') as i32;
        open == 0 && "*/^".contains(c)
    });
    if operator { 1 } else { 3 }
}

// ------------------------------------------------------------------ the fixed form

/// A fixed order of expressions, for the fixed form; `Equal` only if they are written alike.
pub(crate) fn order(a: &Arena, x: u32, y: u32) -> Ordering {
    if x == y {
        return Ordering::Equal;
    }
    match (expr_kind(a, x), expr_kind(a, y)) {
        (None, None) => value_text(a, x).cmp(&value_text(a, y)),
        (None, _) => Ordering::Less,
        (_, None) => Ordering::Greater,
        (Some(p), Some(q)) => p.cmp(&q).then_with(|| {
            let (p, q) = (expr_parts(a, x), expr_parts(a, y));
            let by_part = p.iter().zip(q).map(|(&p, &q)| order(a, p, q)).find(|o| o.is_ne());
            by_part.unwrap_or_else(|| p.len().cmp(&q.len()).then_with(|| exponent(a, x).cmp(&exponent(a, y))))
        }),
    }
}

/// `BadArg` for a malformed expression, `TooLarge` for too many parts.
pub(crate) fn validate(a: &Arena, lim: &Limits, op: u16, args: [u32; 3]) -> R<()> {
    let mut left = MAX_PARTS;
    parts_ok(a, lim, args[0], &mut left, MAX_DEPTH)?;
    if op == OP_DERIV {
        parts_ok(a, lim, args[1], &mut left, MAX_DEPTH)?;
        if expr_kind(a, args[1]) != Some(E_LETTER) {
            return Err(ToolError::BadArg);
        }
    }
    Ok(())
}

fn parts_ok(a: &Arena, lim: &Limits, v: u32, left: &mut usize, depth: usize) -> R<()> {
    let n = a.kind.len() as u32;
    if v >= n {
        return Err(ToolError::BadArg);
    }
    *left = left.checked_sub(1).ok_or(ToolError::TooLarge)?;
    let depth = depth.checked_sub(1).ok_or(ToolError::TooLarge)?;
    let int = |v: u32| v < n && a.kind[v as usize] == KIND_INT;
    let long = |v: u32| if a.len[v as usize] > lim.max_digits { Err(ToolError::TooLarge) } else { Ok(()) };
    match a.kind[v as usize] {
        KIND_INT => long(v),
        KIND_RAT => {
            let (x, y) = rat_parts(a, v);
            if !int(x) || !int(y) || sign_of(a, y) <= 0 {
                return Err(ToolError::BadArg);
            }
            long(x).and(long(y))
        }
        KIND_EXPR => {
            let (what, parts) = (a.num[v as usize], expr_parts(a, v));
            let fits = match what {
                E_LETTER => parts.is_empty(),
                E_SUM | E_PRODUCT => parts.len() >= 2,
                E_POWER => parts.len() == 1 && exponent(a, v) != 0 && exponent(a, v).unsigned_abs() <= MAX_POWER as u32,
                _ => parts.len() == 1 && ((what - E_FUNCTION) as usize) < FUNCTIONS.len(),
            };
            // a part must have a lower index than its whole, which rules out cycles and so makes the walk end
            if !fits || parts.iter().any(|&p| p >= v) {
                return Err(ToolError::BadArg);
            }
            parts.iter().try_for_each(|&p| parts_ok(a, lim, p, left, depth))
        }
        _ => Err(ToolError::BadArg),
    }
}

pub(crate) fn run(cx: &mut Cx, op: u16, args: [u32; 3], id: u32) -> R<Out> {
    match op {
        OP_EXPR_FORM => Ok((form(cx, args[0], id)?, NA4)),
        OP_DERIV => {
            let f = exec(cx, OP_EXPR_FORM, [args[0], NA, NA], id)?.0;
            let d = match derive(cx, f, args[1], id, &mut BTreeMap::new())? {
                Some(d) => d,
                None => constant(cx, id, 0)?,
            };
            Ok((d, NA4))
        }
        _ => Err(ToolError::BadArg),
    }
}

fn is_number(a: &Arena, v: u32) -> bool {
    expr_kind(a, v).is_none()
}

fn is(a: &Arena, v: u32, x: i128) -> bool {
    a.kind[v as usize] == KIND_INT && to_i128(a, v) == Some(x)
}

fn form(cx: &mut Cx, v: u32, id: u32) -> R<u32> {
    let Some(what) = expr_kind(cx.a, v) else { return Ok(demote(cx.a, v)) };
    let mut parts = expr_parts(cx.a, v).to_vec();
    for p in parts.iter_mut() {
        *p = form(cx, *p, id)?;
    }
    match what {
        E_LETTER => Ok(v),
        E_SUM => sum(cx, &parts, id),
        E_PRODUCT => product(cx, &parts, id),
        E_POWER => power(cx, parts[0], exponent(cx.a, v), id),
        _ => Ok(push_node(cx.a, what, 0, &parts)),
    }
}

/// The parts of a sum or product, with any nested sum or product (of the same kind) replaced by its own parts.
fn flat(a: &Arena, what: u32, parts: &[u32]) -> Vec<u32> {
    parts.iter().flat_map(|&p| if expr_kind(a, p) == Some(what) { expr_parts(a, p).to_vec() } else { vec![p] }).collect()
}

/// The sum of expressions in the fixed form.
pub(crate) fn sum(cx: &mut Cx, parts: &[u32], id: u32) -> R<u32> {
    let mut number = None;
    // each term with the number it is multiplied by (`None` for one)
    let mut terms: Vec<(u32, Option<u32>)> = Vec::new();
    for p in flat(cx.a, E_SUM, parts) {
        if is_number(cx.a, p) {
            number = Some(match number {
                None => p,
                Some(n) => apply_op(cx, OP_ADD, n, p, id)?,
            });
            continue;
        }
        let (thing, times) = match expr_kind(cx.a, p) {
            Some(E_PRODUCT) if is_number(cx.a, expr_parts(cx.a, p)[0]) => {
                let inside = expr_parts(cx.a, p).to_vec();
                (if inside.len() == 2 { inside[1] } else { push_node(cx.a, E_PRODUCT, 0, &inside[1..]) }, Some(inside[0]))
            }
            _ => (p, None),
        };
        terms.push((thing, times));
    }
    terms.sort_by(|x, y| order(cx.a, x.0, y.0));
    let mut like: Vec<(u32, Option<u32>)> = Vec::new();
    for (thing, times) in terms {
        match like.last_mut() {
            Some(t) if order(cx.a, t.0, thing).is_eq() => {
                let one = constant(cx, id, 1)?;
                t.1 = Some(apply_op(cx, OP_ADD, t.1.unwrap_or(one), times.unwrap_or(one), id)?);
            }
            _ => like.push((thing, times)),
        }
    }
    let (mut out, mut nested) = (Vec::new(), false);
    for (thing, times) in like {
        match times {
            Some(n) if is(cx.a, n, 0) => {}
            Some(n) if !is(cx.a, n, 1) => {
                let parts = [&[n][..], &flat(cx.a, E_PRODUCT, &[thing])].concat();
                out.push(push_node(cx.a, E_PRODUCT, 0, &parts));
            }
            _ => {
                nested |= expr_kind(cx.a, thing) == Some(E_SUM);
                out.push(thing);
            }
        }
    }
    out.extend(number.filter(|&n| !is(cx.a, n, 0)));
    match out[..] {
        [] => constant(cx, id, 0),
        // for example 2(x + a) - (x + a) becomes x + a, and the result is summed again
        _ if nested => sum(cx, &out, id),
        [one] => Ok(one),
        _ => Ok(push_node(cx.a, E_SUM, 0, &out)),
    }
}

/// The product of expressions in the fixed form.
pub(crate) fn product(cx: &mut Cx, parts: &[u32], id: u32) -> R<u32> {
    let mut number = None;
    let mut powers: Vec<(u32, i32)> = Vec::new();
    for p in flat(cx.a, E_PRODUCT, parts) {
        if is_number(cx.a, p) {
            number = Some(match number {
                None => p,
                Some(n) => apply_op(cx, OP_MUL, n, p, id)?,
            });
            continue;
        }
        let (base, n) = if expr_kind(cx.a, p) == Some(E_POWER) { (expr_parts(cx.a, p)[0], exponent(cx.a, p)) } else { (p, 1) };
        powers.push((base, n));
    }
    if number.is_some_and(|n| is(cx.a, n, 0)) {
        return Ok(number.unwrap());
    }
    powers.sort_by(|x, y| order(cx.a, x.0, y.0));
    powers.dedup_by(|next, kept| {
        let same = order(cx.a, next.0, kept.0).is_eq();
        kept.1 += if same { next.1 } else { 0 };
        same
    });
    let mut out: Vec<u32> = number.into_iter().filter(|&n| !is(cx.a, n, 1)).collect();
    for (base, n) in powers {
        match n {
            0 => {}
            1 => out.push(base),
            _ if n.abs() > MAX_POWER => return Err(ToolError::TooLarge),
            _ => out.push(push_node(cx.a, E_POWER, n as u32, &[base])),
        }
    }
    match out[..] {
        [] => constant(cx, id, 1),
        [one] => Ok(one),
        _ => Ok(push_node(cx.a, E_PRODUCT, 0, &out)),
    }
}

/// Raises an expression in the fixed form to the power `n`, which is not 0.
pub(crate) fn power(cx: &mut Cx, base: u32, n: i32, id: u32) -> R<u32> {
    if n == 1 {
        return Ok(base);
    }
    match expr_kind(cx.a, base) {
        None => {
            let e = constant(cx, id, n.unsigned_abs())?;
            let p = if cx.a.kind[base as usize] == KIND_RAT {
                let (x, y) = rat_parts(cx.a, base);
                let (x, y) = (apply_op(cx, OP_POW, x, e, id)?, apply_op(cx, OP_POW, y, e, id)?);
                demote_div(cx, x, y, id)?
            } else {
                apply_op(cx, OP_POW, base, e, id)?
            };
            if n > 0 {
                return Ok(p);
            }
            let one = constant(cx, id, 1)?;
            demote_div(cx, one, p, id)
        }
        Some(E_POWER) => {
            let n = n * exponent(cx.a, base);
            if n.abs() > MAX_POWER {
                return Err(ToolError::TooLarge);
            }
            power(cx, expr_parts(cx.a, base)[0], n, id)
        }
        Some(E_PRODUCT) => {
            let mut parts = expr_parts(cx.a, base).to_vec();
            for p in parts.iter_mut() {
                *p = power(cx, *p, n, id)?;
            }
            product(cx, &parts, id)
        }
        _ => Ok(push_node(cx.a, E_POWER, n as u32, &[base])),
    }
}

fn demote_div(cx: &mut Cx, x: u32, y: u32, id: u32) -> R<u32> {
    let r = exec(cx, OP_RAT_DIV, [x, y, NA], id)?.0;
    Ok(demote(cx.a, r))
}

// ------------------------------------------------------------------ derivatives

/// The derivative of an expression in the fixed form, with one row for each rule used. `None` where nothing in it varies.
fn derive(cx: &mut Cx, v: u32, letter: u32, id: u32, done: &mut BTreeMap<u32, Option<u32>>) -> R<Option<u32>> {
    let Some(what) = expr_kind(cx.a, v) else { return Ok(None) };
    if let Some(&d) = done.get(&v) {
        return Ok(d);
    }
    if what == E_LETTER {
        let same = cx.a.den[v as usize] == cx.a.den[letter as usize];
        return if same { constant(cx, id, 1).map(Some) } else { Ok(None) };
    }
    let parts = expr_parts(cx.a, v).to_vec();
    // the derivative of each part that varies
    let mut inner = Vec::new();
    for (i, &p) in parts.iter().enumerate() {
        if let Some(d) = derive(cx, p, letter, id, done)? {
            inner.push((i, d));
        }
    }
    let Some(&(_, du)) = inner.first() else {
        done.insert(v, None);
        return Ok(None);
    };
    let d = match what {
        E_SUM => {
            let ds: Vec<u32> = inner.iter().map(|x| x.1).collect();
            sum(cx, &ds, id)?
        }
        E_PRODUCT => {
            let mut terms = Vec::new();
            for (i, d) in inner {
                let mut factors = parts.clone();
                factors[i] = d;
                terms.push(product(cx, &factors, id)?);
            }
            sum(cx, &terms, id)?
        }
        E_POWER => {
            let n = exponent(cx.a, v);
            let mut times = constant(cx, id, n.unsigned_abs())?;
            if n < 0 {
                times = negate(cx, id, times)?;
            }
            if (n - 1).abs() > MAX_POWER {
                return Err(ToolError::TooLarge);
            }
            let less = power(cx, parts[0], n - 1, id)?;
            product(cx, &[times, less, du], id)?
        }
        _ => {
            let u = parts[0];
            let mut factors = match FUNCTIONS[(what - E_FUNCTION) as usize] {
                "exp" => vec![v],
                "log" => vec![power(cx, u, -1, id)?],
                "sin" => vec![function(cx, "cos", u)],
                "cos" => {
                    let one = constant(cx, id, 1)?;
                    vec![negate(cx, id, one)?, function(cx, "sin", u)]
                }
                "tan" => {
                    let cos = function(cx, "cos", u);
                    vec![power(cx, cos, -2, id)?]
                }
                // d sqrt(u) is 1/(2·sqrt(u)) times du
                _ => {
                    let two = constant(cx, id, 2)?;
                    vec![power(cx, two, -1, id)?, power(cx, v, -1, id)?]
                }
            };
            factors.push(du);
            product(cx, &factors, id)?
        }
    };
    step(cx, id, K_DERIVED, [v, letter, what], [d, NA], 0)?;
    done.insert(v, Some(d));
    Ok(Some(d))
}

fn function(cx: &mut Cx, name: &str, u: u32) -> u32 {
    let f = FUNCTIONS.iter().position(|f| *f == name).unwrap() as u32;
    push_node(cx.a, E_FUNCTION + f, 0, &[u])
}
