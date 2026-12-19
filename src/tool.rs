//! `math_tool_server`'s questions and answers: text in, text out.
//! It adds no maths. `tool/numeric.rs` has the guaranteed numbers. The engine computes, the checker judges every call, and what is not a full proof is not called one.

mod calls;
mod identity;
mod numeric;

use crate::check::*;
use crate::engine::{call, Limits};
use crate::expr::{op_symbol, parse, Expr, ExprError, N_LIT};
use crate::json::json_str;
use crate::identity::RESERVED;
use crate::matrix::{MAT_MAX_DIM, SOLVE_INFINITE, SOLVE_UNIQUE};
use crate::run::{limits_for, solve};
use crate::tools::*;
use crate::trace::{calls_new, trace_new, Calls, NO_VALUE};
use crate::units::{len_to_mm, mm_to_unit, UNIT_NAMES};
use crate::value::*;

/// Operators in one expression: `read` nests one bracket for each, and the checker reads 256.
pub const MAX_OPERATORS: usize = 250;
/// Bytes in a JSON line, for every tool but `math_numeric`.
pub const MAX_LINE: usize = 64 * 1024;
pub const MAX_NUMERIC_LINE: usize = 5_000_000;
const MAX_BRACKETS: usize = 64;
const MAX_DIGITS: usize = 200;
/// Digits in each part of a fraction in a matrix or a length, so that it can be reduced in a u128.
const MAX_PART: usize = 38;
/// Significant digits of the decimal.
const DECIMAL: usize = 30;

/// Name, opcode, number of matrices.
pub const MATRIX_OPS: [(&str, u16, usize); 8] = [
    ("add", OP_MAT_ADD, 2),
    ("mul", OP_MAT_MUL, 2),
    ("transpose", OP_MAT_TRANSPOSE, 1),
    ("rref", OP_RREF, 1),
    ("rank", OP_RANK, 1),
    ("det", OP_DET, 1),
    ("inv", OP_INV, 1),
    ("solve", OP_MAT_SOLVE, 2),
];

#[derive(Clone, Debug, PartialEq)]
pub enum Ask {
    Eval(String),
    Matrix(String, Vec<String>),
    /// value, from, to
    Units([String; 3]),
    /// left, op, right
    Compare([String; 3]),
    /// `math_numeric`'s fields and their text
    Numeric(Vec<(String, String)>),
    /// `math_identity`: the two sides and the `given` entries, each `variable = expression`
    Identity { left: String, right: String, given: Vec<String> },
}

type R<T> = Result<T, String>;

fn no<T>(why: impl Into<String>) -> R<T> {
    Err(why.into())
}

// ------------------------------------------------------------------ replies

#[derive(Clone, Debug)]
enum Field {
    Text(String),
    /// true, false or a number, written as it is
    Bare(String),
}

#[derive(Clone, Debug)]
pub struct Reply(Vec<(&'static str, Field)>);

impl Reply {
    fn new(ok: bool) -> Reply {
        Reply(Vec::new()).bare("ok", ok)
    }
    fn text(mut self, name: &'static str, v: impl Into<String>) -> Reply {
        self.0.push((name, Field::Text(v.into())));
        self
    }
    fn bare(mut self, name: &'static str, v: impl ToString) -> Reply {
        self.0.push((name, Field::Bare(v.to_string())));
        self
    }
    pub fn get(&self, name: &str) -> Option<String> {
        self.0.iter().find(|f| f.0 == name).map(|(_, Field::Text(v) | Field::Bare(v))| v.clone())
    }
    /// One JSON line; `id` is already JSON.
    pub fn json(&self, id: &str) -> String {
        let mut s = format!("{{\"id\":{id}");
        for (name, v) in &self.0 {
            let v = match v {
                Field::Text(v) => json_str(v),
                Field::Bare(v) => v.clone(),
            };
            s += &format!(",\"{name}\":{v}");
        }
        s + "}"
    }
    /// One field per line, `read` first.
    pub fn lines(&self) -> String {
        let (read, rest): (Vec<_>, Vec<_>) = self.0.iter().partition(|f| f.0 == "read");
        read.into_iter().chain(rest).map(|(name, Field::Text(v) | Field::Bare(v))| format!("{name}: {v}\n")).collect()
    }
}

/// The reply to a question that was not asked of the engine.
pub fn refused(why: &str) -> Reply {
    Reply::new(false).text("error", why).bare("proved", false)
}

/// Adds the verdict. Only `V_PASS` is a proof; a disagreement, or a verdict this does not know, gives no answer.
fn judged(reply: Reply, verdict: u8) -> Reply {
    let say = match verdict {
        V_PASS => "proved",
        V_RESIDUE_CHECKED => "checked by residues only",
        V_ERROR_UNCHECKED => "not checked",
        V_ERROR_CONFIRMED => "error confirmed",
        _ => {
            let r = refused("the engine and its checker disagree; please report this question");
            return match reply.get("read") {
                Some(q) => r.text("read", q),
                None => r,
            };
        }
    };
    reply.bare("proved", verdict == V_PASS).text("verdict", say)
}

/// The weaker of two verdicts. One this does not know is the weakest of all.
fn weaker(x: u8, y: u8) -> u8 {
    let rank = |v: u8| [V_PASS, V_ERROR_CONFIRMED, V_RESIDUE_CHECKED, V_ERROR_UNCHECKED].iter().position(|&w| w == v).unwrap_or(9);
    if rank(x) >= rank(y) { x } else { y }
}

/// The verdict on every call of a run.
fn all_calls(a: &Arena, c: &Calls) -> u8 {
    (0..c.opcode.len()).fold(V_PASS, |v, i| weaker(v, check_call(c.opcode[i], c.args[i], c.result[i], c.aux[i], c.status[i], a)))
}

/// An engine error; `bad_arg` and `zero` say what those two mean for this question.
fn failed(read: String, status: u8, bad_arg: &str, zero: &str, verdict: u8, steps: usize) -> Reply {
    let why = match status {
        ERR_DIV_BY_ZERO => zero,
        ERR_TOO_LARGE => "the numbers get too large",
        ERR_STEP_CAP => "it takes too many steps",
        _ => bad_arg,
    };
    judged(Reply::new(false).text("read", read).text("error", why), verdict).bare("steps", steps)
}

/// A number as text: `1524/1` is `1524`.
fn number(a: &Arena, v: u32) -> String {
    let t = value_text(a, v);
    t.strip_suffix("/1").map_or(t.clone(), String::from)
}

/// The first 30 digits of `n` or `n/d`, cut off towards zero, and whether nothing was cut. None if the engine or the checker stops.
fn decimal(value: &str) -> Option<(String, bool)> {
    let (n, d) = value.split_once('/').unwrap_or((value, "1"));
    let (sign, n) = n.strip_prefix('-').map_or(("", n), |n| ("-", n));
    if n == "0" {
        return Some(("0".into(), true));
    }
    // the whole part of n·10^k/d has 30 or 31 digits
    let k = DECIMAL as i64 + d.len() as i64 - n.len() as i64;
    let shift = |t: &str, k: i64| t.to_string() + &"0".repeat(k.max(0) as usize);
    let (mut a, mut t, mut c) = (arena_new(), trace_new(), calls_new());
    let args = [push_text(&mut a, &shift(n, k))?, push_text(&mut a, &shift(d, -k))?, NO_VALUE];
    let lim = Limits { max_digits: 30_000, ..limits_for(OP_DIVMOD) };
    call(OP_DIVMOD, args, &mut a, &mut t, &mut c, &lim);
    if c.status[0] != ERR_NONE || all_calls(&a, &c) != V_PASS {
        return None;
    }
    let q = int_text(&a, c.result[0]);
    let (digits, cut) = q.split_at(DECIMAL.min(q.len()));
    let exact = digits_of(&a, c.aux[0][0]).is_empty() && cut.bytes().all(|b| b == b'0');
    let digits = if exact { digits.trim_end_matches('0') } else { digits };
    // the power of ten of the first digit
    let e = q.len() as i64 - 1 - k;
    let zeros = |n: usize| "0".repeat(n);
    let point = |at: usize| {
        if at >= digits.len() {
            digits.to_string() + &zeros(at - digits.len())
        } else {
            format!("{}.{}", &digits[..at], &digits[at..])
        }
    };
    let body = match e {
        0..=29 => point(e as usize + 1),
        -6..=-1 => format!("0.{}{digits}", zeros((-e - 1) as usize)),
        _ => format!("{}e{e}", point(1)),
    };
    Some((format!("{sign}{body}"), exact))
}

/// The reply to a question whose answer is one number.
fn one_value(read: String, value: String) -> Reply {
    let r = Reply::new(true).text("read", read).text("answer", &value);
    match decimal(&value) {
        Some((d, exact)) => r.text("decimal", d).bare("decimal_exact", exact),
        None => r,
    }
}

// ------------------------------------------------------------------ expressions

/// A typed number's digits before and after the point, as a fraction in text: ("0", "25") is ("25", "100"). The denominator is "1"
/// for a whole number.
fn fraction(whole: &str, part: &str) -> R<(String, String)> {
    if whole.len() + part.len() > MAX_DIGITS {
        return no(format!("a number has more than {MAX_DIGITS} digits"));
    }
    let trim = |t: &str| Some(t.trim_start_matches('0')).filter(|t| !t.is_empty()).unwrap_or("0").to_string();
    if part.bytes().all(|b| b == b'0') {
        return Ok((trim(whole), "1".into()));
    }
    let (n, d) = (trim(&format!("{whole}{part}")), format!("1{}", "0".repeat(part.len())));
    // written back as a decimal, it must be what was typed
    let k = d.len() - 1;
    let full = "0".repeat((k + 1).saturating_sub(n.len())) + &n;
    let (w, p) = full.split_at(full.len() - k);
    if (trim(w), p) != (trim(whole), part) {
        return no("a decimal was not converted correctly; please report this question");
    }
    Ok((n, d))
}

const POINT: &str = "write a decimal as 0.5, with a digit on each side of one point";

/// The digits from `i`: before and after a point, and where they end.
fn digits(cs: &[char], i: usize) -> R<(String, String, usize)> {
    let run = |i: usize| cs[i..].iter().take_while(|c| c.is_ascii_digit()).collect::<String>();
    let whole = run(i);
    let j = i + whole.len();
    if cs.get(j) != Some(&'.') {
        return Ok((whole, String::new(), j));
    }
    let part = run(j + 1);
    let end = j + 1 + part.len();
    if whole.is_empty() || part.is_empty() || cs.get(end) == Some(&'.') {
        return no(POINT);
    }
    Ok((whole, part, end))
}

fn unreadable(c: char) -> String {
    match c {
        '×' | '·' => "write * for times".into(),
        '÷' => "write / for divided by".into(),
        '−' | '–' => "write - for minus (this is a different character)".into(),
        '%' => "write /100 for per cent".into(),
        ',' => "write numbers without commas: 1000".into(),
        _ => format!("cannot read {c:?}: an expression has numbers, + - * / ^ and round brackets"),
    }
}

const POWER: &str = "a power, and what it raises, must each be a whole number, and the power 0 or more: write 1.5*1.5 for 1.5^2";

/// The typed expression as the engine's parser takes it, with each decimal as a fraction in brackets. Whatever people read in more than
/// one way is refused here, on the text as typed.
fn rewrite(text: &str) -> R<String> {
    rewrite_with(text, false)
}

/// The names reads as function calls.
const FUNCTIONS: [&str; 4] = ["exp", "log", "log2", "sqrt"];

/// Whether the typed text has a function call in it (or tries to).
fn has_call(text: &str) -> bool {
    ["exp", "log", "sqrt"].iter().any(|n| text.contains(n))
}

/// `rewrite`, and with `calls` the four function names may stand where a value is wanted, each followed by a bracket.
fn rewrite_with(text: &str, calls: bool) -> R<String> {
    rewrite_core(text, calls, false)
}

/// `rewrite` for `math_identity`: lower-case variables may stand where a value is wanted; no function calls.
fn rewrite_vars(text: &str) -> R<String> {
    rewrite_core(text, false, true)
}

/// The one reader: `calls` allows the four function names, `vars` allows variables. Never both.
fn rewrite_core(text: &str, calls: bool, vars: bool) -> R<String> {
    let cs: Vec<char> = text.chars().collect();
    let after = |i: usize| cs[i..].iter().copied().find(|c| !c.is_whitespace());
    let missing = || no("a number is missing");
    let (mut out, mut i) = (String::new(), 0);
    // true where a number or an opening bracket must come next
    let mut want = true;
    let (mut operators, mut open) = (0usize, 0usize);
    let mut last = ' ';
    while i < cs.len() {
        let c = cs[i];
        if c.is_whitespace() {
            out.push(' ');
            i += 1;
            continue;
        }
        if vars && c.is_ascii_alphabetic() {
            let word: String = cs[i..].iter().take_while(|c| c.is_ascii_alphanumeric() || **c == '_').collect();
            if word.chars().any(|c| c.is_ascii_uppercase()) {
                return no(format!("{word:?}: write variables with lower-case letters, digits and _ only"));
            }
            if RESERVED.contains(&word.as_str()) {
                return no(format!("{word:?} is reserved (a function or a comparison word), so it cannot be a variable"));
            }
            if !want {
                return no("two values with nothing between them: write * between them");
            }
            out += &word;
            i += word.chars().count();
            want = false;
            continue;
        }
        if calls && c.is_ascii_alphabetic() {
            let word: String = cs[i..].iter().take_while(|c| c.is_ascii_alphanumeric()).collect();
            if FUNCTIONS.contains(&word.as_str()) {
                if !want {
                    return no("two values with nothing between them: write * between them");
                }
                let j = i + word.chars().count();
                if cs[j..].iter().copied().find(|c| !c.is_whitespace()) != Some('(') {
                    return no(format!("write {word}(...) with a bracket"));
                }
                out += &word;
                i = j;
                continue;
            }
            if want {
                return no(format!("unknown function {word:?}; there are exp, log, log2 and sqrt"));
            }
        }
        if want && (c.is_ascii_digit() || c == '-' || c == '.') {
            let neg = c == '-';
            i += neg as usize;
            if !cs.get(i).is_some_and(|d| d.is_ascii_digit() || *d == '.') {
                return match after(i) {
                    Some('(') => no("write 0 - (...) for a minus before a bracket"),
                    Some('-') => no("two minus signs before a number: write one, or none"),
                    Some(d) if d.is_ascii_digit() => no("write the minus next to its number"),
                    Some(d) if calls && d.is_ascii_alphabetic() => no("a minus goes before a number only: write 0 - exp(...) for a minus before a function"),
                    Some(d) if vars && d.is_ascii_alphabetic() => no("a minus goes before a number only: write 0 - a for a minus before a variable"),
                    _ => missing(),
                };
            }
            let (whole, part, end) = digits(&cs, i)?;
            i = end;
            let (n, d) = fraction(&whole, &part)?;
            if after(i) == Some('^') {
                if neg {
                    return no("a minus before a power can be read two ways: write (-2)^2 for 4, or 0 - 2^2 for -4");
                }
                if d != "1" {
                    return no(POWER);
                }
            }
            let n = if neg && n != "0" { format!("-{n}") } else { n };
            out += &if d == "1" { n } else { format!("({n}/{d})") };
            want = false;
            continue;
        }
        match c {
            '(' if want => {
                open += 1;
                if open > MAX_BRACKETS {
                    return no(format!("more than {MAX_BRACKETS} brackets inside one another"));
                }
            }
            '+' if want => return no("leave out a plus before a number"),
            '*' if want && last == '*' => return no("write ^ for a power"),
            '*' | '/' | '^' | ')' if want => return missing(),
            '+' | '-' | '*' | '/' | '^' => {
                operators += 1;
                if operators > MAX_OPERATORS {
                    return no(format!("more than {MAX_OPERATORS} operators: ask for it in parts"));
                }
                (want, last) = (true, c);
            }
            ')' => open = open.saturating_sub(1),
            '(' | '0'..='9' => return no("two values with nothing between them: write * between them"),
            '.' => return no(POINT),
            'e' | 'E' if !want => return no("write 10^3 for e3"),
            _ => return Err(unreadable(c)),
        }
        out.push(c);
        i += 1;
    }
    if want { missing() } else { Ok(out) }
}

/// The expression with every bracket written out, and negative numbers in their own.
fn show(e: &Expr, n: u32) -> String {
    let i = n as usize;
    if e.kind[i] == N_LIT {
        let t = &e.lits[e.a[i] as usize];
        return if t.starts_with('-') && e.len() > 1 { format!("({t})") } else { t.clone() };
    }
    format!("({} {} {})", show(e, e.a[i]), op_symbol(e.op[i]), show(e, e.b[i]))
}

fn eval(text: &str) -> R<Reply> {
    let text = rewrite(text)?;
    let e = parse(&text).map_err(|e| match e {
        ExprError::UnbalancedOpen => "a bracket is never closed".to_string(),
        ExprError::UnbalancedClose(_) => "there is no bracket to close".to_string(),
        ExprError::TooDeep => format!("a decimal has more than {} brackets around it", MAX_BRACKETS - 1),
        e => format!("cannot read the expression ({e:?})"),
    })?;
    let read = show(&e, e.root);
    let s = solve(OP_EVAL_EXPR, &text, "", &limits_for(OP_EVAL_EXPR));
    let (r, status, steps) = (s.calls.result[0], s.calls.status[0], s.trace.kind.len());
    // the question shown must have this answer too
    let v = weaker(check_expr(&text, r, status, &s.arena), check_expr(&read, r, status, &s.arena));
    if status != ERR_NONE {
        return Ok(failed(read, status, POWER, "division by zero", v, steps));
    }
    Ok(judged(one_value(read, number(&s.arena, r)), v).bare("steps", steps))
}

// ------------------------------------------------------------------ matrices and units

/// One number, whole, a fraction or a decimal, in lowest terms.
fn one_number(text: &str) -> R<String> {
    let bad = || format!("cannot read {text:?} as one number, such as 3, -1/2 or 0.25");
    let t = text.trim();
    let (sign, t) = t.strip_prefix('-').map_or(("", t), |t| ("-", t));
    let cs: Vec<char> = t.chars().collect();
    let (whole, part, end) = digits(&cs, 0)?;
    if whole.is_empty() {
        return Err(bad());
    }
    let (n, d) = match &cs[end..] {
        [] => fraction(&whole, &part)?,
        ['/', rest @ ..] if part.is_empty() && !rest.is_empty() && rest.iter().all(|c| c.is_ascii_digit()) => {
            (fraction(&whole, "")?.0, fraction(&rest.iter().collect::<String>(), "")?.0)
        }
        _ => return Err(bad()),
    };
    if d == "0" {
        return no(format!("{text:?} divides by zero"));
    }
    if n == "0" {
        return Ok(n);
    }
    if d == "1" {
        return Ok(format!("{sign}{n}"));
    }
    if n.len().max(d.len()) > MAX_PART {
        return no(format!("a fraction here has at most {MAX_PART} digits above and below"));
    }
    let (n, d): (u128, u128) = (n.parse().map_err(|_| bad())?, d.parse().map_err(|_| bad())?);
    let (mut g, mut r) = (n, d);
    while r > 0 {
        (g, r) = (r, g % r);
    }
    Ok(if d == g { format!("{sign}{}", n / g) } else { format!("{sign}{}/{}", n / g, d / g) })
}

/// The rows of `[[1,2],[3,1/2]]`.
fn rows(text: &str) -> R<Vec<Vec<String>>> {
    let shape = || "write a matrix as [[1,2],[3,4]], with rows of the same length".to_string();
    let inside = |t: &str| t.trim().strip_prefix('[').and_then(|t| t.strip_suffix(']')).map(String::from).ok_or_else(shape);
    let inner = inside(&inside(text)?)?;
    let mut out: Vec<Vec<String>> = Vec::new();
    for (i, row) in inner.split(']').enumerate() {
        // after the first row: a comma, then the next bracket
        let row = if i == 0 { row } else { row.trim_start().strip_prefix(',').and_then(|r| r.trim_start().strip_prefix('[')).ok_or_else(shape)? };
        let row = row.split(',').map(one_number).collect::<R<Vec<_>>>()?;
        if out.first().is_some_and(|f| f.len() != row.len()) {
            return Err(shape());
        }
        out.push(row);
    }
    let cap = MAT_MAX_DIM as usize;
    if out.len() > cap || out[0].len() > cap {
        return no(format!("a matrix has at most {cap} rows and {cap} columns"));
    }
    Ok(out)
}

fn matrix(name: &str, texts: &[String]) -> R<Reply> {
    let Some(&(_, op, arity)) = MATRIX_OPS.iter().find(|o| o.0 == name) else {
        return no(format!("unknown matrix operation {name:?}; there are add, mul, transpose, rref, rank, det, inv and solve"));
    };
    if texts.len() != arity {
        return no(format!("{name} takes {arity} matri{}", if arity == 1 { "x" } else { "ces" }));
    }
    let (mut a, mut t, mut c) = (arena_new(), trace_new(), calls_new());
    let mut args = [NO_VALUE; 3];
    let mut read = name.to_string();
    for (k, text) in texts.iter().enumerate() {
        let rows = rows(text)?;
        let cells = rows.iter().flatten().map(|x| push_text(&mut a, x).ok_or("cannot read a cell".to_string())).collect::<R<Vec<u32>>>()?;
        args[k] = push_mat(&mut a, rows.len() as u32, rows[0].len() as u32, &cells);
        read += &format!(" {}", value_text(&a, args[k]));
    }
    call(op, args, &mut a, &mut t, &mut c, &limits_for(op));
    let (r, aux, status, steps, v) = (c.result[0], c.aux[0], c.status[0], t.kind.len(), all_calls(&a, &c));
    if status != ERR_NONE {
        let fit = if arity == 1 { "the matrix must be square" } else { "the sizes of the matrices do not fit" };
        return Ok(failed(read, status, fit, "the matrix has no inverse", v, steps));
    }
    let reply = match op {
        OP_RANK | OP_DET => one_value(read, number(&a, r)),
        OP_MAT_SOLVE if r == NO_VALUE => Reply::new(true).text("read", read).text("answer", "no solution").text("outcome", "none"),
        _ => {
            let reply = Reply::new(true).text("read", read).text("answer", value_text(&a, r));
            match op {
                OP_RREF => reply.bare("rank", value_text(&a, aux[0])),
                OP_MAT_SOLVE if to_i128(&a, aux[0]) == Some(SOLVE_UNIQUE as i128) => reply.text("outcome", "unique"),
                OP_MAT_SOLVE if to_i128(&a, aux[0]) == Some(SOLVE_INFINITE as i128) => {
                    reply.text("outcome", "infinite").text("null_space", value_text(&a, aux[1]))
                }
                OP_MAT_SOLVE => return Ok(judged(reply, V_WRONG)),
                _ => reply,
            }
        }
    };
    Ok(judged(reply, v).bare("steps", steps))
}

fn units([value, from, to]: &[String; 3]) -> R<Reply> {
    let unit = |name: &String| match UNIT_NAMES.iter().position(|u| u == name) {
        Some(u) => Ok(u as u8),
        None => no(format!("unknown unit {name:?}; there are {}", UNIT_NAMES.join(", "))),
    };
    let (value, f, g) = (one_number(value)?, unit(from)?, unit(to)?);
    let (mut a, mut t, mut c) = (arena_new(), trace_new(), calls_new());
    let x = push_text(&mut a, &value).ok_or("cannot read the value")?;
    let lim = limits_for(OP_RAT_MUL);
    let r = len_to_mm(&mut a, &mut t, &mut c, x, f, &lim).and_then(|mm| mm_to_unit(&mut a, &mut t, &mut c, mm, g, &lim));
    let (read, v, steps) = (format!("{value} {from} to {to}"), all_calls(&a, &c), t.kind.len());
    Ok(match r {
        Ok(r) => judged(one_value(read, number(&a, r)), v).bare("steps", steps),
        Err(_) => failed(read, c.status.last().copied().unwrap_or(ERR_BAD_ARG), "the conversion failed", "division by zero", v, steps),
    })
}

// ------------------------------------------------------------------ comparison

/// The six words `math_compare` takes for its operator.
const COMPARE_OPS: [&str; 6] = ["lt", "le", "eq", "ge", "gt", "ne"];

/// One side as the engine takes it: the rewritten text and its parse, or an error that names the side.
fn side(label: &str, text: &str) -> R<(String, Expr)> {
    let text = rewrite(text).map_err(|e| format!("{label} side: {e}"))?;
    let e = parse(&text).map_err(|e| {
        let why = match e {
            ExprError::UnbalancedOpen => "a bracket is never closed".to_string(),
            ExprError::UnbalancedClose(_) => "there is no bracket to close".to_string(),
            ExprError::TooDeep => format!("a decimal has more than {} brackets around it", MAX_BRACKETS - 1),
            e => format!("cannot read the expression ({e:?})"),
        };
        format!("{label} side: {why}")
    })?;
    Ok((text, e))
}

/// Whether the statement holds when left - right has this sign (-1, 0 or 1).
fn holds_for(op: &str, sign: i32) -> bool {
    match op {
        "lt" => sign < 0,
        "le" => sign <= 0,
        "eq" => sign == 0,
        "ge" => sign >= 0,
        "gt" => sign > 0,
        _ => sign != 0,
    }
}

/// `left op right`, both sides under `math_eval`'s rules: true or false, with the exact difference.
fn compare(left: &str, op: &str, right: &str) -> R<Reply> {
    if !COMPARE_OPS.contains(&op) {
        return no(format!("unknown comparison {op:?}; there are lt, le, eq, ge, gt and ne"));
    }
    // a side with a function call; a side with none stays on the path below
    if has_call(left) || has_call(right) {
        return calls::compare(left, op, right);
    }
    let ((lt, le), (rt, re)) = (side("left", left)?, side("right", right)?);
    let (lshown, rshown) = (show(&le, le.root), show(&re, re.root));
    let read = format!("({lshown} {op} {rshown})");
    let (mut a, mut t, mut c) = (arena_new(), trace_new(), calls_new());
    let lim = limits_for(OP_EVAL_EXPR);
    let mut values = [NO_VALUE; 2];
    let sides = [("left", &lt, &lshown, le), ("right", &rt, &rshown, re)];
    for (k, (label, text, shown, e)) in sides.into_iter().enumerate() {
        let ei = push_expr(&mut a, e);
        call(OP_EVAL_EXPR, [ei, NO_VALUE, NO_VALUE], &mut a, &mut t, &mut c, &lim);
        let (r, status) = (c.result[k], c.status[k]);
        // the question shown must have this answer too
        let v = weaker(check_expr(text, r, status, &a), check_expr(shown, r, status, &a));
        if status != ERR_NONE {
            let why = match status {
                ERR_DIV_BY_ZERO => "division by zero",
                ERR_TOO_LARGE => "the numbers get too large",
                ERR_STEP_CAP => "it takes too many steps",
                _ => POWER,
            };
            let reply = Reply::new(false).text("read", read).text("error", format!("{label} side: {why}"));
            return Ok(judged(reply, v).bare("steps", t.kind.len()));
        }
        values[k] = r;
    }
    let lim = limits_for(OP_RAT_SUB);
    call(OP_RAT_SUB, [values[0], values[1], NO_VALUE], &mut a, &mut t, &mut c, &lim);
    call(OP_RAT_CMP, [values[0], values[1], NO_VALUE], &mut a, &mut t, &mut c, &lim);
    // the sides' EVAL_EXPR calls were judged from their text; every other call is judged from the arena
    let mut v = (2..c.opcode.len()).fold(V_PASS, |v, i| weaker(v, check_call(c.opcode[i], c.args[i], c.result[i], c.aux[i], c.status[i], &a)));
    let steps = t.kind.len();
    if let Some(i) = (2..c.opcode.len()).find(|&i| c.status[i] != ERR_NONE) {
        return Ok(failed(read, c.status[i], "the difference could not be worked out", "division by zero", v, steps));
    }
    let difference = number(&a, c.result[2]);
    let sign = match int_text(&a, c.result[3]).as_str() {
        "-1" => -1,
        "0" => 0,
        "1" => 1,
        _ => return Ok(judged(Reply::new(false).text("read", read).text("error", "the comparison gave no sign"), V_WRONG)),
    };
    let holds = holds_for(op, sign);
    // the second route, from the text of the sides and again from `read`: both must reach this `holds` and this difference
    let want = CmpCheck::Holds { holds, difference: difference.clone() };
    let routes = [check_compare(&lt, op, &rt), check_compare_read(&read, op)];
    for found in routes {
        v = weaker(
            v,
            match found {
                f if f == want => V_PASS,
                CmpCheck::Unknown => V_ERROR_UNCHECKED,
                _ => V_WRONG,
            },
        );
    }
    if v != V_PASS {
        let reply = Reply::new(false).text("read", read).text("error", "the statement could not be proved either way");
        return Ok(judged(reply, v).bare("steps", steps));
    }
    let reply = Reply::new(true).text("read", read).bare("holds", holds).bare("proved", holds).bare("disproved", !holds);
    let reply = reply.text("verdict", if holds { "proved true" } else { "proved false" }).text("difference", &difference);
    let reply = match decimal(&difference) {
        Some((d, exact)) => reply.text("decimal", d).bare("decimal_exact", exact),
        None => reply,
    };
    Ok(reply.bare("steps", steps))
}

pub fn answer(ask: &Ask) -> Reply {
    match ask {
        Ask::Eval(e) => eval(e),
        Ask::Compare([l, op, r]) => compare(l, op, r),
        Ask::Matrix(op, ms) => matrix(op, ms),
        Ask::Units(u) => units(u),
        Ask::Numeric(fields) => numeric::numeric(fields),
        Ask::Identity { left, right, given } => identity::identity(left, right, given),
    }
    .unwrap_or_else(|why| refused(&why))
}

// ------------------------------------------------------------------ the two ways of asking

pub const USAGE: &str = "math_tool_server eval \"1/3 + 1/6\"
math_tool_server matrix det \"[[1,2],[3,4]]\"
math_tool_server units 5 ft mm
math_tool_server compare \"131328/30752\" le \"43/10\"   (op: lt le eq ge gt ne)
math_tool_server compare \"exp(1)\" lt \"3\"   (a side may call exp, log, log2 or sqrt)
math_tool_server            (JSON lines on stdin; math_numeric works only there, and math_numeric \"fn\":\"expr\" takes exp, log, log2 and sqrt inside an expression)
math_identity (JSON lines only): {\"id\":1,\"tool\":\"math_identity\",\"left\":\"(a+b)^2\",\"right\":\"a^2+2*a*b+b^2\",\"given\":[\"c = a+1\"]}   (variables are lower-case; \"given\" is optional)";

/// The question in a command line; an error is a command it does not know.
pub fn read_args(args: &[String]) -> R<Ask> {
    match args {
        [c, e] if c == "eval" => Ok(Ask::Eval(e.clone())),
        [c, op, ms @ ..] if c == "matrix" => Ok(Ask::Matrix(op.clone(), ms.to_vec())),
        [c, v, f, t] if c == "units" => Ok(Ask::Units([v.clone(), f.clone(), t.clone()])),
        [c, l, op, r] if c == "compare" => Ok(Ask::Compare([l.clone(), op.clone(), r.clone()])),
        [c, ..] if c == "compare" => no("compare takes a left side, one of lt le eq ge gt ne, and a right side: compare \"1/3\" eq \"2/6\""),
        [c, ..] if c == "eval" => no("eval takes one argument: put the expression in quotes"),
        [c, ..] if c == "units" => no("units takes a value, the unit it is in and the unit you want: units 5 ft mm"),
        [c, ..] if c == "identity" => no("math_identity takes JSON lines only: {\"id\":1,\"tool\":\"math_identity\",\"left\":\"(a+b)^2\",\"right\":\"a^2+2*a*b+b^2\"}"),
        _ => no(format!("unknown command; there are:\n{USAGE}")),
    }
}

enum Json {
    Text(String),
    /// a number as written
    Num(String),
    Bool(bool),
    List(Vec<String>),
}

/// JSON as this tool needs it: one flat object. Nothing nests, so nothing recurses.
struct Reader<'a>(std::iter::Peekable<std::str::Chars<'a>>);

impl Reader<'_> {
    fn space(&mut self) {
        while self.0.next_if(|c| matches!(c, ' ' | '\t' | '\r' | '\n')).is_some() {}
    }

    /// `c`, if it comes next after any spaces.
    fn eat(&mut self, c: char) -> bool {
        self.space();
        self.0.next_if_eq(&c).is_some()
    }

    fn hex4(&mut self) -> Option<u32> {
        (0..4).try_fold(0, |x, _| Some(x * 16 + self.0.next()?.to_digit(16)?))
    }

    fn string(&mut self) -> Option<String> {
        let mut s = String::new();
        if !self.eat('"') {
            return None;
        }
        loop {
            s.push(match self.0.next()? {
                '"' => return Some(s),
                '\\' => match self.0.next()? {
                    c @ ('"' | '\\' | '/') => c,
                    'b' => '\u{8}',
                    'f' => '\u{c}',
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    'u' => match self.hex4()? {
                        high @ 0xD800..=0xDBFF => {
                            if (self.0.next()?, self.0.next()?) != ('\\', 'u') {
                                return None;
                            }
                            let low = self.hex4()?.checked_sub(0xDC00).filter(|&l| l < 0x400)?;
                            char::from_u32(0x10000 + ((high - 0xD800) << 10) + low)?
                        }
                        h => char::from_u32(h)?,
                    },
                    _ => return None,
                },
                c if c < ' ' => return None,
                c => c,
            });
        }
    }

    fn digits(&mut self, s: &mut String) -> Option<()> {
        let n = s.len();
        while let Some(c) = self.0.next_if(char::is_ascii_digit) {
            s.push(c);
        }
        (s.len() > n).then_some(())
    }

    fn number(&mut self) -> Option<String> {
        let mut s = String::new();
        s.extend(self.0.next_if_eq(&'-'));
        let at = s.len();
        self.digits(&mut s)?;
        if s[at..].len() > 1 && s[at..].starts_with('0') {
            return None;
        }
        if let Some(c) = self.0.next_if_eq(&'.') {
            s.push(c);
            self.digits(&mut s)?;
        }
        if let Some(c) = self.0.next_if(|c| matches!(c, 'e' | 'E')) {
            s.push(c);
            s.extend(self.0.next_if(|c| matches!(c, '+' | '-')));
            self.digits(&mut s)?;
        }
        Some(s)
    }

    /// Items separated by commas, up to `end`.
    fn items(&mut self, end: char, mut item: impl FnMut(&mut Self) -> Option<()>) -> Option<()> {
        if self.eat(end) {
            return Some(());
        }
        loop {
            item(self)?;
            if self.eat(end) {
                return Some(());
            }
            if !self.eat(',') {
                return None;
            }
        }
    }

    fn value(&mut self) -> Option<Json> {
        if self.eat('[') {
            let mut out = Vec::new();
            self.items(']', |r| r.string().map(|s| out.push(s)))?;
            return Some(Json::List(out));
        }
        match self.0.peek()? {
            '"' => self.string().map(Json::Text),
            't' | 'f' => {
                let yes = *self.0.peek()? == 't';
                (if yes { "true" } else { "false" }).chars().all(|c| self.0.next() == Some(c)).then_some(Json::Bool(yes))
            }
            _ => self.number().map(Json::Num),
        }
    }

    /// One object, and nothing after it.
    fn object(&mut self) -> Option<Vec<(String, Json)>> {
        let mut out = Vec::new();
        if !self.eat('{') {
            return None;
        }
        self.items('}', |r| {
            let name = r.string()?;
            if !r.eat(':') {
                return None;
            }
            out.push((name, r.value()?));
            Some(())
        })?;
        self.space();
        self.0.next().is_none().then_some(out)
    }
}

/// The `id` to send back, as JSON, and the question in one line.
pub fn read_line(line: &[u8]) -> (String, R<Ask>) {
    let bad = || ("null".to_string(), no("not a line of JSON this tool can read: send one object with text, number or list-of-text fields"));
    let Ok(text) = std::str::from_utf8(line) else { return bad() };
    let Some(fields) = Reader(text.strip_prefix('\u{feff}').unwrap_or(text).chars().peekable()).object() else { return bad() };
    let id = match fields.iter().find(|f| f.0 == "id") {
        None => "null".to_string(),
        Some((_, Json::Text(s))) => json_str(s),
        Some((_, Json::Num(n))) => n.clone(),
        Some((_, Json::List(_) | Json::Bool(_))) => return bad(),
    };
    match question(&fields) {
        Ok(ask) if line.len() > MAX_LINE && !matches!(ask, Ask::Numeric(_)) => (id, no("a line has at most 64 KB, except for math_numeric")),
        ask => (id, ask),
    }
}

fn question(fields: &[(String, Json)]) -> R<Ask> {
    if fields.len() > 20 {
        return no("too many fields");
    }
    for (i, (name, _)) in fields.iter().enumerate() {
        if fields[..i].iter().any(|f| f.0 == *name) {
            return no(format!("the field {name:?} is there twice"));
        }
    }
    let text = |name: &str| match fields.iter().find(|f| f.0 == name) {
        Some((_, Json::Text(s))) => Ok(s.clone()),
        // a number's own text, never a float
        Some((_, Json::Num(n))) if name == "value" => Ok(n.clone()),
        Some(_) => no(format!("the field {name:?} must be text")),
        None => no(format!("the field {name:?} is missing")),
    };
    let only = |names: &[&str]| match fields.iter().find(|f| f.0 != "id" && f.0 != "tool" && !names.contains(&f.0.as_str())) {
        Some((name, _)) => no(format!("unknown field {name:?}")),
        None => Ok(()),
    };
    match text("tool")?.as_str() {
        "math_eval" => {
            only(&["expr"])?;
            Ok(Ask::Eval(text("expr")?))
        }
        "math_matrix" => {
            only(&["op", "matrices"])?;
            match fields.iter().find(|f| f.0 == "matrices") {
                Some((_, Json::List(ms))) => Ok(Ask::Matrix(text("op")?, ms.clone())),
                _ => no("the field \"matrices\" must be a list of text, such as [\"[[1,2],[3,4]]\"]"),
            }
        }
        "math_units" => {
            only(&["value", "from", "to"])?;
            Ok(Ask::Units([text("value")?, text("from")?, text("to")?]))
        }
        "math_compare" => {
            only(&["left", "op", "right"])?;
            Ok(Ask::Compare([text("left")?, text("op")?, text("right")?]))
        }
        "math_identity" => {
            only(&["left", "right", "given"])?;
            let given = match fields.iter().find(|f| f.0 == "given") {
                None => Vec::new(),
                Some((_, Json::List(g))) => g.clone(),
                Some(_) => return no("the field \"given\" must be a list of text, such as [\"c = 1 - a - b\"]"),
            };
            Ok(Ask::Identity { left: text("left")?, right: text("right")?, given })
        }
        "math_numeric" => {
            let text = |(name, v): &(String, Json)| match v {
                Json::Text(s) | Json::Num(s) => Ok((name.clone(), s.clone())),
                Json::Bool(b) => Ok((name.clone(), b.to_string())),
                Json::List(_) => no(format!("the field {name:?} is one text: \"2.1 0.3\"")),
            };
            Ok(Ask::Numeric(fields.iter().filter(|f| f.0 != "id" && f.0 != "tool").map(text).collect::<R<Vec<_>>>()?))
        }
        t => no(format!("unknown tool {t:?}; there are math_eval, math_matrix, math_units, math_numeric, math_compare and math_identity")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A disagreement, or a verdict without words of its own, gives no answer.
    #[test]
    fn only_a_pass_is_proved() {
        for v in 0..=255u8 {
            let r = judged(Reply::new(true).text("read", "q").text("answer", "7"), v);
            assert_eq!(r.get("proved").unwrap(), (v == V_PASS).to_string(), "{v}");
            assert_eq!(r.get("verdict").is_some_and(|t| t.contains("proved")), v == V_PASS, "{v}");
            let known = [V_PASS, V_RESIDUE_CHECKED, V_ERROR_UNCHECKED, V_ERROR_CONFIRMED].contains(&v);
            assert_eq!((r.get("answer").is_some(), r.get("ok").unwrap()), (known, known.to_string()), "{v}");
            assert_eq!((weaker(v, V_PASS), weaker(V_PASS, v)), (v, v));
        }
        assert_eq!(weaker(V_WRONG, V_ERROR_UNCHECKED), V_WRONG);
        assert_eq!(weaker(V_ERROR_UNCHECKED, V_RESIDUE_CHECKED), V_ERROR_UNCHECKED);
    }
}
