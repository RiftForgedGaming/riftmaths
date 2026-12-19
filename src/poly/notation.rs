//! Polynomial problems as text. A problem is `POLY_GCD(f; g)`, with the opcode's own name, or a bare
//! expression, which is expanded. An expression is sums, differences, products, whole powers and brackets over x.
//!
//! The parser does no arithmetic. Text that `parse_poly` accepts is read whole; anything else is worked out from left to right by
//! ordinary traced `POLY_*` calls in one run, so `check_trace` judges every one. `check_poly_text` checks the reading.
//!
//! Text that could be read two ways is refused: a product without `*` is read only before `(`, and a term ends after `/ number`.

use super::{parse_poly, POLY_MAX_DEGREE};
use crate::engine::{call, Limits};
use crate::tools::*;
use crate::trace::*;
use crate::value::*;

/// Calls in one problem.
pub const MAX_CALLS: usize = 64;
pub const MAX_POWER: u32 = 64;
const MAX_BRACKETS: usize = 64;
const MAX_TEXT: usize = 20_000;

/// One worked problem.
#[derive(Clone, Debug)]
pub struct PolyRun {
    pub arena: Arena,
    pub trace: Trace,
    pub calls: Calls,
    /// The opcode named, or `OP_NONE` for an expression.
    pub op: u16,
    /// The answer (the last call's result, or the polynomial itself when nothing had to be worked out); `NO_VALUE` after an error.
    pub value: u32,
    /// The last call's status. After an error in an argument, the opcode named was never called.
    pub status: u8,
}

type Read<T> = Result<T, String>;

fn no<T>(why: impl Into<String>) -> Read<T> {
    Err(why.into())
}

struct Reader<'a> {
    run: PolyRun,
    asked: usize,
    limits: &'a Limits,
}

/// Reads and works out a problem, or says why the text is refused. A call that fails is not a refusal: see `PolyRun::status`.
pub fn run_text(text: &str, limits: &Limits) -> Result<PolyRun, String> {
    let run = PolyRun { arena: arena_new(), trace: trace_new(), calls: calls_new(), op: OP_NONE, value: NO_VALUE, status: ERR_NONE };
    let mut r = Reader { run, asked: 0, limits };
    r.run.value = r.problem(text.trim())?;
    Ok(r.run)
}

/// Where the bracket that opens at `open` closes.
fn closing(cs: &[char], open: usize) -> Read<usize> {
    let mut depth = 0;
    for (i, &c) in cs.iter().enumerate().skip(open) {
        match c {
            '(' => depth += 1,
            ')' if depth == 1 => return Ok(i),
            ')' => depth -= 1,
            _ => {}
        }
    }
    no("a ( is never closed")
}

impl Reader<'_> {
    fn problem(&mut self, text: &str) -> Read<u32> {
        if text.len() > MAX_TEXT {
            return no("the text is too long");
        }
        if let Some(c) = text.chars().find(|c| !c.is_ascii()) {
            return no(format!("{c} is not read"));
        }
        if !text.starts_with("POLY_") {
            return self.expression(text, 0);
        }
        let (name, rest) = text.split_once('(').ok_or("expected ( after the opcode")?;
        let inner = rest.strip_suffix(')').ok_or("expected ) at the end")?;
        let Some(tool) = TOOLS.iter().find(|t| t.name == name && is_poly_op(t.opcode)) else {
            return no(format!("{name} is not a polynomial opcode"));
        };
        if inner.contains('_') {
            return no("an opcode cannot be written inside another");
        }
        let parts: Vec<&str> = inner.split(';').collect();
        if parts.len() != tool.arity as usize {
            return no(format!("{name} takes {} argument(s), with ; between them", tool.arity));
        }
        self.run.op = tool.opcode;
        let mut args = [NO_VALUE; 3];
        for (slot, part) in args.iter_mut().zip(parts) {
            *slot = self.expression(part, 0)?;
        }
        self.call(tool.opcode, args)
    }

    /// After a call that failed, the rest of the text is still read, but nothing more is worked out.
    fn call(&mut self, op: u16, args: [u32; 3]) -> Read<u32> {
        let r = &mut self.run;
        self.asked += 1;
        if self.asked > MAX_CALLS {
            return no(format!("more than {MAX_CALLS} operations"));
        }
        if r.status != ERR_NONE {
            return Ok(NO_VALUE);
        }
        let id = call(op, args, &mut r.arena, &mut r.trace, &mut r.calls, self.limits) as usize;
        r.status = r.calls.status[id];
        Ok(r.calls.result[id])
    }

    fn leaf(&mut self, text: &str) -> Read<u32> {
        let v = parse_poly(&mut self.run.arena, text)?;
        if poly_exps(&self.run.arena, v).first().is_some_and(|&d| d > POLY_MAX_DEGREE) {
            return no(format!("a power of x above {POLY_MAX_DEGREE}"));
        }
        Ok(v)
    }

    fn expression(&mut self, text: &str, depth: usize) -> Read<u32> {
        if depth > MAX_BRACKETS {
            return no("too many brackets inside each other");
        }
        if let Ok(v) = self.leaf(text) {
            return Ok(v);
        }
        // the terms: a + or - outside brackets starts one
        let (mut terms, mut start, mut open) = (Vec::new(), 0, 0usize);
        let mut minus = false;
        for (i, c) in text.char_indices() {
            match c {
                '(' => open += 1,
                ')' if open == 0 => return no("a ) was never opened"),
                ')' => open -= 1,
                '+' | '-' if open == 0 => {
                    let before = text[start..i].trim();
                    if !before.is_empty() {
                        terms.push((minus, before));
                    } else if start > 0 || !terms.is_empty() {
                        return no("two signs in a row");
                    }
                    (minus, start) = (c == '-', i + 1);
                }
                _ => {}
            }
        }
        terms.push((minus, text[start..].trim()));
        let mut sum = None;
        for (minus, term) in terms {
            let t = self.term(term, depth)?;
            sum = Some(match (sum, minus) {
                (None, false) => t,
                (None, true) => {
                    let zero = push_poly(&mut self.run.arena, 1, &[], &[]);
                    self.call(OP_POLY_SUB, [zero, t, NO_VALUE])?
                }
                (Some(s), false) => self.call(OP_POLY_ADD, [s, t, NO_VALUE])?,
                (Some(s), true) => self.call(OP_POLY_SUB, [s, t, NO_VALUE])?,
            });
        }
        sum.map_or_else(|| no("nothing to read"), Ok)
    }

    /// Factors, from left to right.
    fn term(&mut self, text: &str, depth: usize) -> Read<u32> {
        let refused = match self.leaf(text) {
            Ok(v) => return Ok(v),
            Err(e) => e,
        };
        let cs: Vec<char> = text.chars().collect();
        let skip = |mut i: usize| {
            while cs.get(i) == Some(&' ') {
                i += 1;
            }
            i
        };
        let number = |mut i: usize| {
            let from = i;
            while cs.get(i).is_some_and(|c| c.is_ascii_digit()) {
                i += 1;
            }
            (cs[from..i].iter().collect::<String>(), i)
        };
        // x or x^k, after any coefficient that starts at `from`
        let power_of_x = |i: usize| {
            let j = skip(i + 1);
            if cs.get(j) == Some(&'^') {
                number(skip(j + 1)).1
            } else {
                i + 1
            }
        };
        let mut product = None;
        let mut i = 0;
        loop {
            let (factor, next) = match cs.get(i) {
                Some('(') => {
                    let close = closing(&cs, i)?;
                    let inner: String = cs[i + 1..close].iter().collect();
                    let after = skip(close + 1);
                    if cs.get(after) == Some(&'x') && inner.contains('/') {
                        // (1/2)x^3, as `parse_poly` reads it
                        let end = power_of_x(after);
                        (self.leaf(&cs[i..end].iter().collect::<String>())?, end)
                    } else {
                        let base = self.expression(&inner, depth + 1)?;
                        if cs.get(after) == Some(&'^') {
                            let (n, end) = number(skip(after + 1));
                            match n.parse::<u32>() {
                                Ok(k) if (2..=MAX_POWER).contains(&k) && !n.starts_with('0') => (self.power(base, k)?, end),
                                _ => return no(format!("a power is a whole number from 2 to {MAX_POWER}")),
                            }
                        } else {
                            (base, close + 1)
                        }
                    }
                }
                Some(c) if c.is_ascii_digit() || *c == 'x' => {
                    let after = skip(number(i).1);
                    let end = if cs.get(after) == Some(&'x') { power_of_x(after) } else { number(i).1 };
                    (self.leaf(&cs[i..end].iter().collect::<String>())?, end)
                }
                Some(c) => return no(format!("{c} is not expected here")),
                None => return no("a term or a factor is missing"),
            };
            let first = product.is_none();
            let plain_number = cs[i..next].iter().all(|c| c.is_ascii_digit());
            let so_far = match product {
                None => factor,
                Some(p) => self.call(OP_POLY_MUL, [p, factor, NO_VALUE])?,
            };
            product = Some(so_far);
            i = skip(next);
            match cs.get(i) {
                None => return Ok(so_far),
                Some('*') => i = skip(i + 1),
                Some('(') => {}
                Some('/') => {
                    // a fraction that `parse_poly` refused, such as 2/4
                    if first && plain_number {
                        return Err(refused);
                    }
                    let (n, end) = number(skip(i + 1));
                    if n.is_empty() || n.starts_with('0') {
                        return no("only a whole number above 0 may follow /");
                    }
                    if skip(end) != cs.len() {
                        return no("after a division by a number the term ends: use brackets");
                    }
                    let a = &mut self.run.arena;
                    let c = push_text(a, &if n == "1" { n } else { format!("1/{n}") }).unwrap();
                    let c = push_poly(a, 1, &[c], &[0]);
                    return self.call(OP_POLY_MUL, [so_far, c, NO_VALUE]);
                }
                Some(c) => return no(format!("{c} is not expected here: a product needs * unless a ( follows")),
            }
        }
    }

    /// By squaring, from the exponent's highest bit.
    fn power(&mut self, base: u32, k: u32) -> Read<u32> {
        let mut r = base;
        for bit in (0..k.ilog2()).rev() {
            r = self.call(OP_POLY_MUL, [r, r, NO_VALUE])?;
            if k >> bit & 1 == 1 {
                r = self.call(OP_POLY_MUL, [r, base, NO_VALUE])?;
            }
        }
        Ok(r)
    }
}
