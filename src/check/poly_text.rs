//! Whether a polynomial problem's text was read rightly. Right calls on a misread problem would pass every other
//! check. This shares no code with the parser (`poly/notation.rs`): it reads the text by the usual rules of precedence, multiplies it out with
//! the checker's own whole numbers and compares exactly.

use super::*;
use crate::poly::PolyRun;

/// A polynomial with a common denominator, lowest power first.
type Value = (Vec<Big>, Big);

/// Past this degree nothing is multiplied out: every opcode refuses it anyway.
const MAX_READ: usize = 256;

struct Text<'a> {
    s: &'a [u8],
    i: usize,
    depth: usize,
    too_big: bool,
}

fn add(x: &Value, y: &Value, minus: bool) -> Value {
    let mut out = vec![Big::zero(); x.0.len().max(y.0.len())];
    for (i, c) in x.0.iter().enumerate() {
        out[i] = c.mul(&y.1);
    }
    for (i, c) in y.0.iter().enumerate() {
        let t = c.mul(&x.1);
        out[i] = out[i].add(&if minus { t.neg() } else { t });
    }
    (out, x.1.mul(&y.1))
}

impl Text<'_> {
    fn peek(&mut self) -> u8 {
        while self.s.get(self.i) == Some(&b' ') {
            self.i += 1;
        }
        self.s.get(self.i).copied().unwrap_or(0)
    }

    fn eat(&mut self, c: u8) -> bool {
        let found = self.peek() == c;
        self.i += found as usize;
        found
    }

    fn number(&mut self) -> Option<Big> {
        self.peek();
        let from = self.i;
        while self.s.get(self.i).is_some_and(u8::is_ascii_digit) {
            self.i += 1;
        }
        let digits: Vec<u8> = self.s[from..self.i].iter().rev().map(|c| c - b'0').collect();
        (!digits.is_empty()).then(|| Big::of_digits(&digits))
    }

    fn times(&mut self, x: &Value, y: &Value) -> Option<Value> {
        if x.0.len() + y.0.len() > MAX_READ {
            self.too_big = true;
            return None;
        }
        Some((mul_big_poly(&x.0, &y.0), x.1.mul(&y.1)))
    }

    /// `[+-] term ([+-] term)*`
    fn sum(&mut self) -> Option<Value> {
        self.depth += 1;
        if self.depth > 100 {
            self.too_big = true;
            return None;
        }
        let mut total = (vec![Big::zero()], Big::of_u64(1));
        let mut first = true;
        loop {
            let minus = match self.peek() {
                b'-' => true,
                b'+' => false,
                _ if first => false,
                _ => break,
            };
            if matches!(self.peek(), b'+' | b'-') {
                self.i += 1;
            }
            first = false;
            let t = self.product()?;
            total = add(&total, &t, minus);
        }
        self.depth -= 1;
        Some(total)
    }

    /// `power ((* or nothing) power | / number)*`
    fn product(&mut self) -> Option<Value> {
        let mut p = self.power()?;
        loop {
            match self.peek() {
                b'*' => {
                    self.i += 1;
                    let q = self.power()?;
                    p = self.times(&p, &q)?;
                }
                b'/' => {
                    self.i += 1;
                    let n = self.number().filter(|n| !n.is_zero())?;
                    p.1 = p.1.mul(&n);
                    // what 1/2x means is a matter of taste
                    return matches!(self.peek(), b'+' | b'-' | b')' | b';' | 0).then_some(p);
                }
                b'(' | b'x' => {
                    let q = self.power()?;
                    p = self.times(&p, &q)?;
                }
                _ => return Some(p),
            }
        }
    }

    fn power(&mut self) -> Option<Value> {
        let one = Big::of_u64(1);
        let base = match self.peek() {
            b'(' => {
                self.i += 1;
                let v = self.sum()?;
                if !self.eat(b')') {
                    return None;
                }
                v
            }
            b'x' => {
                self.i += 1;
                (vec![Big::zero(), one.clone()], one.clone())
            }
            _ => (vec![self.number()?], one.clone()),
        };
        if !self.eat(b'^') {
            return Some(base);
        }
        let k = limbs_u64(&self.number()?.mag)?;
        if self.peek() == b'^' {
            return None;
        }
        if k as usize > MAX_READ {
            self.too_big = true;
            return None;
        }
        let mut r = (vec![one.clone()], one);
        for _ in 0..k {
            r = self.times(&r, &base)?;
        }
        Some(r)
    }
}

/// Whether the polynomial row `v` is the value read.
fn is_value(a: &Arena, v: u32, (num, den): &Value) -> bool {
    let Some(p) = psmall(a, v) else { return false };
    let mut left: Vec<bool> = num.iter().map(|c| !c.is_zero()).collect();
    for (&e, &c) in p.es.iter().zip(&p.cs) {
        let (n, d) = parts(a, c);
        match num.get(e as usize) {
            Some(want) if n.mul(den) == want.mul(&d) => left[e as usize] = false,
            _ => return false,
        }
    }
    left.iter().all(|x| !x)
}

/// `V_PASS` when the opcode, every argument in order, and the answer reported are what the text asks for; `V_WRONG` when one is not, or when the
/// text cannot be read; `V_ERROR_UNCHECKED` when it is too big to multiply out, or an argument's own arithmetic was refused.
pub fn check_poly_text(text: &str, run: &PolyRun) -> u8 {
    bounded(|| judge(text, run))
}

fn judge(text: &str, run: &PolyRun) -> u8 {
    let (a, c) = (&run.arena, &run.calls);
    let text = text.trim();
    let name = text.split('(').next().unwrap_or("");
    let op = if name.starts_with("POLY_") { (0..TOOLS.len() as u16).find(|&o| is_poly_op(o) && tool_name(o) == name) } else { Some(OP_NONE) };
    let Some(op) = op else { return V_WRONG };
    let body = if op == OP_NONE { text } else { text[name.len() + 1..].strip_suffix(')').unwrap_or("") };
    let mut t = Text { s: body.as_bytes(), i: 0, depth: 0, too_big: false };
    let mut read = Vec::new();
    loop {
        let v = t.sum();
        if t.too_big {
            return V_ERROR_UNCHECKED;
        }
        let Some(v) = v else { return V_WRONG };
        read.push(v);
        if !t.eat(b';') {
            break;
        }
    }
    if t.peek() != 0 || run.op != op {
        return V_WRONG;
    }
    let last = c.opcode.len().checked_sub(1);
    // the answer reported is the last call's
    if let Some(k) = last {
        if run.status != c.status[k] || run.value != c.result[k] {
            return V_WRONG;
        }
    } else if run.status != ERR_NONE {
        return V_WRONG;
    }
    if op == OP_NONE {
        return match run.status {
            ERR_NONE if read.len() == 1 && is_value(a, run.value, &read[0]) => V_PASS,
            ERR_NONE => V_WRONG,
            _ => V_ERROR_UNCHECKED,
        };
    }
    let arity = TOOLS[op as usize].arity as usize;
    let Some(k) = last else { return V_WRONG };
    if c.opcode[k] != op {
        // an argument's own arithmetic stopped first
        return if run.status != ERR_NONE { V_ERROR_UNCHECKED } else { V_WRONG };
    }
    // an argument may itself end in a call of the same opcode that was refused: then this one was never made
    let same = read.len() == arity && read.iter().zip(c.args[k]).all(|(v, x)| is_value(a, x, v));
    match same {
        true => V_PASS,
        false if run.status == ERR_TOO_LARGE || run.status == ERR_STEP_CAP => V_ERROR_UNCHECKED,
        false => V_WRONG,
    }
}
