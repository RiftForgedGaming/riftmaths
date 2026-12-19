//! Expressions as text: `x^2 + a*sin(x)`, `d/dx f`, `d/dx f = g`, with `where p = ..., q = ...` after any of them.
//! The parser does no arithmetic. Text that could be read two ways is refused.

use std::collections::BTreeSet;

use super::*;

/// The most parts allowed on the left of the `=`.
pub const MAX_LEFT: usize = 60;
/// The most parts allowed on the right of the `=`, where a derivative's answer can be much longer than what it comes from.
pub const MAX_RIGHT: usize = 600;
const MAX_BRACKETS: usize = 64;
const MAX_LETTERS: usize = 16;
const MAX_ARGUMENTS: usize = 16;
const MAX_DIGITS: usize = 200;
const MAX_TEXT: usize = 64_000;

/// What was asked, as it stands: not yet in the fixed form.
#[derive(Clone, Debug)]
pub struct Question {
    pub arena: Arena,
    /// The letter after `d/d`.
    pub letter: Option<u32>,
    pub left: u32,
    pub right: Option<u32>,
}

impl Question {
    /// How the text was read: the meanings put in, and every bracket written.
    pub fn read(&self) -> String {
        let side = |v| expr_text(&self.arena, v, true);
        let left = match self.letter {
            Some(l) => format!("d/d{} ({})", expr_text(&self.arena, l, true), side(self.left)),
            None => side(self.left),
        };
        self.right.map_or(left.clone(), |r| format!("{left} = {}", side(r)))
    }
}

type Read<T> = Result<T, String>;

fn no<T>(why: impl Into<String>) -> Read<T> {
    Err(why.into())
}

#[derive(Clone, Debug, PartialEq)]
enum Token {
    Number(String),
    Word(String),
    Sign(char),
}
use Token::*;

fn run(cs: &[char], i: &mut usize, ok: fn(&char) -> bool) -> String {
    let s: String = cs[*i..].iter().take_while(|c| ok(c)).collect();
    *i += s.len();
    s
}

fn tokens(text: &str) -> Read<Vec<Token>> {
    if text.len() > MAX_TEXT {
        return no("the text is too long");
    }
    let digit = char::is_ascii_digit;
    let cs: Vec<char> = text.chars().collect();
    let (mut out, mut i) = (Vec::new(), 0);
    while i < cs.len() {
        match cs[i] {
            c if c.is_whitespace() => i += 1,
            c if digit(&c) => {
                let mut n = run(&cs, &mut i, digit);
                if cs.get(i) == Some(&'.') {
                    i += 1;
                    let after = run(&cs, &mut i, digit);
                    if after.is_empty() {
                        return no("a digit must follow the decimal point");
                    }
                    n = format!("{n}.{after}");
                }
                if n.len() > MAX_DIGITS {
                    return no(format!("a number has more than {MAX_DIGITS} digits"));
                }
                out.push(Number(n));
            }
            c if c.is_ascii_lowercase() => {
                let mut w = run(&cs, &mut i, char::is_ascii_lowercase);
                if cs.get(i) == Some(&'_') {
                    i += 1;
                    w = format!("{w}_{}", run(&cs, &mut i, digit));
                }
                out.push(Word(w));
            }
            c if c.is_ascii_uppercase() => return no(format!("{c} is not read: letters are small")),
            '.' => return no("write 0.5, not .5"),
            c if "+-*/^()=,".contains(c) => {
                i += 1;
                out.push(Sign(c));
            }
            c => return no(format!("{c} is not read")),
        }
    }
    Ok(out)
}

/// The code of a letter, if the word is one.
fn letter(w: &str) -> Read<u32> {
    let (name, number) = w.split_once('_').map_or((w, None), |(n, k)| (n, Some(k)));
    if name.len() != 1 {
        let product = name.chars().map(|c| c.to_string()).collect::<Vec<_>>().join("*");
        return no(format!("{w} is not known: for a product, write {product}"));
    }
    if name == "e" {
        return no("e is not read as a letter: write exp(1), or exp(x) for a power of e");
    }
    let code = (name.as_bytes()[0] - b'a') as u32;
    match number {
        None => Ok(code),
        Some(k) if !k.is_empty() && k.len() <= 3 && (k == "0" || !k.starts_with('0')) => Ok(code + 26 * (k.parse::<u32>().unwrap() + 1)),
        _ => no(format!("{w}: a letter's number is 0 to 999")),
    }
}

/// Reads a question, or says why it is refused.
pub fn read(text: &str) -> Read<Question> {
    let all = tokens(text)?;
    let place = all.iter().position(|t| *t == Word("where".into()));
    let (asked, meanings) = all.split_at(place.unwrap_or(all.len()));
    let mut r = Reader { arena: arena_new(), tokens: &[], at: 0, depth: 0, limit: MAX_RIGHT, meanings: Vec::new() };

    // an optional `d/dz` in front: the letter the question varies in
    let mut varies = None;
    let mut asked = asked;
    if let [Word(d), Sign('/'), Word(z), rest @ ..] = asked {
        if d == "d" && z.len() > 1 && z.starts_with('d') {
            varies = Some(letter(&z[1..])?);
            asked = rest;
        }
    }

    // the meanings are read from the last, so each may use those after it
    if place.is_some() {
        if meanings[1..].contains(&meanings[0]) {
            return no("there is more than one `where`");
        }
        let mut parts: Vec<(u32, &[Token])> = Vec::new();
        for m in meanings[1..].split(|t| *t == Sign(',')) {
            let [Word(w), Sign('='), rest @ ..] = m else { return no("after `where` write p = ..., q = ...") };
            let code = letter(w)?;
            if varies == Some(code) {
                return no(format!("{w} varies, so `where` can't give it a meaning"));
            }
            if parts.iter().any(|p| p.0 == code) {
                return no(format!("{w} has two meanings"));
            }
            parts.push((code, rest));
        }
        r.meanings = parts.iter().map(|p| (p.0, None)).collect();
        for (i, (_, text)) in parts.iter().enumerate().rev() {
            r.meanings[i].1 = Some(r.whole(text)?);
        }
    }

    let sides: Vec<&[Token]> = asked.split(|t| *t == Sign('=')).collect();
    if sides.len() > 2 {
        return no("there is more than one =");
    }
    if sides.len() == 2 && varies.is_none() {
        return no("only a derivative can be compared: write d/dx before it");
    }
    r.limit = MAX_LEFT;
    let left = r.whole(sides[0])?.0;
    r.limit = MAX_RIGHT;
    let right = if sides.len() == 2 { Some(r.whole(sides[1])?.0) } else { None };

    let (mut letters, mut arguments) = (BTreeSet::from_iter(varies), BTreeSet::new());
    for side in [Some(left), right].into_iter().flatten() {
        collect(&r.arena, side, &mut letters, &mut arguments);
    }
    if letters.len() > MAX_LETTERS {
        return no(format!("more than {MAX_LETTERS} letters"));
    }
    if arguments.len() > MAX_ARGUMENTS {
        return no(format!("functions of more than {MAX_ARGUMENTS} different things"));
    }
    let letter = varies.map(|code| push_node(&mut r.arena, E_LETTER, code, &[]));
    Ok(Question { arena: r.arena, letter, left, right })
}

fn collect(a: &Arena, v: u32, letters: &mut BTreeSet<u32>, arguments: &mut BTreeSet<String>) {
    match expr_kind(a, v) {
        None => return,
        Some(E_LETTER) => {
            letters.insert(a.den[v as usize]);
        }
        Some(f) if f >= E_FUNCTION => {
            arguments.insert(expr_text(a, expr_parts(a, v)[0], false));
        }
        _ => {}
    }
    expr_parts(a, v).iter().for_each(|&p| collect(a, p, letters, arguments));
}

/// A row, and how many parts it has.
type Part = (u32, usize);

struct Reader<'a> {
    arena: Arena,
    tokens: &'a [Token],
    at: usize,
    depth: usize,
    limit: usize,
    /// The meaning of each `where` letter: `None` while it is not read yet.
    meanings: Vec<(u32, Option<Part>)>,
}

impl<'a> Reader<'a> {
    fn whole(&mut self, tokens: &'a [Token]) -> Read<Part> {
        (self.tokens, self.at, self.depth) = (tokens, 0, 0);
        let v = self.sum()?;
        match self.next() {
            None => Ok(v),
            Some(Sign(')')) => no("a ) was never opened"),
            Some(t) => no(format!("{} is not expected here", said(t))),
        }
    }

    fn next(&self) -> Option<&'a Token> {
        self.tokens.get(self.at)
    }

    fn take(&mut self, c: char) -> bool {
        let yes = self.next() == Some(&Sign(c));
        self.at += yes as usize;
        yes
    }

    fn node(&mut self, what: u32, data: i32, parts: &[Part]) -> Read<Part> {
        // the signs between the terms count as parts, so a + b + c has two
        let count = parts.len().saturating_sub(1).max(1) + parts.iter().map(|p| p.1).sum::<usize>();
        if count > self.limit {
            return no(format!("more than {} parts", self.limit));
        }
        let rows: Vec<u32> = parts.iter().map(|p| p.0).collect();
        Ok((push_node(&mut self.arena, what, data as u32, &rows), count))
    }

    fn number(&mut self, n: i128) -> u32 {
        push_i128(&mut self.arena, n)
    }

    fn minus(&mut self, p: Part) -> Read<Part> {
        let minus = self.number(-1);
        self.node(E_PRODUCT, 0, &[(minus, 0), p])
    }

    fn sum(&mut self) -> Read<Part> {
        let mut terms = vec![if self.take('-') {
            if let (Some(Number(n)), Some(Sign('^'))) = (self.next(), self.tokens.get(self.at + 1)) {
                return no(format!("-{n}^ can be read two ways: write (-{n})^ or 0 - {n}^"));
            }
            let t = self.term()?;
            self.minus(t)?
        } else {
            self.term()?
        }];
        loop {
            let next = if self.take('+') {
                self.term()?
            } else if self.take('-') {
                // the sign of a difference is not counted as a part; its term's count is kept
                let (t, n) = self.term()?;
                (self.minus((t, n))?.0, n)
            } else {
                return if terms.len() == 1 { Ok(terms[0]) } else { self.node(E_SUM, 0, &terms) };
            };
            terms.push(next);
        }
    }

    fn plain_number(&self) -> bool {
        matches!(self.next(), Some(Number(_))) && self.tokens.get(self.at + 1) != Some(&Sign('^'))
    }

    fn term(&mut self) -> Read<Part> {
        // a plain number may stand right before what it multiplies, but not after a `/`
        let mut plain = self.plain_number();
        let mut factors = vec![self.factor()?];
        loop {
            if self.take('*') {
                plain = self.plain_number();
                factors.push(self.factor()?);
            } else if self.take('/') {
                let (f, n) = self.factor()?;
                plain = false;
                let under = push_node(&mut self.arena, E_POWER, -1i32 as u32, &[f]);
                factors.push((under, n));
            } else {
                match self.next() {
                    Some(Word(_) | Sign('(')) if plain => {
                        factors.push(self.factor()?);
                        plain = false;
                    }
                    Some(t @ (Word(_) | Sign('(') | Number(_))) => {
                        return no(format!("a product needs a *, or a fraction its brackets, before {}", said(t)));
                    }
                    _ => return if factors.len() == 1 { Ok(factors[0]) } else { self.node(E_PRODUCT, 0, &factors) },
                }
            }
        }
    }

    fn factor(&mut self) -> Read<Part> {
        let base = self.single()?;
        if !self.take('^') {
            return Ok(base);
        }
        let open = self.take('(');
        let minus = open && self.take('-');
        let n = match self.next() {
            Some(Number(n)) => n.parse::<i32>().ok().filter(|n| (1..=MAX_POWER).contains(n)),
            Some(Sign('-')) => return no("a negative power needs brackets: x^(-1)"),
            _ => None,
        };
        self.at += 1;
        let closed = !open || self.take(')');
        let Some(n) = n.filter(|_| closed) else {
            return no(format!("a power is a whole number from 1 to {MAX_POWER}, or (-1) to (-{MAX_POWER}): for others write sqrt(x) or exp(x*log(a))"));
        };
        if self.next() == Some(&Sign('^')) {
            return no("a power of a power needs brackets");
        }
        self.node(E_POWER, if minus { -n } else { n }, &[base])
    }

    fn single(&mut self) -> Read<Part> {
        let Some(t) = self.next() else { return no("something is missing at the end") };
        self.at += 1;
        match t {
            Number(n) => {
                let digits = n.replace('.', "");
                let v = push_text(&mut self.arena, &digits).unwrap();
                let Some((_, after)) = n.split_once('.') else { return Ok((v, 1)) };
                // 0.25 is read as 25 over 100
                let ten = push_text(&mut self.arena, &format!("1{}", "0".repeat(after.len()))).unwrap();
                let under = push_node(&mut self.arena, E_POWER, -1i32 as u32, &[ten]);
                Ok((push_node(&mut self.arena, E_PRODUCT, 0, &[v, under]), 1))
            }
            Sign('(') => self.inside(),
            Sign('-') => no("a minus sign here needs brackets"),
            Sign(_) => no(format!("something is missing before {}", said(t))),
            Word(w) => {
                let name = if w == "ln" { "log" } else { w };
                if let Some(f) = FUNCTIONS.iter().position(|f| *f == name) {
                    if !self.take('(') {
                        return no(format!("{w} needs brackets: {w}(x)"));
                    }
                    let v = self.inside()?;
                    return self.node(E_FUNCTION + f as u32, 0, &[v]);
                }
                let code = letter(w)?;
                match self.meanings.iter().find(|m| m.0 == code) {
                    None => self.node(E_LETTER, code as i32, &[]),
                    Some((_, Some(meaning))) if meaning.1 > self.limit => no(format!("more than {} parts", self.limit)),
                    Some((_, Some(meaning))) => Ok(*meaning),
                    Some((_, None)) => no(format!("a meaning may only use letters whose meaning comes after it, not {w}")),
                }
            }
        }
    }

    /// Reads what is inside a bracket, after its opening `(`.
    fn inside(&mut self) -> Read<Part> {
        self.depth += 1;
        if self.depth > MAX_BRACKETS {
            return no("too many brackets inside each other");
        }
        let v = self.sum()?;
        self.depth -= 1;
        if self.take(')') { Ok(v) } else { self.next().map_or_else(|| no("a ( is never closed"), |t| no(format!("{} is not expected here", said(t)))) }
    }
}

fn said(t: &Token) -> String {
    match t {
        Number(w) | Word(w) => w.clone(),
        Sign(c) => c.to_string(),
    }
}
