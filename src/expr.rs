//! Expression parsing: text -> a node table, by deterministic shunting-yard.
//!
//! This module gives `EVAL_EXPR`'s trace as `PARSE` (the expression in postfix
//! order, precedence and parentheses resolved by a deterministic shunting-yard) followed by one
//! `APPLY(op, lhs, rhs) -> result` per operator, each the parent of its own traced call. The engine
//! keeps each parsed expression in the arena's `exprs` table, and `engine.rs` reads its literals.
//!
//! **Why a separate module and not parsing inside the engine.** Later work (polynomials, linear algebra,
//! calculus) needs an expression module with a node table, a canonical order and a parser. Building it now
//! means that work inherits a parser that has been exercised and tested, rather than one written under later
//! deadlines. The cost is extra scope.
//!
//! **This module is pure.** No arena, no trace, no engine. It converts text to a tree and nothing else,
//! so it can be tested exhaustively on its own. Literals stay as **text** here; turning them into arena
//! values belongs to the integration in `engine.rs`, which is where the sign and digit conventions live.

use crate::tools::{OP_ADD, OP_DIVMOD, OP_MUL, OP_POW, OP_SUB};

/// A leaf: a literal, by index into `Expr::lits`.
pub const N_LIT: u8 = 0;
/// An interior node: a binary operator with two children.
pub const N_OP: u8 = 1;

pub const NA: u32 = u32::MAX;

/// Longest literal accepted, matching the generated cap.
pub const MAX_LITERAL_DIGITS: usize = 200;
/// Deepest parenthesis nesting accepted, so a pathological input cannot exhaust the stack.
pub const MAX_DEPTH: usize = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExprError {
    Empty,
    BadChar(usize),
    LiteralTooLong(usize),
    UnbalancedOpen,
    UnbalancedClose(usize),
    MissingOperand(usize),
    TrailingOperator,
    TooDeep,
}

pub type R<T> = Result<T, ExprError>;

/// A parsed expression as flat arrays: the node table.
///
/// `a` and `b` are child node ids for `N_OP`; for `N_LIT`, `a` indexes `lits` and `b` is `NA`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Expr {
    pub kind: Vec<u8>,
    pub op: Vec<u16>,
    pub a: Vec<u32>,
    pub b: Vec<u32>,
    pub lits: Vec<String>,
    pub root: u32,
}

impl Expr {
    pub fn len(&self) -> usize { self.kind.len() }
    pub fn is_empty(&self) -> bool { self.kind.is_empty() }

    /// Operator nodes, in the order the engine must apply them: **postfix**, children before
    /// parents. This is the order `PARSE` records and `APPLY` walks, so a trace can be replayed
    /// from the table alone.
    pub fn postfix(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.len());
        if !self.is_empty() {
            self.walk(self.root, &mut out);
        }
        out
    }

    fn walk(&self, n: u32, out: &mut Vec<u32>) {
        if self.kind[n as usize] == N_OP {
            self.walk(self.a[n as usize], out);
            self.walk(self.b[n as usize], out);
        }
        out.push(n);
    }

    /// The expression written back out, fully parenthesised. Used to prove a parse round-trips and
    /// to render the `PARSE` step without the renderer needing to know precedence.
    pub fn to_text(&self, n: u32) -> String {
        let i = n as usize;
        if self.kind[i] == N_LIT {
            return self.lits[self.a[i] as usize].clone();
        }
        format!("({} {} {})", self.to_text(self.a[i]), op_symbol(self.op[i]), self.to_text(self.b[i]))
    }
}

pub fn op_symbol(op: u16) -> &'static str {
    match op {
        OP_ADD => "+",
        OP_SUB => "-",
        OP_MUL => "*",
        OP_DIVMOD => "/",
        OP_POW => "^",
        _ => "?",
    }
}

/// Binding power and associativity. `^` binds tightest and is right-associative; the rest are
/// left-associative, as ordinary arithmetic notation requires.
fn prec(op: u16) -> (u8, bool) {
    match op {
        OP_POW => (3, true),
        OP_MUL | OP_DIVMOD => (2, false),
        _ => (1, false),
    }
}

fn op_of(c: char) -> Option<u16> {
    match c {
        '+' => Some(OP_ADD),
        '-' => Some(OP_SUB),
        '*' => Some(OP_MUL),
        '/' => Some(OP_DIVMOD),
        '^' => Some(OP_POW),
        _ => None,
    }
}

enum Kind {
    Lit(String),
    Op(u16),
    Open,
    Close,
}

/// A token and **the character offset it starts at**. The position travels with the token so that a
/// parse error reports where in the *text* it happened, not where in the token stream - a token
/// index is not something a caller can point at.
struct Tok {
    kind: Kind,
    pos: usize,
}

/// **Known limitation, measured not assumed:** a unary minus is part of the *literal*, so it can
/// only precede digits. `-3`, `3 * -4` and `2 ^ -3` parse; **`-(3 + 4)` does not** - it is refused
/// with `MissingOperand(0)`. Negating a parenthesised group needs a unary node in the table, which
/// is deliberately not here: the expression gate checks precedence and parentheses over `ADD`..`POW`, and a
/// `NEG` node is the obvious addition if a generated problem ever needs one.
///
/// Lexes an arithmetic expression. Whitespace is insignificant, so `(3+4)*5` and `( 3 + 4) * 5`
/// lex identically. A `-` is part of the literal only where an operand is expected, which is what
/// makes `-3 + 4` and `3 - 4` both correct without a separate unary-minus node.
fn lex(text: &str) -> R<Vec<Tok>> {
    let cs: Vec<char> = text.chars().collect();
    let mut out: Vec<Tok> = Vec::new();
    let mut i = 0usize;
    // true when the next token must be an operand: at the start, after an operator, after '('
    let mut want_operand = true;
    while i < cs.len() {
        let c = cs[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '(' {
            out.push(Tok { kind: Kind::Open, pos: i });
            want_operand = true;
            i += 1;
        } else if c == ')' {
            if want_operand {
                return Err(ExprError::MissingOperand(i));
            }
            out.push(Tok { kind: Kind::Close, pos: i });
            want_operand = false;
            i += 1;
        } else if c.is_ascii_digit() || (c == '-' && want_operand) {
            let start = i;
            if c == '-' {
                i += 1;
                if i >= cs.len() || !cs[i].is_ascii_digit() {
                    return Err(ExprError::MissingOperand(start));
                }
            }
            while i < cs.len() && cs[i].is_ascii_digit() {
                i += 1;
            }
            let lit: String = cs[start..i].iter().collect();
            let digits = lit.trim_start_matches('-').len();
            if digits > MAX_LITERAL_DIGITS {
                return Err(ExprError::LiteralTooLong(start));
            }
            out.push(Tok { kind: Kind::Lit(lit), pos: start });
            want_operand = false;
        } else if let Some(op) = op_of(c) {
            if want_operand {
                return Err(ExprError::MissingOperand(i));
            }
            out.push(Tok { kind: Kind::Op(op), pos: i });
            want_operand = true;
            i += 1;
        } else {
            return Err(ExprError::BadChar(i));
        }
    }
    if out.is_empty() {
        return Err(ExprError::Empty);
    }
    if want_operand {
        return Err(ExprError::TrailingOperator);
    }
    Ok(out)
}

/// Parses `text` into a node table by shunting-yard. Deterministic: the same text always gives the
/// same table, node ids included, which is what lets a trace ID be stable across runs.
pub fn parse(text: &str) -> R<Expr> {
    let toks = lex(text)?;
    let mut e = Expr::default();
    let mut operands: Vec<u32> = Vec::new();
    let mut ops: Vec<u16> = Vec::new(); // operator stack; `OPEN` marks a parenthesis
    const OPEN: u16 = u16::MAX;
    let mut depth = 0usize;

    let reduce = |e: &mut Expr, operands: &mut Vec<u32>, op: u16, at: usize| -> R<()> {
        let b = operands.pop().ok_or(ExprError::MissingOperand(at))?;
        let a = operands.pop().ok_or(ExprError::MissingOperand(at))?;
        let id = e.kind.len() as u32;
        e.kind.push(N_OP);
        e.op.push(op);
        e.a.push(a);
        e.b.push(b);
        operands.push(id);
        Ok(())
    };

    for t in toks.into_iter() {
        let at = t.pos;
        match t.kind {
            Kind::Lit(s) => {
                let li = e.lits.len() as u32;
                e.lits.push(s);
                let id = e.kind.len() as u32;
                e.kind.push(N_LIT);
                e.op.push(0);
                e.a.push(li);
                e.b.push(NA);
                operands.push(id);
            }
            Kind::Op(op) => {
                let (p, right) = prec(op);
                while let Some(&top) = ops.last() {
                    if top == OPEN {
                        break;
                    }
                    let (tp, _) = prec(top);
                    // left-associative operators also pop an equal precedence; right-associative
                    // ones do not, which is what makes 2^3^2 group to the right
                    if tp > p || (tp == p && !right) {
                        ops.pop();
                        reduce(&mut e, &mut operands, top, at)?;
                    } else {
                        break;
                    }
                }
                ops.push(op);
            }
            Kind::Open => {
                depth += 1;
                if depth > MAX_DEPTH {
                    return Err(ExprError::TooDeep);
                }
                ops.push(OPEN);
            }
            Kind::Close => {
                loop {
                    match ops.pop() {
                        Some(OPEN) => break,
                        Some(op) => reduce(&mut e, &mut operands, op, at)?,
                        None => return Err(ExprError::UnbalancedClose(at)),
                    }
                }
                depth -= 1;
            }
        }
    }
    let end = text.chars().count();
    while let Some(op) = ops.pop() {
        if op == OPEN {
            return Err(ExprError::UnbalancedOpen);
        }
        reduce(&mut e, &mut operands, op, end)?;
    }
    if operands.len() != 1 {
        return Err(ExprError::MissingOperand(end));
    }
    e.root = operands[0];
    Ok(e)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(s: &str) -> String {
        let e = parse(s).expect(s);
        e.to_text(e.root)
    }

    #[test]
    fn precedence_binds_tighter_than_addition() {
        assert_eq!(text("1 + 2 * 3"), "(1 + (2 * 3))");
        assert_eq!(text("2 * 3 + 1"), "((2 * 3) + 1)");
        assert_eq!(text("1 + 2 * 3 - 4 / 2"), "((1 + (2 * 3)) - (4 / 2))");
    }

    #[test]
    fn parentheses_override_precedence() {
        assert_eq!(text("(1 + 2) * 3"), "((1 + 2) * 3)");
        assert_eq!(text("((1 + 2)) * 3"), "((1 + 2) * 3)", "redundant parens change nothing");
        assert_eq!(text("(3 + 4) * 5 - 6"), "(((3 + 4) * 5) - 6)", "a mixed example");
    }

    #[test]
    fn addition_and_subtraction_are_left_associative() {
        assert_eq!(text("1 - 2 - 3"), "((1 - 2) - 3)", "not (1 - (2 - 3))");
        assert_eq!(text("8 / 4 / 2"), "((8 / 4) / 2)", "not (8 / (4 / 2))");
    }

    #[test]
    fn exponentiation_is_right_associative() {
        assert_eq!(text("2 ^ 3 ^ 2"), "(2 ^ (3 ^ 2))", "not ((2 ^ 3) ^ 2)");
        assert_eq!(text("2 * 3 ^ 2"), "(2 * (3 ^ 2))", "and it binds tighter than *");
    }

    #[test]
    fn whitespace_is_insignificant() {
        assert_eq!(parse("(3+4)*5").unwrap(), parse("  ( 3 + 4 ) * 5 ").unwrap());
    }

    #[test]
    fn a_minus_is_a_sign_only_where_an_operand_is_expected() {
        assert_eq!(text("-3 + 4"), "(-3 + 4)");
        assert_eq!(text("3 - 4"), "(3 - 4)");
        assert_eq!(text("3 * -4"), "(3 * -4)", "after an operator a minus signs the literal");
        assert_eq!(text("(-3) * 4"), "(-3 * 4)", "and after an open parenthesis");
        assert_eq!(text("3 - -4"), "(3 - -4)", "so 3 - -4 is subtraction of a negative");
    }

    #[test]
    fn negating_a_parenthesised_group_is_deliberately_not_supported() {
        // Left out on purpose, and marked here so that it is found later.
        //
        // A unary minus is part of the literal, so it can only precede digits. Everything below is
        // the measured behaviour, and this test exists as a TRIPWIRE: if someone adds the `N_NEG`
        // node, these assertions fail, and the failure points at this note instead of letting the
        // scope change land silently.
        //
        // What it would take: one node kind (`N_NEG`), one lexer branch emitting it when `-`
        // appears in operand position before `(`, and one `to_text` arm. It does not disturb the
        // binary shunting-yard. Deferred: the expression gate checks precedence and parentheses over
        // `ADD`..`POW` and no generated problem needs a negated group yet.
        assert_eq!(parse("-(3 + 4)"), Err(ExprError::MissingOperand(0)));
        assert_eq!(parse("- (3)"), Err(ExprError::MissingOperand(0)));
        assert_eq!(parse("2 * -(3)"), Err(ExprError::MissingOperand(4)));
        // while a sign directly on a literal is fine, which is what makes the limitation narrow
        assert_eq!(text("-3 * 4"), "(-3 * 4)");
        assert_eq!(text("2 ^ -3"), "(2 ^ -3)");
    }

    #[test]
    fn postfix_puts_children_before_parents() {
        let e = parse("1 + 2 * 3").unwrap();
        let order = e.postfix();
        // every operator must appear after both of its children
        let pos = |n: u32| order.iter().position(|&x| x == n).unwrap();
        for n in 0..e.len() as u32 {
            if e.kind[n as usize] == N_OP {
                assert!(pos(e.a[n as usize]) < pos(n), "left child of {} is late", n);
                assert!(pos(e.b[n as usize]) < pos(n), "right child of {} is late", n);
            }
        }
        assert_eq!(order.len(), e.len(), "postfix lists every node exactly once");
    }

    #[test]
    fn a_bare_literal_is_a_valid_expression() {
        let e = parse("42").unwrap();
        assert_eq!(e.len(), 1);
        assert_eq!(e.kind[0], N_LIT);
        assert_eq!(e.lits, vec!["42".to_string()]);
        assert_eq!(e.postfix(), vec![0]);
        assert_eq!(e.to_text(e.root), "42");
    }

    #[test]
    fn parsing_is_deterministic_node_ids_included() {
        // the property a stable trace ID depends on
        assert_eq!(parse("(1 + 2) * (3 - 4)").unwrap(), parse("(1 + 2) * (3 - 4)").unwrap());
    }

    #[test]
    fn literals_are_recorded_in_order_of_appearance() {
        let e = parse("7 * (8 + 9)").unwrap();
        assert_eq!(e.lits, vec!["7".to_string(), "8".to_string(), "9".to_string()]);
    }

    #[test]
    fn malformed_input_is_refused_and_says_where() {
        assert_eq!(parse(""), Err(ExprError::Empty));
        assert_eq!(parse("   "), Err(ExprError::Empty));
        assert_eq!(parse("1 +"), Err(ExprError::TrailingOperator));
        assert_eq!(parse("1 + * 2"), Err(ExprError::MissingOperand(4)), "the * is at character 4");
        assert_eq!(parse("(1 + 2"), Err(ExprError::UnbalancedOpen));
        assert_eq!(parse("1 + 2)"), Err(ExprError::UnbalancedClose(5)), "the ) is at character 5");
        assert!(matches!(parse("1 + a"), Err(ExprError::BadChar(_))));
        assert!(matches!(parse("1 & 2"), Err(ExprError::BadChar(_))));
    }

    #[test]
    fn an_error_position_is_a_character_offset_everywhere() {
        // lexing and parsing must agree on what a position means, or it cannot be shown to a user
        assert_eq!(parse("1 + * 2"), Err(ExprError::MissingOperand(4)));
        assert_eq!(parse("1 + 2)"), Err(ExprError::UnbalancedClose(5)));
        // two faults here - a missing operand and an unbalanced close - and the parser reports
        // the first one it reaches, which is the more actionable of the two
        assert_eq!(parse("12345 + )"), Err(ExprError::MissingOperand(8)));
        assert_eq!(parse("()"), Err(ExprError::MissingOperand(1)), "an empty group is caught too");
        match parse("1 + 2 @ 3") {
            Err(ExprError::BadChar(i)) => assert_eq!(i, 6),
            other => panic!("expected BadChar(6), got {:?}", other),
        }
    }

    #[test]
    fn a_pathological_literal_or_nesting_is_refused_rather_than_accepted() {
        let long = "1".repeat(MAX_LITERAL_DIGITS + 1);
        assert_eq!(parse(&long), Err(ExprError::LiteralTooLong(0)));
        let ok = "1".repeat(MAX_LITERAL_DIGITS);
        assert!(parse(&ok).is_ok(), "exactly at the cap is accepted");
        let deep = format!("{}1{}", "(".repeat(MAX_DEPTH + 1), ")".repeat(MAX_DEPTH + 1));
        assert_eq!(parse(&deep), Err(ExprError::TooDeep));
    }

    #[test]
    fn every_operator_in_the_listed_set_parses_to_its_opcode() {
        for (s, op) in [("1 + 2", OP_ADD), ("1 - 2", OP_SUB), ("1 * 2", OP_MUL),
                        ("1 / 2", OP_DIVMOD), ("1 ^ 2", OP_POW)] {
            let e = parse(s).unwrap();
            assert_eq!(e.op[e.root as usize], op, "{}", s);
        }
    }
}
