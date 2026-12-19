//! Guaranteed exp, log, square root and softmax numbers.

use riftmaths::check::*;
use riftmaths::gen::splitmix64;
use riftmaths::numeric::*;
use Function::*;

const ALL: [Function; 4] = [Exp, Log, Log2, Sqrt];

fn elementwise(f: Function, x: &str) -> Result<Answer, String> {
    answer(&Question::Of(f, x), Inputs::Exact)
}

fn check_elementwise(f: Function, x: &str, a: &Answer) -> u8 {
    check_numeric(&Question::Of(f, x), Inputs::Exact, a)
}

fn within(f: Function, x: &str) -> Bounds {
    match elementwise(f, x) {
        Ok(Answer::Within(b)) => b,
        other => panic!("{f:?} {x}: {other:?}"),
    }
}

/// A decimal as (sign, digits without leading or trailing zeros, the power of ten of the first digit).
fn parts(t: &str) -> (i32, String, i32) {
    let (t, sign) = t.strip_prefix('-').map_or((t, 1), |r| (r, -1));
    let (m, e) = t.split_once('e').map_or((t, 0), |(m, e)| (m, e.parse().unwrap()));
    let (whole, part) = m.split_once('.').unwrap_or((m, ""));
    let all = format!("{whole}{part}");
    let zeros = all.len() - all.trim_start_matches('0').len();
    let digits = all.trim_matches('0').to_string();
    (if digits.is_empty() { 0 } else { sign }, digits, e + whole.len() as i32 - 1 - zeros as i32)
}

/// Whether decimal x ≤ y.
fn at_most(x: &str, y: &str) -> bool {
    let ((sx, dx, ex), (sy, dy, ey)) = (parts(x), parts(y));
    if sx != sy || sx == 0 {
        return sx <= sy;
    }
    // digits without trailing zeros compare as text
    let size = ex.cmp(&ey).then_with(|| dx.cmp(&dy));
    if sx > 0 { size.is_le() } else { size.is_ge() }
}

/// The value as an end: ±m·2^e.
fn end(neg: bool, m: u128, e: i32) -> End {
    let mut limbs: Vec<u32> = (0..4).map(|i| (m >> (32 * i)) as u32).collect();
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    End { neg, m: limbs, e }
}

fn check(f: Function, x: &str, lower: End, upper: End) -> u8 {
    let shown = [printed(&lower, false), printed(&upper, true)];
    check_elementwise(f, x, &Answer::Within(Bounds { lower, upper, nats: None, shown }))
}

/// By hand: e is between 2.5 and 3, √2 between 1.25 and 1.5, log 2 between 0.5 and 0.75.
#[test]
fn the_checker_knows_hand_worked_bounds() {
    for (f, x, low, high) in [(Exp, "1", (5, -1), (3, 0)), (Sqrt, "2", (5, -2), (3, -1)), (Log, "2", (1, -1), (3, -2)), (Exp, "-1", (1, -2), (1, -1)), (Log, "10", (2, 0), (5, -1))] {
        let e = |(m, e)| end(false, m, e);
        assert_eq!(check(f, x, e(low), e(high)), V_PASS, "{f:?} {x}");
        assert_eq!(check(f, x, e(high), e((9, 5))), V_WRONG, "{f:?} {x}: too high");
        assert_eq!(check(f, x, end(false, 0, 0), e(low)), V_WRONG, "{f:?} {x}: too low");
        assert_eq!(check(f, x, end(true, 1, 0), end(true, 1, -3)), V_WRONG, "{f:?} {x}: a negative upper end");
    }
    // log(1/2) is between -0.75 and -0.5
    assert_eq!(check(Log, "0.5", end(true, 3, -2), end(true, 1, -1)), V_PASS);
    assert_eq!(check(Log, "0.5", end(true, 1, -1), end(false, 0, 0)), V_WRONG);
    // a printed end inside the proved one is refused
    let (lower, upper) = (end(false, 5, -1), end(false, 3, 0));
    for shown in [["2.6", "3"], ["2.5", "2.9"], ["x", "3"]] {
        let b = Bounds { lower: lower.clone(), upper: upper.clone(), nats: None, shown: shown.map(String::from) };
        assert_eq!(check_elementwise(Exp, "1", &Answer::Within(b)), V_WRONG);
    }
}

/// The checker reads larger numbers than the engine answers: nothing may be proved there by taking e^x for infinite.
#[test]
fn very_large_numbers_are_judged_rightly() {
    let e = |m, e| end(false, m, e);
    let n = |m| end(m < 0, i128::unsigned_abs(m), 0);
    // log(1e15000) = 34,538.8 and log(1e19999) = 46,049.4
    assert_eq!(check(Log, "1e15000", n(30_000), n(33_000)), V_WRONG);
    assert_eq!(check(Log, "1e19999", n(100), n(33_000)), V_WRONG);
    assert_eq!(check(Log, "1e-19999", n(-33_000), n(-100)), V_WRONG);
    assert_eq!(check(Log, "1e19999", n(46_049), n(46_051)), V_PASS);
    assert_eq!(check(Log, "1e19999", n(46_049), e(1, 90)), V_PASS);
    assert_eq!(check(Log, "1e19999", e(1, 90), e(1, 91)), V_WRONG);
    // e^-20000 = 2^-28853.9 and e^-40000 = 2^-57707.8
    assert_eq!(check(Exp, "-20000", e(1, -99_999), n(1)), V_PASS);
    assert_eq!(check(Exp, "-40000", n(0), e(1, -50_000)), V_PASS);
    assert_eq!(check(Exp, "-40000", n(0), e(1, -60_000)), V_WRONG);
    assert_eq!(check(Exp, "1e19999", n(0), e(1, 99_999)), V_WRONG);
    // numbers that only a forged answer has
    for (lower, low) in [(e(1, i32::MIN), "0"), (n(2), "1e-9223372036854775808")] {
        let b = Bounds { lower, upper: n(3), nats: None, shown: [low.to_string(), "3".to_string()] };
        assert_eq!(check_elementwise(Exp, "1", &Answer::Within(b)), V_WRONG);
    }
}

#[test]
fn exact_answers() {
    for (f, x, want) in [
        (Exp, "0", "1"), (Log, "1", "0"), (Log, "1.000", "0"), (Log2, "8", "3"), (Log2, "0.25", "-2"), (Log2, "1", "0"), (Sqrt, "0", "0"), (Sqrt, "9/4", "3/2"),
        (Sqrt, "0.0225", "3/20"), (Sqrt, "1e200", &format!("1{}", "0".repeat(100))),
    ] {
        let a = elementwise(f, x).unwrap();
        assert!(matches!(&a, Answer::Exact(t) if t == want), "{f:?} {x}: {a:?}");
        assert_eq!(check_elementwise(f, x, &a), V_PASS, "{f:?} {x}");
        for wrong in ["2", "7/3", "-1", "0.5", ""] {
            assert_eq!(check_elementwise(f, x, &Answer::Exact(wrong.to_string())), V_WRONG, "{f:?} {x} = {wrong}");
        }
    }
    for (f, x, near) in [(Exp, "1e-30", "1"), (Log, "1.0001", "0"), (Sqrt, "2", "1"), (Log2, "3", "2")] {
        assert_eq!(check_elementwise(f, x, &Answer::Exact(near.to_string())), V_WRONG);
    }
}

#[test]
fn what_is_refused() {
    let long = "1".repeat(201);
    for (f, x) in [
        (Exp, "10000.1"), (Exp, "-10001"), (Log, "0"), (Log, "-1"), (Log2, "0.0"), (Sqrt, "-1"), (Exp, ""), (Exp, "x"), (Exp, "1.2.3"), (Exp, "1e"), (Exp, "--1"), (Exp, "1/0"),
        (Exp, "1/2/3"), (Exp, "."), (Exp, "+1"), (Log, "1e6000"), (Log, "1e99999999999999999999"), (Log, &long), (Exp, "nan"), (Exp, "²"),
    ] {
        assert!(elementwise(f, x).is_err(), "{f:?} {x}");
    }
}

/// 1,187 values by Python's `decimal` (`tests/data/numeric_reference.py`): inside the bounds, and the bounds tight.
#[test]
fn the_reference_values_are_between_the_bounds() {
    let mut n = 0;
    for line in include_str!("data/numeric_elementwise.tsv").lines().skip(1) {
        let c: Vec<&str> = line.split('\t').collect();
        let f = ALL[["exp", "log", "log2", "sqrt"].iter().position(|f| *f == c[0]).unwrap()];
        n += 1;
        let a = elementwise(f, c[1]).unwrap();
        assert_eq!(check_elementwise(f, c[1], &a), V_PASS, "{line}");
        if let Answer::Within(b) = a {
            assert!(at_most(&b.shown[0], c[2]) && at_most(c[2], &b.shown[1]), "{line}\n{:?}", b.shown);
            assert!(narrow(&b), "{line}");
        }
    }
    assert_eq!(n, 1_187);
}

/// At most 2^-93 of the value.
fn narrow(b: &Bounds) -> bool {
    let e = b.lower.e.min(b.upper.e);
    let up = |m: Big, by: i32| (0..by).fold(m, |m, _| m.add(&m));
    let at = |x: &End| up(big(x), x.e - e);
    let (l, u) = (at(&b.lower), at(&b.upper));
    let size = if b.lower.neg { u.clone().neg() } else { l.clone() };
    size.add(&up(u.add(&l.neg()), 93).neg()).sign() >= 0
}

fn big(e: &End) -> Big {
    let m = e.m.iter().rev().fold(Big::zero(), |t, &l| t.mul(&Big::of_u64(1 << 32)).add(&Big::of_u64(l as u64)));
    if e.neg { m.neg() } else { m }
}

/// k·log 2 to 60 digits: what is left after taking out the log 2's is almost nothing.
const LOG2_MULTIPLES: [&str; 4] = [
    "0.693147180559945309417232121458176568075500134360255254120680",
    "693.147180559945309417232121458176568075500134360255254120680",
    "6931.47180559945309417232121458176568075500134360255254120680",
    "1.38629436111989061883446424291635313615100026872051050824136",
];

/// Ordinary and hard numbers: beside 1, 0 and a multiple of log 2, squares, powers of two, the very large and the very small.
fn question(s: &mut u64) -> (Function, String) {
    let mut below = |n: u64| splitmix64(s) % n;
    let f = ALL[below(4) as usize];
    let zeros = "0".repeat(below(60) as usize);
    let a = below(9999) + 1;
    let x = match below(8) {
        0 => format!("1.{zeros}{a}"),
        1 => format!("0.{}{a}", zeros.replace('0', "9")),
        2 => format!("0.{zeros}{a}"),
        3 if f == Exp => LOG2_MULTIPLES[below(4) as usize].to_string(),
        3 => format!("{a}e{}", below(8000) as i64 - 4000),
        4 => format!("{}/{}", below(1 << 33) + 1, below(1 << 20) + (1 << 20)),
        5 => format!("{a}.{}{}", below(1 << 60), below(1 << 60)),
        6 => format!("{}", (below(100) + 1).pow(2)),
        _ => format!("{}", 1u64 << below(13)),
    };
    (f, if f == Exp && below(2) == 0 { format!("-{x}") } else { x })
}

#[test]
fn every_random_question_is_proved() {
    random_questions(1, 4_000);
}

fn random_questions(mut s: u64, n: u64) {
    let mut exact = 0;
    for _ in 0..n {
        let (f, x) = question(&mut s);
        let a = elementwise(f, &x).unwrap_or_else(|e| panic!("{f:?} {x}: {e}"));
        assert_eq!(check_elementwise(f, &x, &a), V_PASS, "{f:?} {x}");
        match &a {
            Answer::Within(b) => assert!(narrow(b), "{f:?} {x}"),
            _ => exact += 1,
        }
        // as a printed number
        let q = Question::Of(f, &x);
        match answer(&q, Inputs::Rounded) {
            Ok(a) => assert!(matches!(a, Answer::Within(_)) && check_numeric(&q, Inputs::Rounded, &a) == V_PASS, "rounded {f:?} {x}: {a:?}"),
            Err(_) => assert!(x.contains('/') || f != Sqrt, "rounded {f:?} {x}"),
        }
    }
    assert!(exact > n / 40, "{exact}");
}

/// An end of 96 bits, moved by some units of its last bit.
fn moved(x: &End, by: i128) -> End {
    let m = x.m.iter().rev().fold(0i128, |t, &l| t << 32 | l as i128);
    end(x.neg, (m + by) as u128, x.e)
}

/// An answer moved off the true value by its own width, or by 2^-90 of it, is shown to be wrong. One narrower than the checker can see is not proved
/// (for a tiny x the checker sees further than the engine, and may prove it).
#[test]
fn planted_errors_are_never_proved() {
    planted_errors(2, 1_000);
}

fn planted_errors(mut s: u64, n: u64) -> u64 {
    let (mut wrong, mut unseen) = (0, 0);
    for _ in 0..n {
        let (f, x) = question(&mut s);
        let Ok(Answer::Within(b)) = elementwise(f, &x) else { continue };
        let planted = |lower: End, upper: End, nats| {
            let shown = [printed(&lower, false), printed(&upper, true)];
            check_elementwise(f, &x, &Answer::Within(Bounds { lower, upper, nats, shown }))
        };
        for by in [4, 64, -4, -64] {
            assert_eq!(planted(moved(&b.lower, by), moved(&b.upper, by), b.nats.clone()), V_WRONG, "{f:?} {x} moved by {by}");
            wrong += 1;
        }
        if f != Sqrt {
            let Ok(Answer::Within(u)) = unpublished(&Question::Of(f, &x)) else { panic!("{f:?} {x}") };
            let v = planted(u.lower, u.upper, b.nats.clone());
            assert!(v == V_ERROR_UNCHECKED || v == V_PASS, "{f:?} {x}");
            unseen += (v == V_ERROR_UNCHECKED) as u64;
        }
    }
    assert!(wrong > 3 * n && unseen > 3 * n / 10, "{wrong} {unseen}");
    wrong
}

/// `log2`'s answer rests on the natural logarithm beside it: without that, or with a wrong one, it is refused.
#[test]
fn log2_needs_its_natural_logarithm() {
    let b = within(Log2, "10");
    let third = within(Log2, "3").nats;
    for nats in [None, third] {
        assert_eq!(check_elementwise(Log2, "10", &Answer::Within(Bounds { nats, ..b.clone() })), V_WRONG);
    }
}

#[test]
fn printed_ends_round_outwards() {
    assert_eq!(printed(&end(false, 3, -1), false), "1.5");
    assert_eq!(printed(&end(true, 3, 4), true), "-48");
    assert_eq!(printed(&end(false, 0, 0), false), "0");
    // 2^100 = 1267650600228229401496703205376
    let (low, high) = ("1.26765060022822940149670320537e30", "1.26765060022822940149670320538e30");
    assert_eq!([printed(&end(false, 1, 100), false), printed(&end(false, 1, 100), true)], [low, high]);
    assert_eq!([printed(&end(true, 1, 100), false), printed(&end(true, 1, 100), true)], [format!("-{high}"), format!("-{low}")]);
    // 1e30 − 1 up to 30 digits stays itself; one half more carries into a new digit
    assert_eq!(printed(&end(false, 10u128.pow(30) * 2 - 1, -1), true), "1e30");
    assert_eq!(printed(&end(false, 10u128.pow(30) - 1, 0), true), "9".repeat(30));
    assert_eq!(printed(&end(false, 1, -14400), true).split_once('e').unwrap().1, "-4335");
}

// ------------------------------------------------------------------ softmax, losses and bits per word

const PARTS: [(&str, Part); 6] = [("p", Part::P), ("rest", Part::Rest), ("logp", Part::LogP), ("loss", Part::Loss), ("bits", Part::LossBits), ("gradient", Part::Gradient(0))];

/// A question with its own numbers.
#[derive(Clone, Debug)]
struct Case {
    kind: String,
    /// The class, or the number of words.
    k: usize,
    z: Vec<String>,
}

impl Case {
    fn new(kind: &str, k: usize, z: &str) -> Case {
        Case { kind: kind.to_string(), k, z: z.split(' ').filter(|t| !t.is_empty()).map(String::from).collect() }
    }
    fn ask<T>(&self, f: impl FnOnce(&Question) -> T) -> T {
        let z: Vec<&str> = self.z.iter().map(String::as_str).collect();
        f(&match (self.kind.as_str(), PARTS.iter().find(|p| p.0 == self.kind)) {
            ("losses", _) => Question::BitsPerWord(Given::Losses, &z, self.k as u64),
            ("probabilities", _) => Question::BitsPerWord(Given::Probabilities, &z, self.k as u64),
            ("gradient", _) => Question::Class(Part::Gradient(self.k), &z, self.k),
            // the gradient at another class than the right one
            ("other", _) => Question::Class(Part::Gradient((self.k + 1) % z.len()), &z, self.k),
            (_, part) => Question::Class(part.unwrap().1, &z, self.k),
        })
    }
    fn answer(&self, inputs: Inputs) -> Result<Answer, String> {
        self.ask(|q| answer(q, inputs))
    }
    fn check(&self, inputs: Inputs, a: &Answer) -> u8 {
        self.ask(|q| check_numeric(q, inputs, a))
    }
    /// The verdict on these ends.
    fn judge(&self, inputs: Inputs, lower: End, upper: End, nats: Option<(End, End)>) -> u8 {
        let shown = [printed(&lower, false), printed(&upper, true)];
        self.check(inputs, &Answer::Within(Bounds { lower, upper, nats, shown }))
    }
}

/// By hand, for logits 1 and 0: p = 0.731, its loss is 0.313 nats, and the other class's 1.313.
#[test]
fn the_checker_knows_hand_worked_softmaxes() {
    let e = |m, e| end(false, m, e);
    let nats = |low, high| Some((e(low, -5), e(high, -5)));
    for (kind, k, z, low, high, nats) in [
        ("p", 0, "1 0", (1, -1), (3, -2), None), ("rest", 0, "1 0", (1, -2), (1, -1), None), ("p", 1, "1 0", (1, -2), (1, -1), None), ("loss", 0, "1 0", (1, -2), (3, -3), None),
        ("loss", 1, "1 0", (5, -2), (3, -1), None), ("bits", 0, "1 0", (3, -3), (1, -1), nats(10, 11)), ("losses", 1, "1", (5, -2), (3, -1), None), ("losses", 2, "1.5 0.5", (5, -2), (3, -1), None),
        // −log2 0.75 = 0.415, and log 2·0.415 = 0.288
        ("probabilities", 1, "0.75", (3, -3), (1, -1), nats(9, 10)),
    ] {
        let c = Case::new(kind, k, z);
        let judge = |low: (u128, i32), high: (u128, i32)| c.judge(Inputs::Exact, e(low.0, low.1), e(high.0, high.1), nats.clone());
        assert_eq!(judge(low, high), V_PASS, "{c:?}");
        assert_eq!(judge(high, (99, 0)), V_WRONG, "{c:?}: too high");
        assert_eq!(judge((0, 0), low), V_WRONG, "{c:?}: too low");
    }
    for (kind, low, high) in [("logp", (3, -3), (1, -2)), ("gradient", (1, -1), (1, -2))] {
        let c = Case::new(kind, 0, "1 0");
        assert_eq!(c.judge(Inputs::Exact, end(true, low.0, low.1), end(true, high.0, high.1), None), V_PASS, "{c:?}");
        assert_eq!(c.judge(Inputs::Exact, e(high.0, high.1), e(low.0, low.1), None), V_WRONG, "{c:?}: the sign");
        assert_eq!(c.judge(Inputs::Exact, end(true, high.0, high.1), e(0, 0), None), V_WRONG, "{c:?}: too high");
    }
}

#[test]
fn exact_list_answers() {
    let masked = "-inf 5 -Infinity";
    for (kind, k, z, want, rounded_too) in [
        ("p", 0, "0.1 0.1 1/10", "1/3", false), ("rest", 1, "2 2 2", "2/3", false), ("gradient", 2, "2 2 2 2", "-3/4", false), ("other", 2, "2 2 2 2", "1/4", false), ("bits", 0, "7 7 7 7", "2", false),
        ("p", 0, masked, "0", true), ("rest", 0, masked, "1", true), ("p", 1, masked, "1", true), ("rest", 1, masked, "0", true), ("loss", 1, masked, "0", true), ("logp", 1, masked, "0", true),
        ("bits", 1, masked, "0", true), ("gradient", 1, masked, "0", true), ("other", 0, masked, "0", true), ("probabilities", 2, "0.5 0.125 1", "2", false), ("probabilities", 3, "1/4", "2/3", false),
        ("losses", 3, "0.25 -0.25 0", "0", false), ("probabilities", 1, "1 1.0", "0", false),
    ] {
        let c = Case::new(kind, k, z);
        let a = c.answer(Inputs::Exact).unwrap();
        assert_eq!(a, Answer::Exact(want.to_string()), "{c:?}");
        assert_eq!(c.check(Inputs::Exact, &a), V_PASS, "{c:?}");
        for wrong in ["5", "-1/7", "0.5", ""] {
            assert_eq!(c.check(Inputs::Exact, &Answer::Exact(wrong.to_string())), V_WRONG, "{c:?}");
        }
        assert_eq!(c.check(Inputs::Rounded, &a) == V_PASS, rounded_too, "{c:?}");
        match c.answer(Inputs::Rounded) {
            Ok(b) => assert_eq!((b == a, c.check(Inputs::Rounded, &b)), (rounded_too, V_PASS), "{c:?}"),
            Err(e) => assert!(z.contains('/'), "{c:?}: {e}"),
        }
    }
    // beside an exact case
    for (kind, z) in [("p", "2 2 2.0000001"), ("bits", "7 7 7"), ("loss", "7 7"), ("probabilities", "0.5 0.2"), ("losses", "0.25 -0.2499")] {
        let c = Case::new(kind, 1, z);
        assert!(matches!(c.answer(Inputs::Exact), Ok(Answer::Within(_))), "{c:?}");
        for near in ["1/3", "1", "0", "2"] {
            assert_eq!(c.check(Inputs::Exact, &Answer::Exact(near.to_string())), V_WRONG, "{c:?} {near}");
        }
    }
}

#[test]
fn infinite_losses_name_the_word() {
    for (kind, k, z, i) in [("loss", 0, "-inf 1", 0), ("logp", 1, "1 -INF", 1), ("bits", 0, "-inf 1", 0), ("losses", 9, "0.5 1 inf", 2), ("probabilities", 9, "0.5 0.0 1", 1)] {
        let c = Case::new(kind, k, z);
        assert_eq!(c.answer(Inputs::Exact), Ok(Answer::Infinite(i)), "{c:?}");
        for j in 0..4 {
            assert_eq!(c.check(Inputs::Exact, &Answer::Infinite(j)), if i == j { V_PASS } else { V_WRONG }, "{c:?} {j}");
        }
    }
}

/// A run that blows up logs `inf` and then `nan`.
#[test]
fn an_infinite_loss_does_not_hide_the_rest_of_the_list() {
    for (kind, z) in [("losses", "inf nan"), ("losses", "inf garbage"), ("losses", "inf -inf"), ("losses", "inf 1/3"), ("probabilities", "0.0 garbage"), ("probabilities", "0 1.5"), ("probabilities", "0 -0.5")] {
        let c = Case::new(kind, 2, z);
        assert!(c.answer(Inputs::Exact).is_err_and(|e| e.contains("word 2")), "{c:?}");
        assert_eq!(c.check(Inputs::Exact, &Answer::Infinite(0)), V_WRONG, "{c:?}");
    }
    assert_eq!(Case::new("losses", 2, "1 inf 2 inf").answer(Inputs::Exact), Ok(Answer::Infinite(1)));
}

/// With rounded losses, each end is judged by its own exact total.
#[test]
fn a_rounded_total_is_judged_at_its_own_end() {
    let c = Case::new("losses", 3, "1.25 0.5000 2.0");
    let Ok(Answer::Within(b)) = c.answer(Inputs::Rounded) else { panic!() };
    assert_eq!(c.judge(Inputs::Rounded, moved(&b.lower, 64), b.upper.clone(), None), V_WRONG);
    assert_eq!(c.judge(Inputs::Rounded, b.lower.clone(), moved(&b.upper, -64), None), V_WRONG);
    assert_eq!(c.judge(Inputs::Rounded, b.lower, b.upper, None), V_PASS);
}

#[test]
fn lists_that_are_refused() {
    use Inputs::*;
    for (kind, k, z, inputs, why) in [
        ("p", 0, "", Exact, "classes"), ("p", 2, "1 2", Exact, "classes"), ("p", 0, "-inf -inf", Exact, "masked"), ("gradient", 0, "-inf 1", Exact, "masked"), ("p", 0, "nan 1", Exact, "class 0"),
        ("p", 0, "1 inf", Exact, "class 1"), ("p", 0, "1 1e401", Exact, "power"), ("p", 0, "1 1234567890123456789012345678901", Exact, "digits"), ("p", 0, "1/2 1", Rounded, "fraction"),
        ("losses", 0, "1", Exact, "word"), ("losses", 1, "", Exact, "word"), ("losses", 1, "1 1/3", Exact, "word 2"), ("losses", 1, "1 -inf", Exact, "word 2"), ("probabilities", 1, "1 1.0001", Exact, "word 2"),
        ("probabilities", 1, "1 1.0001", Rounded, "word 2"), ("probabilities", 1, "-0.1", Exact, "word 1"), ("probabilities", 2, "0.5 0.0000", Rounded, "word 2 may"), ("probabilities", 1, "0.", Rounded, "word 1 may"),
    ] {
        let c = Case::new(kind, k, z);
        let e = c.answer(inputs).expect_err(&format!("{c:?}"));
        assert!(e.contains(why), "{c:?}: {e}");
    }
    for (f, x) in [(Log, "0.0"), (Log2, "0.04e-1"), (Sqrt, "-5"), (Exp, "1e4"), (Exp, "1/2")] {
        assert_eq!(answer(&Question::Of(f, x), Rounded).is_err(), x != "0.04e-1", "{f:?} {x}");
    }
}

/// 1,339 values by Python's `decimal` (`tests/data/numeric_lists_reference.py`).
#[test]
fn the_list_reference_values_are_between_the_bounds() {
    let mut n = 0;
    for line in include_str!("data/numeric_lists.tsv").lines().skip(1) {
        let f: Vec<&str> = line.split('\t').collect();
        let c = Case::new(f[0], f[1].parse().unwrap(), f[2]);
        n += 1;
        for inputs in [Inputs::Exact, Inputs::Rounded] {
            let a = match c.answer(inputs) {
                Err(e) if inputs == Inputs::Rounded => { assert!(e.contains("may have probability 0"), "{line}: {e}"); continue }
                a => a.unwrap(),
            };
            assert_eq!(c.check(inputs, &a), V_PASS, "{inputs:?} {line}\n{a:?}");
            if let Answer::Within(b) = a {
                assert!(at_most(&b.shown[0], f[3]) && at_most(f[3], &b.shown[1]), "{inputs:?} {line}\n{:?}", b.shown);
                assert!(inputs == Inputs::Rounded || narrow(&b) || [&b.lower, &b.upper].iter().any(|e| e.m.is_empty()), "{line}");
            }
        }
    }
    assert_eq!(n, 1_339);
}

/// Lists with ties, near-ties, masked and hopeless classes, and probabilities beside 0 and 1.
fn list_question(s: &mut u64) -> Case {
    let mut below = |n: u64| splitmix64(s) % n;
    let kind = ["p", "rest", "logp", "loss", "bits", "gradient", "other", "losses", "probabilities"][below(9) as usize];
    let n = below(6) as usize + 2;
    let (spread, centre) = ([1, 40, 3_000, 40_000][below(4) as usize], [0, 0, 1 << 20][below(3) as usize]);
    let mut z: Vec<String> = Vec::new();
    for i in 0..n {
        let (a, b) = (below(10_000), below(1 << 40));
        let logit = |whole: i64| format!("{whole}.{b}");
        z.push(match kind {
            "losses" => [format!("{}.{b}", a % 20), format!("0.00{b}"), format!("{a}e-9"), String::from("0")][below(4) as usize].clone(),
            "probabilities" => [format!("0.{b}1"), format!("0.{}{a}", "9".repeat(below(20) as usize)), format!("{}.1e-{}", a % 9 + 1, below(60) + 2), String::from("0.5")][below(4) as usize].clone(),
            _ => match below(12) {
                0 if i > 0 => z[i - 1].clone(),
                1 if i > 0 && !z[i - 1].contains(['e', 'i']) => format!("{}1", z[i - 1]),
                2 => String::from("-1.0000e+09"),
                3 if i > 0 => String::from("-inf"),
                4 => format!("{a}e-320"),
                5 => format!("{a}e{}", below(34)),
                6 if b % 4 == 0 => String::from(if b % 8 == 0 { "3.4028234663852886e38" } else { "-3.4028234663852886e38" }),
                _ => logit(centre + below(spread) as i64 - spread as i64 / 2),
            },
        });
    }
    Case { kind: kind.to_string(), k: below(n as u64) as usize + (kind == "losses" || kind == "probabilities") as usize, z }
}

#[test]
fn every_random_list_question_is_proved() {
    random_lists(3, 4_000);
}

fn random_lists(mut s: u64, n: u64) {
    let (mut seen, mut exact) = (0, 0);
    for _ in 0..n {
        let c = list_question(&mut s);
        for inputs in [Inputs::Exact, Inputs::Rounded] {
            let Ok(a) = c.answer(inputs) else {
                let (masked, zero) = (c.z.iter().any(|t| t == "-inf"), c.kind == "probabilities");
                assert!(masked || zero, "{c:?}: {:?}", c.answer(inputs));
                continue;
            };
            assert_eq!(c.check(inputs, &a), V_PASS, "{inputs:?} {c:?}\n{a:?}");
            seen += 1;
            match &a {
                Answer::Within(b) if inputs == Inputs::Exact => assert!(narrow(b) || [&b.lower, &b.upper].iter().any(|e| e.m.is_empty()), "{c:?}\n{:?}", b.shown),
                Answer::Within(_) => {}
                // a masked class's, which no rounding changes
                a => {
                    assert!(inputs == Inputs::Exact || c.z.iter().any(|t| t == "-inf"), "{c:?}
{a:?}");
                    exact += 1;
                }
            }
        }
    }
    assert!(seen > 7 * n / 4 && exact > n / 40, "{seen} {exact}");
}

/// Numbers are cut to a few digits, as a program prints them. The answer for the rounded numbers must hold for the full ones.
#[test]
fn a_rounded_question_covers_the_true_numbers() {
    let mut s = 4;
    let mut seen = 0;
    for _ in 0..2_000 {
        let mut full = list_question(&mut s);
        let mut printed = full.clone();
        for (f, p) in full.z.iter_mut().zip(&mut printed.z) {
            // four decimals, and then something below half a unit of the last, up or down
            let digits = 1 + splitmix64(&mut s) % 9_999;
            let whole = if full.kind == "probabilities" { 0 } else { splitmix64(&mut s) % 30 };
            let half = splitmix64(&mut s) % 50_000;
            *p = format!("{whole}.{digits:04}");
            *f = if half % 2 == 0 { format!("{p}{half:05}") } else { format!("{whole}.{:04}{:05}", digits - 1, 99_999 - half) };
        }
        let (a, b) = (full.answer(Inputs::Exact), printed.answer(Inputs::Rounded));
        let (Ok(Answer::Within(a)), Ok(Answer::Within(b))) = (a, b) else { continue };
        seen += 1;
        assert_eq!(printed.judge(Inputs::Rounded, b.lower, b.upper, b.nats), V_PASS, "{printed:?}");
        assert!(at_most(&b.shown[0], &a.shown[0]) && at_most(&a.shown[1], &b.shown[1]), "{full:?}\n{printed:?}\n{:?}\n{:?}", a.shown, b.shown);
        // and it is no wider than it must be: the exact question's own interval is not enough
        if full.kind != "losses" {
            assert_ne!(printed.judge(Inputs::Rounded, a.lower, a.upper, a.nats), V_PASS, "{printed:?}");
        }
    }
    assert!(seen > 1_500, "{seen}");
}

#[test]
fn planted_list_errors_are_never_proved() {
    planted_lists(5, 1_500);
}

fn planted_lists(mut s: u64, n: u64) -> u64 {
    let (mut wrong, mut unseen) = (0, 0);
    for _ in 0..n {
        let c = list_question(&mut s);
        let Ok(Answer::Within(b)) = c.answer(Inputs::Exact) else { continue };
        if b.lower.m.len() < 3 || b.upper.m.len() < 3 {
            continue;
        }
        for by in [4, 64, -4, -64] {
            let v = c.judge(Inputs::Exact, moved(&b.lower, by), moved(&b.upper, by), b.nats.clone());
            assert_eq!(v, V_WRONG, "{c:?} moved by {by}");
            wrong += 1;
        }
        if let Answer::Within(u) = c.ask(unpublished).unwrap() {
            let v = c.judge(Inputs::Exact, u.lower, u.upper, b.nats);
            assert!(v == V_ERROR_UNCHECKED || v == V_PASS, "{c:?}");
            unseen += (v == V_ERROR_UNCHECKED) as u64;
        }
    }
    assert!(wrong > 7 * n / 3 && unseen > n / 3, "{wrong} {unseen}");
    wrong
}

/// Acceptance checks.
#[test]
#[ignore]
fn acceptance() {
    let mut wrong = 0;
    for seed in [1, 2] {
        // each question is also asked with its numbers rounded
        random_questions(seed << 32, 5_000);
        random_lists(seed << 32 | 1, 5_000);
        wrong += planted_errors(seed << 32 | 2, 1_000) + planted_lists(seed << 32 | 3, 1_000);
        println!("seed {seed}: 10,000 questions proved, and the same ones rounded; {wrong} planted errors so far, all called wrong");
    }
    assert!(wrong >= 10_000, "{wrong}");
}

/// A total of 2,000·689.677 = 1,379,354 nats, or 1,989,987 bits.
#[test]
fn long_totals_are_proved() {
    let c = Case::new("probabilities", 1, &"3e-300 ".repeat(2_000));
    let Ok(Answer::Within(b)) = c.answer(Inputs::Exact) else { panic!() };
    assert!(b.shown[0].starts_with("1989986.9"), "{:?}", b.shown);
    assert_eq!(c.check(Inputs::Exact, &Answer::Within(b.clone())), V_PASS);
    for by in [64, -64] {
        assert_eq!(c.judge(Inputs::Exact, moved(&b.lower, by), moved(&b.upper, by), b.nats.clone()), V_WRONG);
    }
    let nats = Some((end(false, 1 << 19, 0), end(false, 1 << 20, 0)));
    assert_eq!(c.judge(Inputs::Exact, end(false, 1 << 18, 0), end(false, 1 << 21, 0), nats), V_WRONG);
}

/// The largest questions: run with `--release -- --ignored --nocapture`. Each must take under 20 s, the tool server's limit, and stay within the checker's work.
#[test]
#[ignore]
fn the_largest_questions() {
    let mut s = 6;
    let mut list = |n: usize, f: &dyn Fn(u64, u64) -> String| (0..n).map(|_| f(splitmix64(&mut s), splitmix64(&mut s))).collect::<Vec<_>>();
    let (classes, words) = (riftmaths::numeric::MAX_CLASSES, riftmaths::numeric::MAX_WORDS);
    let cases = [
        ("loss", "printed logits", list(classes, &|a, _| format!("{}.{:04}", a % 30, a % 9_999))),
        ("loss", "full logits", list(classes, &|a, b| format!("-{}.{b:020}", a % 5_000))),
        ("p", "tiny logits, 30 digits", list(classes, &|a, b| format!("{:010}{:020}e-{}", a % 10_000_000_000, b, 300 + a % 100))),
        ("bits", "fractions", list(classes, &|a, b| format!("{}/{}", a % 1_000_000, b))),
        ("losses", "losses", list(words, &|a, b| format!("{}.{b:016}", a % 10))),
        ("losses", "tiny losses, 30 digits", list(words, &|a, b| format!("{:010}{:020}e-{}", a % 10_000_000_000, b, a % 400))),
        ("probabilities", "probabilities", list(words, &|_, b| format!("0.{b:020}"))),
        ("probabilities", "tiny probabilities, 30 digits", list(words, &|a, b| format!("0.{:09}{b:020}e-{}", a % 1_000_000_000, a % 400))),
    ];
    for (kind, name, z) in cases {
        let c = Case { kind: kind.to_string(), k: 1, z };
        for inputs in [Inputs::Exact, Inputs::Rounded] {
            let t = std::time::Instant::now();
            let Ok(a) = c.answer(inputs) else { continue };
            let engine = t.elapsed().as_secs_f32();
            let v = c.check(inputs, &a);
            println!("{kind}, {name}, {inputs:?}: engine {engine:.2} s, checker {:.2} s, verdict {v}", t.elapsed().as_secs_f32() - engine);
        }
    }
}
