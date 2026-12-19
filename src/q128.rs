//! Exact rationals in `i128`. This is the checker path and
//! the display path: `cutplan::check_plan_status` and `cutplan::plan_q` recompute a plan here, and the
//! tests use it as an independent model. It is never on the traced path, which goes through `engine::call` one
//! micro-op at a time. The plain `add`, `sub`, `mul`, `div`, `cmp` panic with a message on overflow, which
//! is right for the tests and for display of values known to be small. The checked forms (`checked_*`)
//! return None instead, so the checker can say "unchecked" for a value it cannot hold rather than die.

use std::cmp::Ordering;

/// A reduced rational: `den > 0` and `gcd(|num|, den) = 1`; zero is `0/1`. Build with `q` or `qi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q {
    pub num: i128,
    pub den: i128,
}

const OVERFLOW: &str = "q128: i128 overflow";

/// Greatest common divisor of two unsigned numbers; `gcd(0, b) = b`.
fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// `num / den` in lowest terms with a positive denominator. None when `den == 0` or the sign flip overflows.
fn norm(num: i128, den: i128) -> Option<Q> {
    if den == 0 {
        return None;
    }
    let (n, d) = if den < 0 { (num.checked_neg()?, den.checked_neg()?) } else { (num, den) };
    if n == 0 {
        return Some(Q { num: 0, den: 1 });
    }
    let g = gcd(n.unsigned_abs(), d as u128) as i128;
    Some(Q { num: n / g, den: d / g })
}

/// `num / den` in lowest terms with a positive denominator. Panics when `den == 0`.
pub fn q(num: i128, den: i128) -> Q {
    assert!(den != 0, "q128: zero denominator");
    norm(num, den).expect(OVERFLOW)
}

/// The integer `n` as a rational.
pub fn qi(n: i128) -> Q {
    Q { num: n, den: 1 }
}

/// Sum, or None when an intermediate or the reduced result does not fit i128.
pub fn checked_add(a: Q, b: Q) -> Option<Q> {
    if a.den <= 0 || b.den <= 0 {
        return None;
    }
    let n = a.num.checked_mul(b.den)?.checked_add(b.num.checked_mul(a.den)?)?;
    norm(n, a.den.checked_mul(b.den)?)
}

/// Difference, or None on overflow.
pub fn checked_sub(a: Q, b: Q) -> Option<Q> {
    checked_add(a, Q { num: b.num.checked_neg()?, den: b.den })
}

/// Product, cross-cancelled first so the intermediate products stay small. None on overflow.
pub fn checked_mul(a: Q, b: Q) -> Option<Q> {
    if a.den <= 0 || b.den <= 0 {
        return None;
    }
    let g1 = gcd(a.num.unsigned_abs(), b.den as u128) as i128;
    let g2 = gcd(b.num.unsigned_abs(), a.den as u128) as i128;
    let n = (a.num / g1).checked_mul(b.num / g2)?;
    let d = (a.den / g2).checked_mul(b.den / g1)?;
    norm(n, d)
}

/// Quotient; None when the divisor is zero or the result does not fit.
pub fn checked_div(a: Q, b: Q) -> Option<Q> {
    if b.num == 0 {
        return None;
    }
    checked_mul(a, norm(b.den, b.num)?)
}

/// Order of two rationals, or None when a cross product does not fit (cross-multiplication is valid
/// because both denominators are positive).
pub fn checked_cmp(a: Q, b: Q) -> Option<Ordering> {
    if a.den <= 0 || b.den <= 0 {
        return None;
    }
    Some(a.num.checked_mul(b.den)?.cmp(&b.num.checked_mul(a.den)?))
}

pub fn add(a: Q, b: Q) -> Q {
    checked_add(a, b).expect(OVERFLOW)
}

pub fn sub(a: Q, b: Q) -> Q {
    checked_sub(a, b).expect(OVERFLOW)
}

/// Product, cross-cancelled first so the intermediate products stay small.
pub fn mul(a: Q, b: Q) -> Q {
    checked_mul(a, b).expect(OVERFLOW)
}

/// Quotient; None when the divisor is zero. Panics on overflow.
pub fn div(a: Q, b: Q) -> Option<Q> {
    if b.num == 0 {
        return None;
    }
    Some(mul(a, q(b.den, b.num)))
}

/// Order of two rationals.
pub fn cmp(a: Q, b: Q) -> Ordering {
    checked_cmp(a, b).expect(OVERFLOW)
}

/// Mathematical floor, also for negative values.
pub fn floor(a: Q) -> i128 {
    a.num.div_euclid(a.den)
}

/// ceil(n / d) for d > 0 and n >= 0. Cannot overflow: the rounding up adds at most one to a quotient <= n.
pub fn ceil_div(n: i128, d: i128) -> i128 {
    assert!(d > 0 && n >= 0, "q128: ceil_div needs d > 0 and n >= 0");
    let quo = n / d;
    if n % d == 0 {
        quo
    } else {
        quo + 1
    }
}

/// "123", "-7", "n/d" (n signed, d unsigned and not zero): exactly the forms `value::push_text` takes.
/// Decimals, a signed or zero denominator, a second slash and empty or non-digit text are None.
pub fn parse(s: &str) -> Option<Q> {
    fn unsigned(t: &str) -> Option<i128> {
        if t.is_empty() || !t.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        t.parse().ok()
    }
    fn signed(t: &str) -> Option<i128> {
        match t.strip_prefix('-') {
            Some(rest) => unsigned(rest).map(|m| -m),
            None => unsigned(t),
        }
    }
    match s.split_once('/') {
        None => signed(s).map(qi),
        Some((n, d)) => {
            let den = unsigned(d)?;
            if den == 0 {
                return None;
            }
            Some(q(signed(n)?, den))
        }
    }
}

/// "n" when the denominator is 1, else "n/d" (both parts, the denominator always positive).
pub fn text(a: Q) -> String {
    if a.den == 1 {
        a.num.to_string()
    } else {
        format!("{}/{}", a.num, a.den)
    }
}
