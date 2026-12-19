//! The checker on very long input: it must answer V_ERROR_UNCHECKED and must not
//! overflow the stack. Kept in its own target because a stack overflow aborts the whole test process,
//! which would hide the other check_expr tests.

use riftmaths::check::{check_expr, V_ERROR_UNCHECKED, V_PASS, V_WRONG};
use riftmaths::tools::ERR_NONE;
use riftmaths::value::{arena_new, push_i128};

/// Runs the checker on `text` with a planted integer `value`, on a spawned thread with the default stack.
fn verdict_on_a_default_stack(text: String, value: i128) -> u8 {
    std::thread::spawn(move || {
        let mut ar = arena_new();
        let v = push_i128(&mut ar, value);
        check_expr(&text, v, ERR_NONE, &ar)
    })
    .join()
    .expect("the checker thread panicked or overflowed")
}

/// Runs the checker on a text it must refuse, with a planted result that is never read.
fn unchecked_on_a_default_stack(text: String) -> u8 {
    verdict_on_a_default_stack(text, 200_001)
}

#[test]
fn a_chain_of_two_hundred_thousand_additions_is_unchecked_without_a_stack_overflow() {
    let mut text = String::from("1");
    for _ in 0..200_000 {
        text.push_str("+1");
    }
    assert_eq!(unchecked_on_a_default_stack(text), V_ERROR_UNCHECKED);
}

#[test]
fn a_chain_of_two_hundred_thousand_powers_is_unchecked_without_a_stack_overflow() {
    let text = format!("2{}", "^2".repeat(200_000));
    assert_eq!(unchecked_on_a_default_stack(text), V_ERROR_UNCHECKED);
}

/// `1` followed by `n` additions of `+1`: the value is n + 1.
fn chain_of_additions(n: usize) -> String {
    format!("1{}", "+1".repeat(n))
}

#[test]
fn ten_thousand_operators_are_the_largest_checked_chain_and_it_is_evaluated() {
    let text = chain_of_additions(10_000);
    assert_eq!(verdict_on_a_default_stack(text.clone(), 10_001), V_PASS);
    assert_eq!(verdict_on_a_default_stack(text, 10_000), V_WRONG, "guard: the chain is evaluated, not skipped");
}

#[test]
fn ten_thousand_and_one_operators_are_unchecked_on_a_default_stack() {
    assert_eq!(verdict_on_a_default_stack(chain_of_additions(10_001), 10_002), V_ERROR_UNCHECKED);
}
