//! Seeded problem generator: splitmix64, templates as data, split by template ID
//! (`id % 5`: 0-2 train, 3 validation, 4 sealed), train operands 1-6 digits, held-out up to 20.

use riftmaths::gen::*;
use riftmaths::sha256::sha256_hex;
use riftmaths::tools::*;

fn digit_count(text: &str) -> usize {
    text.split('/').map(|p| p.trim_start_matches('-').len()).max().unwrap()
}

#[test]
fn splitmix64_reference_values() {
    // splitmix64 from state 0: first outputs of Vigna's splitmix64
    let mut s = 0u64;
    assert_eq!(splitmix64(&mut s), 0xe220a8397b1dcdaf);
    assert_eq!(splitmix64(&mut s), 0x6e789e6aa1b965f4);
    assert_eq!(splitmix64(&mut s), 0x06c45d188009454f);
}

#[test]
fn every_family_has_fifteen_templates_with_both_slots_once() {
    for &f in FAMILIES.iter() {
        let ts = templates_of(f);
        assert_eq!(ts.len(), 15, "{}", tool_name(f));
        for t in ts {
            assert_eq!(t.matches("{a}").count(), 1, "{t}");
            assert_eq!(t.matches("{b}").count(), 1, "{t}");
        }
    }
    assert_eq!(FAMILIES.len(), 11);
}

#[test]
fn split_is_template_id_mod_5() {
    let want = [SPLIT_TRAIN, SPLIT_TRAIN, SPLIT_TRAIN, SPLIT_VALIDATION, SPLIT_SEALED];
    for t in 0..15u16 {
        assert_eq!(split_of_template(t), want[(t % 5) as usize]);
    }
}

#[test]
fn same_seed_same_problems_other_seed_different() {
    let a = generate(1, 300, SPLIT_ALL);
    let b = generate(1, 300, SPLIT_ALL);
    let c = generate(2, 300, SPLIT_ALL);
    assert_eq!(a.text, b.text);
    assert_eq!((&a.a_text, &a.b_text, &a.family, &a.template), (&b.a_text, &b.b_text, &b.family, &b.template));
    assert_ne!(a.text, c.text);
    assert_eq!(a.id, (0..300).collect::<Vec<u32>>());
}

#[test]
fn problems_respect_their_split() {
    for split in [SPLIT_TRAIN, SPLIT_VALIDATION, SPLIT_SEALED] {
        let p = generate(7, 400, split);
        for i in 0..400 {
            assert_eq!(split_of_template(p.template[i]), split);
            assert_eq!(p.split[i], split);
        }
    }
    let train = generate(7, 1000, SPLIT_TRAIN);
    assert!(train.a_text.iter().chain(&train.b_text).all(|t| digit_count(t) <= 6));
    let val = generate(7, 1000, SPLIT_VALIDATION);
    let max = val.a_text.iter().chain(&val.b_text).map(|t| digit_count(t)).max().unwrap();
    assert!(max > 6 && max <= 20, "validation operands reach 7-20 digits, got {max}");
}

#[test]
fn text_is_the_template_with_the_operands_filled_in() {
    let p = generate(3, 200, SPLIT_ALL);
    for i in 0..200 {
        let t = template_text(p.family[i], p.template[i]);
        assert_eq!(p.text[i], t.replace("{a}", &p.a_text[i]).replace("{b}", &p.b_text[i]));
    }
    let fams: std::collections::BTreeSet<u16> = p.family.iter().copied().collect();
    assert_eq!(fams.len(), FAMILIES.len(), "200 problems cover every family");
}

#[test]
fn generated_problems_never_ask_for_an_error() {
    let p = generate(5, 2000, SPLIT_ALL);
    for i in 0..2000 {
        let f = p.family[i];
        if f == OP_DIVMOD || f == OP_RAT_REDUCE || f == OP_RAT_DIV {
            assert!(!p.b_text[i].starts_with('0') && !p.b_text[i].starts_with("-0"), "{}", p.text[i]);
        }
        if f == OP_POW {
            assert!(!p.b_text[i].starts_with('-'));
        }
    }
}

/// SHA-256 (hex) of the `text` lines of `generate(1, 200, SPLIT_ALL)`, each line followed by a newline.
/// It changes whenever the generator's output changes, so change it only on purpose.
const GENERATOR_STREAM_DIGEST: &str = "81ac2c2ae6594662c00e5436df05e6b1971e1845c15b596ced1667e484f5bfab";

#[test]
fn the_existing_generator_stream_is_pinned() {
    let p = generate(1, 200, SPLIT_ALL);
    let mut lines = String::new();
    for t in &p.text {
        lines.push_str(t);
        lines.push('\n');
    }
    assert_eq!(sha256_hex(lines.as_bytes()), GENERATOR_STREAM_DIGEST);
}
