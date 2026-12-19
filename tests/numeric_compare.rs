//! Comparing a program's numbers with the true ones.

use riftmaths::check::*;
use riftmaths::gen::splitmix64;
use riftmaths::numeric::*;
use Format::*;
use Match::*;

const NAMES: [&str; 4] = ["f16", "bf16", "f32", "f64"];

fn f32s(x: f32) -> String {
    format!("f32:{:08x}", x.to_bits())
}

fn f64s(x: f64) -> String {
    format!("f64:{:016x}", x.to_bits())
}

// ------------------------------------------------------------------ floats

/// Against Rust's own reader.
#[test]
fn the_nearest_float() {
    let mut s = 1;
    let mut texts: Vec<String> = ["0", "-0.0", "16777217", "-16777219", "1.5e-45", "7e-46", "7.1e-46", "3.4028235e38", "3.40282356e38", "1e-50", "2.4703282292062327e-324", "5e-324", "1.7976931348623157e308", "0.1", "9007199254740993"]
        .map(String::from)
        .to_vec();
    for _ in 0..20_000 {
        let (a, b) = (splitmix64(&mut s), splitmix64(&mut s));
        texts.push(match a % 4 {
            0 => format!("{}", f32::from_bits(b as u32)),
            1 => format!("{:e}", f64::from_bits(b)),
            // halfway between two f32s
            2 => format!("{:e}", (f32::from_bits(b as u32 & 0x7ffffffe) as f64 + f32::from_bits((b as u32 & 0x7ffffffe) + 1) as f64) / 2.0),
            _ => format!("-{}.{b}e{}", a % 10, (a >> 8) as i64 % 60),
        });
    }
    let mut seen = 0;
    for t in texts.iter().filter(|t| !t.contains(['N', 'i'])) {
        let wide = t.parse::<f64>().unwrap();
        let narrow = t.parse::<f32>().unwrap();
        for (f, want, over) in [(F32, f32s(narrow), narrow.is_infinite()), (F64, f64s(wide), wide.is_infinite())] {
            let got = nearest(f, t);
            assert_eq!(got.is_err(), over, "{t}: {got:?}");
            let Ok(got) = got else { continue };
            assert_eq!(got, want, "{t}");
            assert!(check_nearest(t, f, &got), "{t}");
            let bits = u64::from_str_radix(&got[4..], 16).unwrap();
            let w = got.len() - 4;
            for other in [bits.wrapping_add(1), bits.wrapping_sub(1), bits ^ 1 << (4 * w - 1)] {
                let other = format!("{other:0w$x}");
                assert!(!check_nearest(t, f, &format!("{}{}", &got[..4], &other[other.len() - w..])), "{t}: {other}");
            }
            seen += 1;
        }
    }
    assert!(seen > 25_000, "{seen}");
    for (t, want) in [("inf", "f32:7f800000"), ("-inf", "f32:ff800000")] {
        assert_eq!(nearest(F32, t).unwrap(), want);
        assert!(check_nearest(t, F32, want) && !check_nearest(t, F32, "f32:7f7fffff"));
    }
    assert!(nearest(F32, "nan").is_err() && nearest(F32, "f32:3f800000").is_err() && nearest(F32, "").is_err());
}

/// Every 16-bit float, and every halfway point, written out in full.
#[test]
fn every_short_float() {
    for (f, name, value) in [(F16, "f16", &(|b: u32| {
        let (e, m) = ((b >> 10) as i32, (b & 1023) as f64);
        if e == 0 { m * 2f64.powi(-24) } else { (m + 1024.0) * 2f64.powi(e - 25) }
    }) as &dyn Fn(u32) -> f64), (Bf16, "bf16", &|b| f32::from_bits(b << 16) as f64)] {
        let first_infinite = if f == F16 { 0x7c00 } else { 0x7f80 };
        let text = |x: f64| if x >= 1.0 { format!("{x:.30}") } else { format!("{x:.140}") };
        for b in 0..first_infinite {
            let want = format!("{name}:{b:04x}");
            assert_eq!(nearest(f, &text(value(b))).as_deref(), Ok(&*want));
            if b + 1 < first_infinite {
                let half = text((value(b) + value(b + 1)) / 2.0);
                let even = format!("{name}:{:04x}", b + (b & 1));
                assert_eq!(nearest(f, &half).as_deref(), Ok(&*even), "{half}");
                if b % 16 == 1 {
                    assert!(check_nearest(&half, f, &even) && !check_nearest(&half, f, &want));
                }
            }
        }
    }
    assert!(nearest(F16, "65519.99").is_ok() && nearest(F16, "65520").is_err());
}

// ------------------------------------------------------------------ a whole softmax

const PARTS: [Part; 5] = [Part::P, Part::Rest, Part::LogP, Part::Loss, Part::LossBits];

fn texts(z: &str) -> Vec<&str> {
    z.split_whitespace().collect()
}

#[test]
fn every_class_at_once_is_the_same_as_one_by_one() {
    let mut s = 2;
    let mut lists: Vec<String> = ["1", "0 0", "1 1 -inf", "-inf 5 5", "1 -1e9 2", "0 -20000 -30000.5", "3.4e38 0 -3.4e38", "1e5 1e5 1e5", "1e3 1e3 1e3 -5", "1e8 2e8 -1e9 0.5", "1e4 9e3 0 -9e3"].map(String::from).to_vec();
    for _ in 0..150 {
        let n = splitmix64(&mut s) % 7 + 1;
        if n % 2 == 0 {
            lists.push((0..n).map(|_| format!("{}e{} ", splitmix64(&mut s) % 10, splitmix64(&mut s) % 7)).collect());
        }
        let spread = [3, 300, 30_000][splitmix64(&mut s) as usize % 3];
        lists.push((0..n).map(|_| format!("-{}.{:04} ", splitmix64(&mut s) % spread, splitmix64(&mut s) % 10_000)).collect());
    }
    for z in &lists {
        let z = texts(z);
        for part in PARTS.into_iter().chain([Part::Gradient(0)]) {
            for inputs in [Inputs::Exact, Inputs::Rounded] {
                let one = |i| answer(&Question::Class(part, &z, i), inputs);
                let all = answer_all(part, &z, inputs);
                let Ok(mut all) = all else {
                    assert!((0..z.len()).any(|i| one(i).is_err()), "{part:?} {inputs:?} {z:?}: {all:?}");
                    continue;
                };
                assert_eq!(all.len(), z.len());
                for (i, a) in all.iter().enumerate() {
                    assert_eq!(one(i).as_ref(), Ok(a), "{part:?} {inputs:?} {z:?} class {i}");
                }
                assert_eq!(check_all(part, &z, inputs, &all), V_PASS, "{part:?} {inputs:?} {z:?}");
                all.rotate_left(1);
                if all[0] != all[z.len() - 1] && inputs == Inputs::Exact {
                    assert_ne!(check_all(part, &z, inputs, &all), V_PASS, "{part:?} {z:?}");
                }
                all.pop();
                assert_eq!(check_all(part, &z, inputs, &all), V_WRONG, "{part:?} {z:?}: one answer is missing");
            }
        }
    }
}

// ------------------------------------------------------------------ the lines

/// The engine's comparison, which the checker must share.
#[track_caller]
fn compare(q: Question, inputs: Inputs, f: Format, ulps: Option<&str>, got: &str, rounded: bool) -> Comparison {
    let a = answer(&q, inputs).unwrap();
    let class = if let Question::Class(_, _, i) = q { i } else { 0 };
    let c = Lines::new(&q, inputs, f, ulps).unwrap().compare(class, &a, got, rounded).unwrap();
    let says = Judge::new(q, inputs, f, ulps).unwrap().says(class, &a, got, rounded);
    assert_eq!(says, Some(c.says), "{q:?} {inputs:?} {f:?} {got} {rounded}: {c:?}");
    c
}

fn says(q: Question, f: Format, got: &str) -> Match {
    compare(q, Inputs::Exact, f, None, got, false).says
}

/// By hand. In `f32`, u = 2^-24 = 5.96e-8.
#[test]
fn the_lines_by_hand() {
    // the square root of 4 is 2, where the gap is 2^-22 = 2.384e-7: one agrees, and more disagrees
    let root = Question::Of(Function::Sqrt, "4");
    for (got, want) in [("2", Agrees), ("2.000000119", Agrees), ("2.000000238", Agrees), ("2.00000024", Disagrees), ("1.9999997", Disagrees)] {
        assert_eq!(says(root, F32, got), want, "{got}");
    }
    // e^0 = 1: 3 gaps of 1.192e-7 agree, and more than 20 disagree
    let e = Question::Of(Function::Exp, "0");
    for (got, want) in [("1.00000035", Agrees), ("1.00000036", CannotTell), ("1.00000238", CannotTell), ("1.00000239", Disagrees)] {
        assert_eq!(says(e, F32, got), want, "{got}");
    }
    // two equal logits: D = 0, g = 1, K = 92. Line 1: S = 1 + 2, 95u = 5.6624e-6. Line 2: S = 1 + 0, 93u. So line 2 is the nearer.
    let z = ["0", "0"];
    let p = Question::Class(Part::P, &z, 0);
    for (got, want) in [("0.5", Agrees), ("0.5000028", Agrees), ("0.50000284", Disagrees), ("0.4999972", Agrees), ("0.4999971", Disagrees)] {
        assert_eq!(says(p, F32, got), want, "{got}");
    }
    // largest logit 100: line 2 has S = 101, so 193u·½ = 5.7517e-6
    let z = ["100", "100"];
    let p = Question::Class(Part::P, &z, 0);
    for (got, want) in [("0.5000028", Agrees), ("0.500003", CannotTell), ("0.50000575", CannotTell), ("0.50000576", Disagrees)] {
        assert_eq!(says(p, F32, got), want, "{got}");
    }
    // the total size of losses 1 and 3 is 4 nats, over 2 words: 2·1.4427 = 2.8854 bits. (1 + 2 + 8)u of it is 1.8918e-6, and (2 + 8)u 1.7198e-6.
    // the mean is 2/log 2 = 2.885390081777…
    let list = ["1", "3"];
    let b = Question::BitsPerWord(Given::Losses, &list, 2);
    for (got, want) in [("2.8853919", Agrees), ("2.885392", Disagrees), ("2.8853882", Agrees), ("2.8853881", Disagrees)] {
        assert_eq!(says(b, F32, got), want, "{got}");
    }
    // the caller's ulps replace both lines
    assert_eq!(compare(e, Inputs::Exact, F32, Some("20"), "1.0000023", false).says, Agrees);
    assert_eq!(compare(e, Inputs::Exact, F32, Some("0.5"), "1.0000001", false).says, Disagrees);
    assert!(Lines::new(&e, Inputs::Exact, F32, Some("-1")).is_err() && Judge::new(e, Inputs::Exact, F32, Some("-1")).is_none());
    // the distance: 3 gaps of 2^-23 above 1
    assert_eq!(compare(e, Inputs::Exact, F32, None, "f32:3f800003", false).ulps, Some([String::from("3"), String::from("3")]));
}

#[test]
fn printed_figures() {
    let z = ["2", "1", "0"];
    let loss = Question::Class(Part::Loss, &z, 0);
    // 0.40760596…
    let rounded = |q, got: &str| compare(q, Inputs::Exact, F32, None, got, true).says;
    for (got, want) in [("0.4076", Agrees), ("0.41", Agrees), ("0.4077", Disagrees), ("0.4", CannotTell), ("0", CannotTell), ("1", Disagrees)] {
        assert_eq!(rounded(loss, got), want, "{got}");
    }
    assert_eq!(compare(loss, Inputs::Exact, F32, None, "0.4077", false).says, Disagrees);
    // a probability printed 0.0000 has too few digits for a small truth
    let z = ["0", "20"];
    let p = compare(Question::Class(Part::P, &z, 0), Inputs::Exact, F32, None, "0.0000", true);
    assert!(p.says == CannotTell && p.why.contains("too few digits"), "{p:?}");
    // logits printed to 1 digit leave the truth open
    let z = ["2.0", "1.0"];
    let q = Question::Class(Part::P, &z, 0);
    let c = compare(q, Inputs::Rounded, F32, None, "0.73", false);
    assert!(c.says == CannotTell && c.why.contains("rounded"), "{c:?}");
    assert_eq!(compare(q, Inputs::Rounded, F32, None, "0.8", false).says, Disagrees);
}

#[test]
fn infinities_and_lost_probabilities() {
    let z = ["0", "-95", "-120", "-inf", "-1000000000"];
    let of = |part, i| Question::Class(part, &z, i);
    for bad in ["nan", "inf", "-inf", "f32:7fc00000"] {
        assert_eq!(says(of(Part::P, 0), F32, bad), Disagrees, "{bad}");
    }
    // a masked class
    for (part, got, want) in [(Part::Loss, "inf", Agrees), (Part::Loss, "-inf", Disagrees), (Part::Loss, "0.5", Disagrees), (Part::LogP, "-inf", Agrees), (Part::LogP, "inf", Disagrees), (Part::P, "0", Agrees), (Part::P, "0.5", Disagrees)] {
        assert_eq!(says(of(part, 3), F32, got), want, "{part:?} {got}");
    }
    // p = 5.5e-42 is a tiny float with few digits: its loss of 95 may come out as −log of a float near it, or as infinite where small numbers become 0
    for (i, got, want) in [
        (1, "95", Agrees), (1, "95.0001", CannotTell), (1, "103.27", CannotTell), (1, "inf", CannotTell), (1, "104", Disagrees), (1, "0.5", Disagrees), (1, "-inf", Disagrees),
        (2, "120", Agrees), (2, "inf", CannotTell), (2, "103.27", CannotTell), (2, "0.5", Disagrees), (2, "150", Disagrees), (4, "1000000000", Agrees), (4, "inf", CannotTell), (4, "0.5", Disagrees),
    ] {
        assert_eq!(says(of(Part::Loss, i), F32, got), want, "class {i}: {got}");
        let minus = got.strip_prefix('-').map_or(format!("-{got}"), String::from);
        assert_eq!(says(of(Part::LogP, i), F32, &minus), want, "class {i}: {minus}");
    }
    assert_eq!(says(of(Part::Loss, 1), F64, "inf"), Disagrees);
    // too large for the format
    assert_eq!(says(Question::Of(Function::Exp, "100"), F32, "inf"), Agrees);
    assert_eq!(says(Question::Of(Function::Exp, "100"), F64, "inf"), Disagrees);
    assert_eq!(says(Question::Of(Function::Exp, "80"), F32, "inf"), Disagrees);
}

/// The engine and the checker say the same of right numbers, rounded ones and wrong ones, in every format.
#[test]
fn the_engine_and_the_checker_always_agree() {
    let mut s = 4;
    let mut count = [0u32; 3];
    for _ in 0..12_000 {
        let mut below = |n: u64| splitmix64(&mut s) % n;
        let f = [F16, Bf16, F32, F64][below(4) as usize];
        let n = [1, 2, 3, 10, 40][below(5) as usize];
        let spread = [1.0, 10.0, 120.0, 20_000.0][below(4) as usize];
        let z: Vec<f64> = (0..n).map(|_| (below(1 << 30) as f64 / (1u64 << 30) as f64 - 0.5) * spread).collect();
        let i = below(n) as usize;
        let t: Vec<String> = z.iter().map(|&x| if f == F64 { f64s(x) } else { f32s(x as f32) }).collect();
        let t: Vec<&str> = t.iter().map(|t| &**t).collect();
        let printed: Vec<String> = z.iter().map(|x| format!("{x:.4}")).collect();
        let printed: Vec<&str> = printed.iter().map(|t| &**t).collect();
        let (top, sum) = (z.iter().fold(f64::MIN, |a, &b| a.max(b)), |x: f64| z.iter().map(|z| (z - x).exp()).sum::<f64>());
        let loss = top - z[i] + sum(top).ln();
        let part = [Part::P, Part::Rest, Part::LogP, Part::Loss, Part::LossBits, Part::Gradient(i), Part::Gradient(0)][below(7) as usize];
        let p = (-loss).exp();
        let truth = match part {
            Part::P => p,
            Part::Rest => 1.0 - p,
            Part::LogP => -loss,
            Part::Loss => loss,
            Part::LossBits => loss / 2f64.ln(),
            Part::Gradient(t) => p - (t == i) as u32 as f64,
        };
        let off = truth * (1.0 + [0.0, 1e-7, 1e-5, 1e-2, -0.5][below(5) as usize] * below(100) as f64 / 10.0);
        let (got, rounded) = match below(6) {
            0 => (format!("{off:.4}"), true),
            1 => (format!("{off:.1e}"), true),
            2 => (String::from(["inf", "-inf", "0", "nan", "1"][below(5) as usize]), false),
            3 => (f32s(off as f32), false),
            4 => (f64s(off), false),
            _ => (format!("{off:e}"), false),
        };
        let exact = below(3) > 0;
        let ulps = [None, None, None, Some("2.5")][below(4) as usize];
        let q = Question::Class(part, if exact { &t } else { &printed }, i);
        let c = compare(q, if exact { Inputs::Exact } else { Inputs::Rounded }, f, ulps, &got, rounded);
        count[c.says as usize] += 1;
        assert_eq!(c.why.is_empty(), c.says != CannotTell, "{c:?}");
    }
    assert!(count.iter().all(|&c| c > 1_500), "{count:?}");
}

/// Careful `f32` code on random logits is never called wrong, and a probability 1.1 times line 2 away always is.
#[test]
fn right_code_is_never_called_wrong() {
    let mut s = 5;
    let mut agrees = 0;
    for _ in 0..200 {
        let n = [2, 10, 100][splitmix64(&mut s) as usize % 3];
        let spread = [0.1, 3.0, 30.0][splitmix64(&mut s) as usize % 3];
        let z: Vec<f32> = (0..n).map(|_| (splitmix64(&mut s) as f32 / u64::MAX as f32 - 0.5) * spread).collect();
        let t: Vec<String> = z.iter().map(|&x| f32s(x)).collect();
        let t: Vec<&str> = t.iter().map(|t| &**t).collect();
        let top = z.iter().fold(f32::MIN, |a, &b| a.max(b));
        let e: Vec<f32> = z.iter().map(|z| (z - top).exp()).collect();
        let total: f32 = e.iter().sum();
        for (part, value) in [(Part::P, &(|e: f32| e / total) as &dyn Fn(f32) -> f32), (Part::Loss, &|e| -(e / total).ln())] {
            let (all, lines) = (answer_all(part, &t, Inputs::Exact).unwrap(), Lines::new(&Question::Class(part, &t, 0), Inputs::Exact, F32, None).unwrap());
            for (i, a) in all.iter().enumerate() {
                let c = lines.compare(i, a, &f32s(value(e[i])), false).unwrap();
                assert_ne!(c.says, Disagrees, "{t:?} {part:?} {i}: {c:?}");
                agrees += (c.says == Agrees) as u32;
                if part == Part::P {
                    let wrong = format!("{:e}", value(e[i]) as f64 * 1.001);
                    assert_eq!(lines.compare(i, a, &wrong, false).unwrap().says, Disagrees);
                }
            }
        }
    }
    assert!(agrees > 10_000, "{agrees}");
}

/// A 50,257-class `f32` softmax with every class compared, in under 20 s. Run with `--release -- --ignored --nocapture`.
#[test]
#[ignore]
fn a_whole_vocabulary() {
    let mut s = 6;
    for spread in [3.0, 30.0] {
        let z: Vec<f32> = (0..50_257).map(|_| (splitmix64(&mut s) as f32 / u64::MAX as f32 - 0.5) * spread).collect();
        let t: Vec<String> = z.iter().map(|&x| f32s(x)).collect();
        let t: Vec<&str> = t.iter().map(|t| &**t).collect();
        let printed: Vec<String> = z.iter().map(|x| format!("{x:.4}")).collect();
        let printed: Vec<&str> = printed.iter().map(|t| &**t).collect();
        let total: f64 = z.iter().map(|&z| (z as f64).exp()).sum();
        for (part, inputs) in [(Part::P, Inputs::Exact), (Part::LogP, Inputs::Exact), (Part::P, Inputs::Rounded), (Part::LogP, Inputs::Rounded)] {
            let t = if inputs == Inputs::Exact { &t } else { &printed };
            let clock = std::time::Instant::now();
            let all = answer_all(part, t, inputs).unwrap();
            let answered = clock.elapsed().as_secs_f32();
            let v = check_all(part, t, inputs, &all);
            let checked = clock.elapsed().as_secs_f32();
            let q = Question::Class(part, t, 0);
            let (lines, judge) = (Lines::new(&q, inputs, F32, None).unwrap(), Judge::new(q, inputs, F32, None).unwrap());
            let mut count = [0; 3];
            for (i, a) in all.iter().enumerate() {
                let p = (z[i] as f64).exp() / total;
                let got = f32s(if part == Part::P { p } else { p.ln() } as f32);
                let c = lines.compare(i, a, &got, false).unwrap();
                assert_eq!(judge.says(i, a, &got, false), Some(c.says));
                count[c.says as usize] += 1;
            }
            println!("{part:?} {inputs:?}: answers {answered:.1} s, check {:.1} s, compare {:.1} s, verdict {v}, {count:?}", checked - answered, clock.elapsed().as_secs_f32() - checked);
        }
    }
}

#[test]
fn format_names() {
    assert_eq!(FORMATS.map(|f| f.0), NAMES);
}

/// Most of a vocabulary masked by −1e9, as PyTorch programs do it. Each part of the work is fast, for p and for log p.
#[test]
fn most_classes_masked_by_a_large_number() {
    let t: Vec<String> = (0..50_257).map(|i| f32s(if i % 503 == 0 { (i % 19) as f32 / 4.0 } else { -1e9 })).collect();
    let t: Vec<&str> = t.iter().map(|t| &**t).collect();
    for (part, masked) in [(Part::P, "0"), (Part::LogP, "-1000000000")] {
        let clock = std::time::Instant::now();
        let seconds = || clock.elapsed().as_secs_f32();
        let all = answer_all(part, &t, Inputs::Exact).unwrap();
        let answered = seconds();
        assert_eq!(check_all(part, &t, Inputs::Exact, &all), V_PASS);
        let checked = seconds();
        let q = Question::Class(part, &t, 0);
        let (lines, judge) = (Lines::new(&q, Inputs::Exact, F32, None).unwrap(), Judge::new(q, Inputs::Exact, F32, None).unwrap());
        let mut count = 0;
        for (i, a) in all.iter().enumerate().filter(|(i, _)| i % 503 != 0) {
            count += (lines.compare(i, a, masked, false).unwrap().says == Agrees) as u32;
        }
        let compared = seconds();
        for (i, a) in all.iter().enumerate().filter(|(i, _)| i % 503 != 0) {
            count += (judge.says(i, a, masked, false) == Some(Agrees)) as u32;
        }
        println!("{part:?}: answers {answered:.1} s, check {:.1} s, compare {:.1} s, checked again {:.1} s", checked - answered, compared - checked, seconds() - compared);
        assert_eq!(count, 2 * (50_257 - 100));
        assert!(cfg!(debug_assertions) || seconds() < 12.0, "{}", seconds());
    }
}
