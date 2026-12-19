//! `math_numeric`, the tool.

use riftmaths::gen::splitmix64;
use riftmaths::sha256::sha256_hex;
use riftmaths::tool::*;

/// A question, from its fields as JSON.
fn ask(fields: &str) -> Reply {
    let (_, ask) = read_line(format!("{{\"tool\":\"math_numeric\",{fields}}}").as_bytes());
    ask.map_or_else(|e| refused(&e), |ask| answer(&ask))
}

#[track_caller]
fn shows(r: &Reply, fields: &[(&str, &str)]) {
    for (name, want) in fields {
        let got = r.get(name).unwrap_or_default();
        assert!(got.starts_with(want) && (!want.is_empty() || got.is_empty()), "{name}: {got:?}, not {want:?}\n{}", r.lines());
    }
}

const PROVED: (&str, &str) = ("verdict", "proved");

#[test]
fn every_function() {
    for (fields, want) in [
        (r#""fn":"exp","x":1,"inputs":"exact""#, [("quantity", "value"), ("decimal", "2.7182818284590452353"), ("lower", "2.718281828459045235360287"), ("read", "exp, x: 1 (exact)")]),
        (r#""fn":"log","x":"2","inputs":"exact""#, [("decimal", "0.69314718055994530941"), ("match", ""), ("ulps", ""), ("other", "")]),
        (r#""fn":"log2","x":"1/8","inputs":"exact""#, [("exact", "true"), ("answer", "-3"), ("decimal", "-3"), ("lower", "")]),
        (r#""fn":"sqrt","x":"f32:40000000""#, [("decimal", "1.4142135623730950488"), ("read", "sqrt, x: f32:40000000 (raw bits)"), ("match", ""), ("other", "")]),
        (r#""fn":"softmax","logits":"2 1 0","class":0,"inputs":"exact""#, [("decimal", "0.66524095577482"), ("other", "1-p"), ("other_decimal", "0.33475904422"), ("read", "softmax, class 0, logits: 2 1 0 (exact)")]),
        (r#""fn":"softmax","logits":"[2, 1, 0]","class":0,"quantity":"1-p","inputs":"exact""#, [("quantity", "1-p"), ("decimal", "0.33475904422"), ("other", "p"), ("other_decimal", "0.6652")]),
        (r#""fn":"log_softmax","logits":"0 0","class":1,"inputs":"exact""#, [("quantity", "log p"), ("decimal", "-0.69314718055994530941"), ("other", ""), ("exact", "false")]),
        (r#""fn":"cross_entropy","logits":"0 0","target":1,"inputs":"exact""#, [("quantity", "nats"), ("decimal", "0.6931"), ("other", "bits"), ("other_answer", "1")]),
        (r#""fn":"gradient","logits":"0 0 0 0","target":1,"class":1,"inputs":"exact""#, [("answer", "-3/4"), ("decimal", "-0.75"), ("read", "gradient, target 1, class 1"), ("exact", "true")]),
        (r#""fn":"bits_per_word","losses":"1 3","inputs":"exact""#, [("quantity", "bits"), ("decimal", "2.88539008177"), ("read", "bits_per_word, 2 words, losses: 1 3"), ("exact", "false")]),
        (r#""fn":"bits_per_word","probabilities":"0.5 0.25","words":1,"inputs":"exact""#, [("answer", "3"), ("exact", "true"), ("lower", ""), ("decimal", "3")]),
        (r#""fn":"bits_per_word","losses":"1 inf","inputs":"exact""#, [("answer", "infinity, because word 2 has"), ("exact", "true"), ("lower", ""), ("decimal", "")]),
        (r#""fn":"log_softmax","logits":"1 -inf","class":1,"inputs":"exact""#, [("answer", "-infinity, because class 1 has"), ("exact", "true"), ("lower", ""), ("decimal", "")]),
    ] {
        let r = ask(fields);
        shows(&r, &want);
        shows(&r, &[PROVED, ("ok", "true"), ("proved", "true")]);
    }
}

/// A worked example, and other programs' numbers.
#[test]
fn comparisons() {
    for (fields, want) in [
        (r#""id":1,"fn":"cross_entropy","logits":"2 1 0","inputs":"exact","target":0,"got":"0.4076","got_as":"rounded","format":"f32""#, "agrees"),
        (r#""fn":"cross_entropy","logits":"2 1 0","inputs":"exact","target":0,"got":"0.5880","got_as":"rounded","format":"f32","quantity":"bits""#, "agrees"),
        (r#""fn":"cross_entropy","logits":"2 1 0","inputs":"exact","target":0,"got":"0.5880","got_as":"rounded","format":"f32""#, "disagrees"),
        (r#""fn":"softmax","logits":"2 1 0","inputs":"f32","full":true,"class":0,"got":"0.6652409434318542","got_as":"f32","format":"f32""#, "agrees"),
        (r#""fn":"exp","x":"f32:3f800000","got":"f32:402df854","format":"f32""#, "agrees"),
        (r#""fn":"exp","x":"f32:3f800000","got":"f32:402df884","format":"f32""#, "disagrees"),
        (r#""fn":"exp","x":"f32:3f800000","got":"f32:402df884","format":"f32","ulps":100"#, "agrees"),
        (r#""fn":"exp","x":"f32:3f800000","got":"nan","format":"f32""#, "disagrees"),
        (r#""fn":"bits_per_word","losses":"1 inf","inputs":"exact","got":"inf","format":"f32""#, "agrees"),
        (r#""fn":"bits_per_word","losses":"1 inf","inputs":"exact","got":"9.5","got_as":"exact","format":"f32""#, "disagrees"),
        (r#""fn":"softmax","logits":"0 20","inputs":"exact","class":0,"got":"0.0000","got_as":"rounded","format":"f32""#, "cannot tell"),
    ] {
        shows(&ask(fields), &[("match", want), PROVED]);
    }
}

/// A number computed in one type and saved in a narrower one is judged in the narrower one.
#[test]
fn saved_in_a_narrower_type() {
    let p = r#""fn":"softmax","logits":"1 0","inputs":"exact""#;
    for (got, want) in [
        (r#""class":0,"got":"f32:3f3b26a8","format":"f64""#, "agrees"),
        (r#""class":0,"got":"0.7310585975646973","got_as":"f32","format":"f64""#, "agrees"),
        (r#""class":0,"got":"f16:39d9","format":"f32""#, "agrees"),
        (r#""class":0,"got":"f16:39d9","format":"f64""#, "agrees"),
        (r#""class":0,"got":"bf16:3f3b","format":"f32""#, "agrees"),
        (r#""got":"f32:3f3b26a83e89b2b1","format":"f64""#, "agrees"),
        // wrong in the narrower type too, or not narrower
        (r#""class":0,"got":"f32:3f3b2aa8","format":"f64""#, "disagrees"),
        (r#""class":0,"got":"0.7310585975646973","got_as":"f64","format":"f64""#, "disagrees"),
        (r#""class":0,"got":"f64:3fe764d55bb17cc6","format":"f32""#, "agrees"),
    ] {
        let r = ask(&format!("{p},{got}"));
        shows(&r, &[("match", want), PROVED]);
        assert_eq!(r.get("read").unwrap().contains("saved as"), want == "agrees" && !got.contains("f64:") || got.contains("2aa8"), "{}", r.lines());
    }
    // f16 and bf16 each hold numbers the other cannot
    for got in [r#""class":0,"got":"f16:39d9","format":"bf16""#, r#""class":0,"got":"bf16:3f3b","format":"f16""#, r#""got":"f32:3f3b26a8 f16:344d","format":"f32""#] {
        assert!(ask(&format!("{p},{got}")).get("error").is_some(), "{got}");
    }
}

#[test]
fn a_whole_softmax() {
    let z = r#""logits":"2 1 0","inputs":"exact","format":"f32""#;
    let r = ask(&format!(r#""fn":"softmax",{z},"got":"0.66524096 0.24472847 0.09003057","got_as":"f32""#));
    shows(&r, &[("agrees", "3"), ("disagrees", "0"), ("cannot_tell", "0"), ("match", "agrees"), ("read", "softmax, every class, logits: 2 1 0 (exact); got: 0.66524096 0.24472847 0.09003057 (f32), computed in f32"), PROVED]);
    let r = ask(&format!(r#""fn":"softmax",{z},"got":"0.66524096 0.25472847 0.09003057","got_as":"f32""#));
    shows(&r, &[("agrees", "2"), ("disagrees", "1"), ("worst_class", "1"), ("worst_got", "0.25472847"), ("decimal", "0.2447284710"), ("match", "disagrees"), PROVED]);
    let r = ask(&format!(r#""fn":"log_softmax",{z},"got":"-0.4076 nan -2.4076","got_as":"rounded""#));
    shows(&r, &[("agrees", "2"), ("disagrees", "1"), ("worst_class", "1"), ("match", "disagrees"), ("ulps", ""), PROVED]);
    let r = ask(&format!(r#""fn":"gradient","target":0,{z},"got":"-0.3348 0.2447 0.0900","got_as":"rounded""#));
    shows(&r, &[("agrees", "3"), PROVED]);
    // one printed line, as a long list
    let list = (0..400).map(|i| format!("0.{i:03}")).collect::<Vec<_>>().join(" ");
    let r = ask(&format!(r#""fn":"softmax","class":3,"inputs":"exact","logits":"{list}""#));
    shows(&r, &[("read", &format!("softmax, class 3, logits: 400 numbers, 0.000 to 0.399 (exact), sha256 {}", sha256_hex(list.as_bytes()))), PROVED]);
}

/// A decimal given as a float is the nearest one, and raw bits joined together are the same question.
#[test]
fn floats() {
    let a = ask(r#""fn":"softmax","class":0,"logits":"0.10000000149011612 0.30000001192092896","inputs":"f32""#);
    let b = ask(r#""fn":"softmax","class":0,"logits":"f32:3dcccccd3e99999a""#);
    let c = ask(r#""fn":"softmax","class":0,"logits":"0.1 0.3","inputs":"f32","full":true"#);
    let d = ask(r#""fn":"softmax","class":0,"logits":"0.1 0.3","inputs":"exact""#);
    assert!(a.get("lower").is_some() && a.get("lower") == b.get("lower") && a.get("lower") == c.get("lower") && a.get("lower") != d.get("lower"));
    // float32's largest number has 39 digits, and a masked class is often given it
    let r = ask(r#""fn":"softmax","class":1,"logits":"f32:00000000ff7fffff""#);
    shows(&r, &[("lower", "0"), PROVED]);
    let r = ask(r#""fn":"softmax","class":1,"logits":"0.0 -3.4028234663852886e+38","inputs":"f32""#);
    shows(&r, &[("lower", "0"), PROVED]);
}

#[test]
fn refusals() {
    let z = r#""fn":"softmax","logits":"2.1 0.3""#;
    for (fields, why) in [
        (String::from(r#""x":1"#), "\"fn\" is missing"),
        (String::from(r#""fn":"tanh","x":1"#), "unknown fn"),
        (String::from(r#""fn":"exp","inputs":"exact""#), "\"x\" is missing"),
        (String::from(r#""fn":"exp","x":1"#), "\"inputs\" must say"),
        (String::from(r#""fn":"exp","x":"1 2","inputs":"exact""#), "2 numbers"),
        (String::from(r#""fn":"exp","x":1,"inputs":"exact","class":1"#), "no field \"class\""),
        (String::from(r#""fn":"exp","x":"1","inputs":"f32""#), "\"full\":true"),
        (String::from(r#""fn":"exp","x":"3.14159","inputs":"f32""#), "6 digits"),
        (String::from(r#""fn":"sqrt","x":"1e-9223372036854775808","inputs":"exact""#), "a power of ten is at most"),
        (String::from(r#""fn":"exp","x":["1"],"inputs":"exact""#), "one text"),
        (String::from(r#""fn":"exp","x":"f32:3f80","inputs":"exact""#), "8 hex digits"),
        (String::from(r#""fn":"exp","x":"f32:3f800000","inputs":"f32""#), "need no"),
        (String::from(r#""fn":"exp","x":"f32:7fc00000""#), "finite"),
        (String::from(r#""fn":"exp","x":"1","inputs":"exact","ulps":1"#), "belongs to"),
        (String::from(r#""fn":"exp","x":"1","inputs":"exact","got":"2.7""#), "got_as"),
        (String::from(r#""fn":"exp","x":"1","inputs":"exact","got":"2.7","got_as":"rounded""#), "format"),
        (format!(r#"{z},"inputs":"exact""#), "\"class\" is missing"),
        (format!(r#"{z},"inputs":"f64","class":0"#), "5 decimals"),
        (format!(r#"{z},"inputs":"f32","full":"yes","class":0"#), "true or false"),
        (format!(r#"{z},"inputs":"exact","class":2"#), "classes"),
        (format!(r#"{z},"inputs":"exact","class":-1"#), "whole number"),
        (format!(r#"{z},"inputs":"exact","class":0,"quantity":"nats""#), "p and 1-p"),
        (format!(r#"{z},"inputs":"exact","got":"0.8581","got_as":"rounded","format":"f32""#), "1 numbers for 2 classes"),
        (String::from(r#""fn":"softmax","logits":"1,000 2","class":0,"inputs":"exact""#), "not a number"),
        (String::from(r#""fn":"gradient","logits":"1 2","target":5,"class":0,"inputs":"exact""#), "2 classes"),
        (String::from(r#""fn":"bits_per_word","losses":"","inputs":"exact""#), "no numbers"),
        (String::from(r#""fn":"bits_per_word","losses":"1","probabilities":"1","inputs":"exact""#), "no field"),
    ] {
        let r = ask(&fields);
        assert!(r.get("ok").unwrap() == "false" && r.get("error").unwrap().contains(why), "{fields}\n{}", r.lines());
    }
    // a long line is for this tool only
    let long = " ".repeat(MAX_LINE);
    assert!(read_line(format!(r#"{{"tool":"math_eval","expr":"1"{long}}}"#).as_bytes()).1.is_err_and(|e| e.contains("64 KB")));
    assert!(read_line(format!(r#"{{"tool":"math_numeric"{long}}}"#).as_bytes()).1.is_ok());
}

/// Any fields at all get one reply, and nothing panics.
#[test]
fn garbage_gets_a_reply() {
    let mut s = 1;
    let names = ["fn", "x", "logits", "class", "target", "losses", "probabilities", "words", "inputs", "full", "got", "got_as", "got_full", "format", "ulps", "quantity"];
    let values = [
        "exp", "log", "softmax", "log_softmax", "cross_entropy", "gradient", "bits_per_word", "1", "0", "-1", "2.1 0.3", "-inf", "inf", "nan", "f32:3f800000", "f32:ff8000007f800000", "f64:3ff0000000000000", "exact", "rounded", "f32",
        "f64", "f16", "bf16", "true", "1e400", "1e-400", "1e99999999999999999999", "0.12345678", "1/3", "", "[", "é", "bf16:7f80", "0.5 0.5", "p", "bits", "99999999999999999999",
    ];
    let mut answered = 0;
    for _ in 0..60_000 {
        let mut pick = |n: usize| splitmix64(&mut s) as usize % n;
        let function = values[pick(7)];
        let mut fields = format!(r#""fn":"{function}""#);
        let likely: &[&str] = match function {
            "exp" | "log" => &["x", "inputs"],
            "bits_per_word" => &["losses", "inputs", "words"],
            "softmax" | "log_softmax" => &["logits", "inputs", "class"],
            _ => &["logits", "inputs", "target", "class"],
        };
        for name in likely.iter().copied().chain((pick(3) == 0).then(|| names[pick(16)])) {
            let v = match name {
                "inputs" if pick(4) > 0 => "exact",
                "class" | "target" if pick(4) > 0 => "0",
                _ => values[pick(values.len())],
            };
            fields += &format!(r#","{name}":"{v}""#);
        }
        if pick(2) == 0 {
            fields += &format!(r#","got":"{}","format":"f32","got_as":"{}""#, values[pick(values.len())], ["exact", "rounded", "f32"][pick(3)]);
        }
        let r = ask(&fields);
        answered += (r.get("ok").unwrap() == "true") as u32;
        assert!(r.get("verdict").is_none_or(|v| v == "proved") && !r.get("error").is_some_and(|e| e.contains("disagree;") || e.contains("report")), "{fields}\n{}", r.lines());
    }
    assert!(answered > 2_500, "{answered}");
}

/// The largest questions through the program, which stops at 20 s. Run with `--release -- --ignored --nocapture`.
#[test]
#[ignore]
fn the_slowest_questions() {
    let mut s = 2;
    let mut list = |n: usize, spread: f32| (0..n).map(|_| (splitmix64(&mut s) as f32 / u64::MAX as f32 - 0.5) * spread).collect::<Vec<f32>>();
    let bits = |z: &[f32]| format!("f32:{}", z.iter().map(|x| format!("{:08x}", x.to_bits())).collect::<String>());
    let printed = |z: &[f32]| z.iter().map(|x| format!("{x:.4} ")).collect::<String>();
    let z = list(50_257, 20.0);
    let total: f64 = z.iter().map(|&z| (z as f64).exp()).sum();
    let p: Vec<f32> = z.iter().map(|&z| ((z as f64).exp() / total) as f32).collect();
    let log_p: Vec<f32> = z.iter().map(|&z| (z as f64 - total.ln()) as f32).collect();
    let few = list(10_000, 20.0);
    let q: Vec<f32> = few.iter().map(|_| 1e-4).collect();
    let large = list(65_536, 20.0);
    let losses = list(262_144, 20.0).iter().map(|x| x.abs()).collect::<Vec<f32>>();
    for (name, fields) in [
        ("every probability", format!(r#""fn":"softmax","logits":"{}","got":"{}","format":"f32""#, bits(&z), bits(&p))),
        ("every log p", format!(r#""fn":"log_softmax","logits":"{}","got":"{}","format":"f32""#, bits(&z), bits(&log_p))),
        ("every probability, 10,000 printed logits", format!(r#""fn":"softmax","logits":"{}","inputs":"rounded","got":"{}","format":"f32""#, printed(&few), bits(&q))),
        ("every log p, 10,000 printed logits", format!(r#""fn":"log_softmax","logits":"{}","inputs":"rounded","got":"{}","format":"f32""#, printed(&few), bits(&q))),
        ("a loss", format!(r#""fn":"cross_entropy","logits":"{}","target":7"#, bits(&large))),
        ("a loss, printed logits", format!(r#""fn":"cross_entropy","logits":"{}","inputs":"rounded","target":7"#, printed(&large))),
        ("bits per word", format!(r#""fn":"bits_per_word","losses":"{}""#, bits(&losses))),
    ] {
        let clock = std::time::Instant::now();
        let r = ask(&fields);
        println!("{name}: {:.1} s, {} KB\n{}", clock.elapsed().as_secs_f32(), fields.len() / 1_000, r.lines());
    }
}

/// A question past the 20 s limit stops at once, so the next one is answered: 65,536 logits whose rounding is enormous, and 65,536 of every size.
#[test]
fn a_slow_question_does_not_hold_up_the_next() {
    use std::io::{Read, Write};
    use std::process::{Command, Stdio};
    let mut s = 3;
    let mut finite = || loop {
        let b = splitmix64(&mut s);
        if f64::from_bits(b).is_finite() {
            return format!("{b:016x}");
        }
    };
    let (z, got) = ((0..65_536).map(|_| finite()).collect::<String>(), (0..65_536).map(|_| finite()).collect::<String>());
    let zeros = "0 ".repeat(65_536);
    for slow in [
        format!(r#""logits":"{}","inputs":"rounded","got":"{zeros}","got_as":"exact","format":"f64""#, "1e5 ".repeat(65_536)),
        format!(r#""logits":"f64:{z}","got":"f64:{got}","format":"f64""#),
    ] {
        let mut tool = Command::new(env!("CARGO_BIN_EXE_math_tool_server")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        let mut input = tool.stdin.take().unwrap();
        let clock = std::time::Instant::now();
        write!(input, "{{\"id\":1,\"tool\":\"math_numeric\",\"fn\":\"softmax\",{slow}}}\n{{\"id\":2,\"tool\":\"math_eval\",\"expr\":\"1+1\"}}\n").unwrap();
        drop(input);
        while tool.try_wait().unwrap().is_none() && clock.elapsed().as_secs() < 40 {
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        let seconds = clock.elapsed().as_secs_f32();
        let _ = tool.kill();
        let mut out = String::new();
        tool.stdout.take().unwrap().read_to_string(&mut out).unwrap();
        println!("{seconds} s\n{}", out.chars().take(600).collect::<String>());
        assert!(out.lines().count() == 2 && out.contains(r#""id":2,"ok":true"#) && seconds < 25.0, "{seconds} s");
    }
}

/// A vocabulary with all but 100 classes masked, in each way programs do it. Run with `--release -- --ignored --nocapture`.
#[test]
#[ignore]
fn masked_vocabularies() {
    let mut s = 4;
    for (name, f64s, mask) in [("-1e9", false, -1e9), ("-1e4", false, -1e4), ("the lowest f32", false, f32::MIN as f64), ("-inf", false, f64::NEG_INFINITY), ("the lowest f64", true, f64::MIN), ("-1e9 added on", true, 0.0)] {
        let z: Vec<f64> = (0..50_257)
            .map(|i| {
                let x = splitmix64(&mut s) as f64 / u64::MAX as f64 * 20.0;
                if i % 503 == 0 { x } else if mask == 0.0 { x - 1e9 } else { mask }
            })
            .collect();
        let total: f64 = z.iter().map(|z| z.exp()).sum();
        let hex = |x: f64| if f64s { format!("{:016x}", x.to_bits()) } else { format!("{:08x}", (x as f32).to_bits()) };
        let kind = if f64s { "f64" } else { "f32" };
        for (function, got) in [("softmax", z.iter().map(|z| hex(z.exp() / total)).collect::<String>()), ("log_softmax", z.iter().map(|z| hex(z - total.ln())).collect())] {
            let logits: String = z.iter().map(|&z| hex(z)).collect();
            let clock = std::time::Instant::now();
            let r = ask(&format!(r#""fn":"{function}","logits":"{kind}:{logits}","got":"{kind}:{got}","format":"{kind}""#));
            println!("{name}, {function}: {:.1} s, {:?}, agrees {:?}, cannot tell {:?}", clock.elapsed().as_secs_f32(), r.get("verdict").or(r.get("error")), r.get("agrees"), r.get("cannot_tell"));
        }
    }
}
