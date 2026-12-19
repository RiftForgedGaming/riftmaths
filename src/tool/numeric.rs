//! `math_numeric`: guaranteed exp, log, sqrt and softmax numbers, and how close a program's numbers are.

use super::*;
use crate::numeric::{answer_all, nearest, shared, Answer, Comparison, Format, Function, Given, Inputs, Lines, Match, Part, Question, FORMATS};
use crate::sha256::sha256_hex;

/// A list this long is shown as its length, its ends and its SHA-256.
const SHOWN: usize = 12;

/// Numbers as sent, and as asked of the engine.
struct Numbers {
    sent: Vec<String>,
    asked: Vec<String>,
    inputs: Inputs,
    kind: String,
}

impl Numbers {
    fn read(&self) -> String {
        let n = self.sent.len();
        let list = self.sent.join(" ");
        if n <= SHOWN {
            return format!("{list} ({})", self.kind);
        }
        format!("{n} numbers, {} to {} ({}), sha256 {}", self.sent[0], self.sent[n - 1], self.kind, sha256_hex(list.as_bytes()))
    }
}

fn special(t: &str) -> bool {
    matches!(t.trim_start_matches('-').to_ascii_lowercase().as_str(), "inf" | "infinity" | "nan")
}

/// The numbers in a text: `2.1 0.3`, `[2.1, 0.3]`, or raw bits such as `f32:400666663e99999a`.
fn split(text: &str) -> R<Vec<String>> {
    let t = text.trim();
    let t = t.strip_prefix('[').and_then(|t| t.strip_suffix(']')).unwrap_or(t);
    let mut out = Vec::new();
    for word in t.split_whitespace() {
        let word = word.strip_suffix(',').unwrap_or(word);
        let Some((name, hex)) = word.split_once(':') else {
            out.push(word.to_string());
            continue;
        };
        let width = match name {
            "f16" | "bf16" => 4,
            "f32" => 8,
            "f64" => 16,
            _ => return no(format!("unknown kind of raw bits {name:?}; there are f16, bf16, f32 and f64")),
        };
        if hex.is_empty() || hex.len() % width != 0 || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
            return no(format!("{name}: takes {width} hex digits for each number, the most significant first"));
        }
        out.extend((0..hex.len()).step_by(width).map(|i| format!("{name}:{}", &hex[i..i + width])));
    }
    if out.is_empty() { no("there are no numbers") } else { Ok(out) }
}

/// `names`: the fields that say what the numbers are, and that they are written in full. `alone`: one number, not a list.
fn numbers(text: &str, kind: Option<&str>, full: Option<&str>, names: [&str; 2], alone: bool) -> R<Numbers> {
    let sent = split(text)?;
    if alone && sent.len() != 1 {
        return no(format!("there are {} numbers where one belongs", sent.len()));
    }
    let full = match full {
        None | Some("false") => false,
        Some("true") => true,
        _ => return no(format!("the field {:?} is true or false", names[1])),
    };
    let written: Vec<&String> = sent.iter().filter(|t| !t.contains(':') && !special(t)).collect();
    if written.is_empty() && kind.is_none_or(|k| k == "exact") {
        let kind = if sent.iter().any(|t| t.contains(':')) { "raw bits" } else { "exact" };
        return Ok(Numbers { asked: sent.clone(), sent, inputs: Inputs::Exact, kind: kind.into() });
    }
    let reply = |asked, inputs| Ok(Numbers { asked, sent: sent.clone(), inputs, kind: kind.unwrap_or("").into() });
    let f = match kind {
        None => return no(format!("the field {:?} must say what the numbers are: rounded (printed), f32 or f64 (in full, from .tolist(), .item() or repr), or exact", names[0])),
        Some(_) if written.is_empty() => return no(format!("raw bits need no {:?}", names[0])),
        Some("exact") => return reply(sent.clone(), Inputs::Exact),
        Some("rounded") => return reply(sent.clone(), Inputs::Rounded),
        Some("f32") => Format::F32,
        Some("f64") => Format::F64,
        Some(k) => return no(format!("unknown {:?} {k:?}; there are rounded, f32, f64 and exact", names[0])),
    };
    let short = |t: &&String| {
        let m = t.split(['e', 'E']).next().unwrap_or("");
        if alone {
            m.chars().filter(char::is_ascii_digit).skip_while(|&c| c == '0').count() <= 6
        } else {
            m.split_once('.').map_or(0, |m| m.1.len()) <= 5
        }
    };
    if !full && written.iter().all(short) {
        let few = if alone { "6 digits" } else { "5 decimals" };
        return no(format!("with {few} or fewer, this looks rounded: use \"{}\":\"rounded\", or add \"{}\":true if it is written in full", names[0], names[1]));
    }
    let float = |t: &String| {
        if t.contains(':') || special(t) {
            return Ok(t.clone());
        }
        let x = nearest(f, t).map_err(|e| format!("{t}: {e}"))?;
        if check_nearest(t, f, &x) { Ok(x) } else { no("a decimal was not converted correctly; please report this question") }
    };
    reply(sent.iter().map(float).collect::<R<Vec<String>>>()?, Inputs::Exact)
}

/// `exact`, `answer`, `lower`, `upper` and `decimal`, for the number asked for and the other one that belongs to it.
const FIELDS: [[&str; 5]; 2] = [["exact", "answer", "lower", "upper", "decimal"], ["other_exact", "other_answer", "other_lower", "other_upper", "other_decimal"]];

fn with_answer(reply: Reply, a: &Answer, q: &Question, names: [&'static str; 5]) -> Reply {
    let reply = reply.bare(names[0], !matches!(a, Answer::Within(_)));
    match a {
        Answer::Exact(t) => {
            let reply = reply.text(names[1], t);
            if let Some((d, _)) = decimal(t) { reply.text(names[4], d) } else { reply }
        }
        Answer::Infinite(i) => {
            let of = if let Question::Class(..) = q { format!("class {i}") } else { format!("word {}", i + 1) };
            let sign = if let Question::Class(Part::LogP, ..) = q { "-" } else { "" };
            reply.text(names[1], format!("{sign}infinity, because {of} has probability 0"))
        }
        Answer::Within(b) => {
            let reply = reply.text(names[2], &b.shown[0]).text(names[3], &b.shown[1]);
            if let Some(d) = shared(&b.shown) { reply.text(names[4], d) } else { reply }
        }
    }
}

fn with_match(reply: Reply, c: &Comparison) -> Reply {
    let says = match c.says {
        Match::Agrees => "agrees",
        Match::Disagrees => "disagrees",
        Match::CannotTell => "cannot tell",
    };
    let mut reply = reply.text("match", says);
    if let Some([a, b]) = &c.ulps {
        reply = reply.text("ulps", if a == b { a.clone() } else { format!("{a} to {b}") });
    }
    if c.why.is_empty() { reply } else { reply.text("why", c.why) }
}

/// The type to judge `got` in: the one it was computed in, or a narrower one it was saved in, which its raw bits name.
fn narrower(got: &Numbers, computed: &'static str) -> R<&'static str> {
    let bits = |name: &str| FORMATS.iter().position(|f| f.0 == name).map(|i| i.max(1)).unwrap_or(0);
    let mut saved = got.asked.iter().filter_map(|t| t.split_once(':')).filter_map(|(name, _)| FORMATS.iter().find(|f| f.0 == name)).map(|f| f.0);
    let Some(first) = saved.next() else { return Ok(computed) };
    if saved.any(|name| name != first) {
        return no("the numbers in \"got\" have different float types: compare each type on its own");
    }
    if first != computed && bits(first) == bits(computed) {
        return no(format!("a number computed in {computed} and saved as {first} cannot be judged: give it as {computed}"));
    }
    Ok(if bits(first) < bits(computed) { first } else { computed })
}

/// `"fn":"expr"`: an expression with `exp`, `log`, `log2` and `sqrt` in it, as exact numbers or two ends. The engine's answer carries a certificate
/// of one entry for each call, and `proved` is set only when the checker works the whole expression out again from it and agrees. A `got` is judged
/// only with the caller's own `ulps`, since an expression has no usual rounding. It has two routes, as a single function has: the engine's `Lines` and the
/// checker's `Judge`, both in every-value mode, on the proved ends. `match` is shown only beside `proved: true`, and only when the two routes agree.
fn expr(fields: &[(String, String)]) -> R<Reply> {
    use crate::numeric::calls as engine;
    let get = |name: &str| fields.iter().find(|f| f.0 == name).map(|f| f.1.as_str());
    let compared = ["got_as", "got_full", "format", "ulps"];
    for (f, _) in fields {
        let f = f.as_str();
        if compared.contains(&f) && get("got").is_none() {
            return no(format!("the field {f:?} belongs to \"got\", a number to compare"));
        }
        if !(["fn", "expr", "inputs", "got"].contains(&f) || compared.contains(&f)) {
            return no(format!("expr has no field {f:?}"));
        }
    }
    if let Some(i) = get("inputs").filter(|i| *i != "exact") {
        return no(format!("an expression takes exact numbers only, so {i:?} is not accepted: leave out \"inputs\" or write \"exact\""));
    }
    let typed = get("expr").ok_or_else(|| String::from("the field \"expr\" is missing"))?;
    let text = rewrite_with(typed, true)?;
    let tree = engine::parse(&text)?;
    if tree.calls() == 0 {
        return no("this expression has no exp, log, log2 or sqrt in it: math_eval and math_compare take it as it is");
    }
    let mut read = format!("expr: {}", tree.show());
    let mut compare = None;
    if let Some(got) = get("got") {
        let Some(u) = get("ulps") else {
            return no("an expression has no usual rounding to judge a number by: give \"ulps\", the units in the last place you allow");
        };
        let got = numbers(got, get("got_as"), get("got_full"), ["got_as", "got_full"], true)?;
        let Some(&(kind, _)) = FORMATS.iter().find(|f| Some(f.0) == get("format")) else {
            return no("the field \"format\" must be the float type the program computed in: f16, bf16, f32 or f64");
        };
        let saved = narrower(&got, kind)?;
        read += &format!("; got: {}, computed in {kind}", got.read());
        if saved != kind {
            read += &format!(" and saved as {saved}");
        }
        read += &format!(", {u} ulps allowed");
        compare = FORMATS.iter().find(|f| f.0 == saved).map(|f| (got, f.1));
    }
    // stands for "a value" in the lines of a comparison, which do not depend on it once `ulps` is given
    let q = Question::Of(Function::Exp, "0");
    match engine::solve(&tree) {
        Ok(s) => {
            let v = check_expr_calls(&text, &read, &s.answer, &s.certificate);
            let mut reply = with_answer(Reply::new(true).text("read", &read).text("quantity", "value"), &s.answer, &q, FIELDS[0]);
            if let Some((got, f)) = &compare {
                let rounded = got.inputs == Inputs::Rounded;
                let c = Lines::new(&q, Inputs::Exact, *f, get("ulps"))?.all_of_it().compare(0, &s.answer, &got.asked[0], rounded).map_err(|e| format!("got: {e}"))?;
                // a verdict on `got` is shown only beside a proved answer, and only when the checker's own route (`Judge`, in every-value mode) gives the same
                if v == V_PASS {
                    let second = Judge::new(q, Inputs::Exact, *f, get("ulps")).and_then(|j| j.all_of_it().says(0, &s.answer, &got.asked[0], rounded));
                    reply = if second == Some(c.says) {
                        with_match(reply, &c)
                    } else {
                        reply.text("match", "cannot tell").text("why", "the engine and the checker judge this number differently, so no verdict is given")
                    };
                }
            }
            Ok(judged(reply, v))
        }
        Err(f) => Ok(match f.why {
            engine::Why::Cannot(why) => Reply::new(true).text("read", read).bare("proved", false).text("verdict", "cannot tell").text("why", why),
            engine::Why::Limit(why) => judged(Reply::new(false).text("read", read).text("error", why), V_ERROR_UNCHECKED),
            engine::Why::Error(code, why) => {
                let v = check_expr_calls_error(&text, &read, code, &f.certificate);
                judged(Reply::new(false).text("read", read).text("error", why), v)
            }
        }),
    }
}

pub(super) fn numeric(fields: &[(String, String)]) -> R<Reply> {
    let get = |name: &str| fields.iter().find(|f| f.0 == name).map(|f| f.1.as_str());
    let need = |name: &str| get(name).ok_or_else(|| format!("the field {name:?} is missing"));
    let count = |name: &str| need(name)?.parse::<usize>().map_err(|_| format!("the field {name:?} is a whole number, 0 or more"));
    let name = need("fn")?;
    if name == "expr" {
        return expr(fields);
    }
    let (source, own): (&str, &[&str]) = match name {
        "exp" | "log" | "log2" | "sqrt" => ("x", &[]),
        "softmax" => ("logits", &["class", "quantity"]),
        "log_softmax" => ("logits", &["class"]),
        "cross_entropy" => ("logits", &["target", "quantity"]),
        "gradient" => ("logits", &["target", "class"]),
        "bits_per_word" => (if get("losses").is_some() { "losses" } else { "probabilities" }, &["words"]),
        f => return no(format!("unknown fn {f:?}; there are exp, log, log2, sqrt, expr, softmax, log_softmax, cross_entropy, gradient and bits_per_word")),
    };
    let compared = ["got_as", "got_full", "format", "ulps"];
    for (f, _) in fields {
        let f = f.as_str();
        if compared.contains(&f) && get("got").is_none() {
            return no(format!("the field {f:?} belongs to \"got\", a number to compare"));
        }
        if !(["fn", source, "inputs", "full", "got"].contains(&f) || own.contains(&f) || compared.contains(&f)) {
            return no(format!("{name} has no field {f:?}"));
        }
    }
    let given = numbers(need(source)?, get("inputs"), get("full"), ["inputs", "full"], source == "x")?;
    let z: Vec<&str> = given.asked.iter().map(String::as_str).collect();
    let whole = get("got").is_some() && get("class").is_none() && matches!(name, "softmax" | "log_softmax" | "gradient");

    // the question, and what else is shown with it
    let mut label = String::new();
    let class = if whole || source != "logits" { 0 } else { count(if name == "cross_entropy" { "target" } else { "class" })? };
    let pair = |names: [&'static str; 2], parts: [Part; 2]| {
        let k = match get("quantity") {
            None => 0,
            Some(q) => names.iter().position(|n| *n == q).ok_or_else(|| format!("the quantities of {name} are {} and {}", names[0], names[1]))?,
        };
        Ok::<_, String>(vec![(names[k], Question::Class(parts[k], &z, class)), (names[1 - k], Question::Class(parts[1 - k], &z, class))])
    };
    let questions = match name {
        "softmax" => pair(["p", "1-p"], [Part::P, Part::Rest])?,
        "cross_entropy" => pair(["nats", "bits"], [Part::Loss, Part::LossBits])?,
        "log_softmax" => vec![("log p", Question::Class(Part::LogP, &z, class))],
        "gradient" => {
            let t = count("target")?;
            if t >= z.len() {
                return no(format!("there are {} classes, counted from 0", z.len()));
            }
            label = format!(", target {t}");
            vec![("gradient", Question::Class(Part::Gradient(t), &z, class))]
        }
        "bits_per_word" => {
            let words = if get("words").is_some() { count("words")? } else { z.len() };
            label = format!(", {words} words");
            vec![("bits", Question::BitsPerWord(if source == "losses" { Given::Losses } else { Given::Probabilities }, &z, words as u64))]
        }
        f => vec![("value", Question::Of(match f { "exp" => Function::Exp, "log" => Function::Log, "log2" => Function::Log2, _ => Function::Sqrt }, z[0]))],
    };
    if whole {
        label += ", every class";
    } else if source == "logits" {
        label += &format!(", class {class}");
    }
    let q = questions[0].1;
    let mut read = format!("{name}{label}, {source}: {}", given.read());

    let mut compare = None;
    if let Some(got) = get("got") {
        let got = numbers(got, get("got_as"), get("got_full"), ["got_as", "got_full"], !whole)?;
        let Some(&(kind, _)) = FORMATS.iter().find(|f| Some(f.0) == get("format")) else {
            return no("the field \"format\" must be the float type the program computed in: f16, bf16, f32 or f64");
        };
        if whole && got.sent.len() != z.len() {
            return no(format!("\"got\" has {} numbers for {} classes: give one for each, or add \"class\"", got.sent.len(), z.len()));
        }
        let saved = narrower(&got, kind)?;
        read += &format!("; got: {}, computed in {kind}", got.read());
        if saved != kind {
            read += &format!(" and saved as {saved}");
        }
        if let Some(u) = get("ulps") {
            read += &format!(", {u} ulps allowed");
        }
        compare = FORMATS.iter().find(|f| f.0 == saved).map(|f| (got, f.1));
    }

    if let (true, Some((got, f))) = (whole, &compare) {
        let Question::Class(part, ..) = q else { return no("not a softmax") };
        let all = answer_all(part, &z, given.inputs)?;
        let mut v = check_all(part, &z, given.inputs, &all);
        let lines = Lines::new(&q, given.inputs, *f, get("ulps"))?;
        let judge = Judge::new(q, given.inputs, *f, get("ulps"));
        let mut counts = [0usize; 3];
        let mut worst: Option<(usize, Comparison)> = None;
        let mut seen = std::collections::BTreeMap::new();
        for (i, (a, g)) in all.iter().zip(&got.asked).enumerate() {
            let rounded = got.inputs == Inputs::Rounded && !special(g);
            // a masked class is like the one before it: the same logit, answer and number
            if part != Part::Gradient(i) {
                if let Some((says, j)) = seen.get(&(z[i], g.as_str())) {
                    if all[*j] == *a {
                        counts[*says as usize] += 1;
                        continue;
                    }
                }
            }
            let c = lines.compare(i, a, g, rounded).map_err(|e| format!("got, class {i}: {e}"))?;
            if judge.as_ref().and_then(|j| j.says(i, a, g, rounded)) != Some(c.says) {
                v = V_WRONG;
            }
            counts[c.says as usize] += 1;
            if part != Part::Gradient(i) {
                seen.insert((z[i], g.as_str()), (c.says, i));
            }
            if worst.as_ref().is_none_or(|w| c.worse_than(&w.1)) {
                worst = Some((i, c));
            }
        }
        let Some((i, c)) = worst else { return no("there are no classes") };
        let reply = Reply::new(true).text("read", read).text("quantity", questions[0].0).bare("agrees", counts[Match::Agrees as usize]);
        let reply = reply.bare("disagrees", counts[Match::Disagrees as usize]).bare("cannot_tell", counts[Match::CannotTell as usize]);
        let reply = with_answer(reply.bare("worst_class", i).text("worst_got", &got.sent[i]), &all[i], &q, FIELDS[0]);
        return Ok(judged(with_match(reply, &c), v));
    }

    let mut reply = Reply::new(true).text("read", read);
    let mut v = V_PASS;
    for (k, (what, q)) in questions.iter().enumerate() {
        let a = crate::numeric::answer(q, given.inputs)?;
        v = weaker(v, check_numeric(q, given.inputs, &a));
        reply = with_answer(reply.text(["quantity", "other"][k], *what), &a, q, FIELDS[k]);
        if let (0, Some((got, f))) = (k, &compare) {
            let (g, rounded) = (&got.asked[0], got.inputs == Inputs::Rounded);
            let c = Lines::new(q, given.inputs, *f, get("ulps"))?.compare(class, &a, g, rounded).map_err(|e| format!("got: {e}"))?;
            if Judge::new(*q, given.inputs, *f, get("ulps")).and_then(|j| j.says(class, &a, g, rounded)) != Some(c.says) {
                v = V_WRONG;
            }
            reply = with_match(reply, &c);
        }
    }
    Ok(judged(reply, v))
}
