//! The derivative generator and gate.

use riftmaths::gate::calc::run;

/// A small run has no fault, and its ID never changes: the same in debug and release builds.
#[test]
fn a_small_run_is_pinned() {
    let r = run(1, 4, &mut |p, fault| assert_eq!(fault, None, "{p:?}"));
    assert_eq!(r.run_id, "ce1f38cad5edfec75eb0ef6a66883eaaed9a0c9e75edd590292b64122d9c1ba2");
}

/// Development runs (seeds 1 to 99), set with `GATE_SEED` and `GATE_EACH`.
#[test]
#[ignore]
fn develop() {
    let set = |name: &str, or: u32| std::env::var(name).map_or(or, |v| v.parse().unwrap());
    let (seed, each) = (set("GATE_SEED", 2), set("GATE_EACH", 64));
    assert!((1..=99).contains(&seed), "development seeds are 1 to 99: this test prints problems");
    let (mut shown, start) = (0, std::time::Instant::now());
    let mut last = start;
    let mut times = Vec::new();
    let r = run(seed as u64, each, &mut |p, fault| {
        times.push(last.elapsed().as_millis());
        last = std::time::Instant::now();
        if fault.is_some() && shown < 12 {
            shown += 1;
            println!("{fault:?} {p:?}");
        }
    });
    for t in times.chunks_mut(each as usize) {
        t.sort();
        println!("ms: median {}, 90% {}, most {}", t[t.len() / 2], t[t.len() * 9 / 10], t[t.len() - 1]);
    }
    println!("{}\n{}\n{:?}", r.text(), r.failures().join("\n"), start.elapsed());
}
