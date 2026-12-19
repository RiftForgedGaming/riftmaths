//! The trace: an append-only step table, canonical text serialisation, trace ID =
//! SHA-256 of those bytes; nested calls are CALL steps under their parent.

use riftmaths::engine::{call, DEFAULT_LIMITS};
use riftmaths::tools::*;
use riftmaths::trace::*;
use riftmaths::value::*;

fn traced(op: u16, a: &str, b: &str) -> (Arena, Trace, Calls) {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_text(&mut ar, a).unwrap();
    let y = push_text(&mut ar, b).unwrap();
    call(op, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS);
    (ar, tr, cl)
}

#[test]
fn trace_id_is_stable_and_input_sensitive() {
    let (a1, t1, c1) = traced(OP_MUL, "123456789", "-987654321");
    let (a2, t2, c2) = traced(OP_MUL, "123456789", "-987654321");
    assert_eq!(serialise(&a1, &t1, &c1), serialise(&a2, &t2, &c2));
    assert_eq!(trace_id(&a1, &t1, &c1), trace_id(&a2, &t2, &c2));
    let (a3, t3, c3) = traced(OP_MUL, "123456789", "-987654322");
    assert_ne!(trace_id(&a1, &t1, &c1), trace_id(&a3, &t3, &c3));
}

#[test]
fn serialisation_is_canonical_text() {
    let (a, t, c) = traced(OP_ADD, "5", "-7");
    let text = String::from_utf8(serialise(&a, &t, &c)).unwrap();
    assert!(text.starts_with("riftmaths trace v1\nvalues "), "{text}");
    assert!(text.ends_with('\n'));
    assert!(!text.contains('\r'));
    assert!(text.contains("\nv 1 int -7\n"), "{text}");
    assert!(text.contains(&format!("\nsteps {}\n", t.kind.len())));
    assert!(text.contains("\ncalls 1\n"));
}

#[test]
fn top_call_covers_every_step_and_nested_calls_sit_under_it() {
    let (_, t, c) = traced(OP_MUL, "-12", "45");
    assert_eq!(c.opcode, vec![OP_MUL]);
    assert_eq!((c.first_step[0], c.step_count[0]), (0, t.kind.len() as u32));
    assert_eq!((t.kind[0], t.parent[0]), (K_CALL, NO_PARENT));
    let nested: Vec<usize> = (1..t.kind.len()).filter(|&i| t.kind[i] == K_CALL).collect();
    assert_eq!(nested.len(), 1, "one partial-row ADD");
    assert_eq!(t.ins[nested[0]][0], OP_ADD as u32);
    assert_eq!(t.parent[nested[0]], 0);
    for i in 1..t.kind.len() {
        assert!(t.parent[i] < i as u32, "parents come first");
    }
}

#[test]
fn second_call_appends_to_the_same_tables() {
    let mut ar = arena_new();
    let mut tr = trace_new();
    let mut cl = calls_new();
    let x = push_i128(&mut ar, 6);
    let y = push_i128(&mut ar, 4);
    let c0 = call(OP_ADD, [x, y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS);
    let c1 = call(OP_MUL, [cl.result[c0 as usize], y, NO_VALUE], &mut ar, &mut tr, &mut cl, &DEFAULT_LIMITS);
    assert_eq!((c0, c1), (0, 1));
    assert_eq!(cl.first_step[1], cl.step_count[0]);
    assert_eq!(cl.first_step[1] + cl.step_count[1], tr.kind.len() as u32);
    assert_eq!(to_i128(&ar, cl.result[1]), Some(40));
}
