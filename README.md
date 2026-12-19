# riftmaths

An exact integer and rational maths engine. It works out expressions, polynomials, matrices, eigenvalues,
real roots and length units exactly. Each calculation writes one trace row per school-method operation, and
each answer is checked by a separate checker that works the answer out again by a different method. Answers are
computed in exact integer and rational arithmetic. The crate has no dependencies.

## What is in this release

- The exact engine: integers, rationals, polynomials, matrices, eigenvalues, real roots and expressions.
- A checker, which works each answer out again by another method. It has its own big integers, its own arithmetic and
  its own verdicts. It shares with the engine the data types and constants: the arena, trace and tool tables
  (`value`, `trace`, `tools`), the time-limit flag (`stop`), the matrix constants, the guaranteed-number question and answer types and the interval
  type `Range` (`numeric`), the call-table types `Diff` and `Entry`, and `PolyRun`. It also uses the engine's readers
  for derivative questions (`calc::notation::read` and `calc::letter_name`).
- Length units and a cut-plan calculation.
- A seeded problem generator and a gate that tests the engine on those problems.
- `math_tool_server`: a JSON-lines tool. One question per line on standard input, one reply per line. Each request
  runs on a worker thread, with a timeout.
- `math_engine`: a command-line runner for the generator, the engine and the checker. With `--ids` it writes a file
  of problem identifiers.

## Building and testing

```
cargo build --release
cargo test
```

## Example

```
echo '{"id":1,"tool":"math_eval","expr":"1/3 + 1/6"}' | cargo run --release --bin math_tool_server
```

A reply says whether the answer is proved. Read `proved` as the checker's verdict, not as a claim of the engine.

## Results

Measured on 2026-12-18 on one Windows 11 laptop with Rust 1.91.1, before the first release:

- `cargo test`: 622 passed, 0 failed, 38 ignored by default (long runs).
- 12,300 generated problems gave the same output as the private version this release was cut from. The engine refused 2 of
  them, in both versions.
- 200 tool-server requests gave the same replies from both versions, byte for byte.

These runs show that the release behaves like its source. They are not a proof of the engine. No other system or Rust version
has been tried.

## Limits

- An answer is exact only where the engine finishes within its stated caps. Past a cap it refuses; it does not guess.
- Where `exp`, `log` and `sqrt` have no exact value, the numeric tool gives two-sided bounds.
- Floating-point numbers are read as input formats and compared against exact bounds. The generator uses a
  floating-point square root to propose a root of a small number, which the code then checks exactly. The checker
  uses floating point only to label sample points in its messages.
- This is not a learning system. Nothing in it learns from data or keeps state between calls.
- The library does no network I/O. The tool server reads standard input and writes standard output. `math_engine`
  writes a file only when `--ids` is given.

## Licence

Apache License, Version 2.0. See `LICENSE` and `NOTICE`. Contributions follow `CONTRIBUTING.md`.
