//! riftmaths: an exact integer and rational maths engine that explains itself. Everything is a table: values in an arena, one trace row per
//! school-method micro-op, one calls row per tool call, tools as rows of a static table. Arithmetic is exact
//! integer and rational arithmetic, with no hash-map iteration. Floating point is used only at the edges (see the
//! README's Limits), and threads only in the tool server.
//!
//! Pipeline per problem: generate -> compute with a trace -> check
//! independently -> render the explanation from the trace -> hash the trace.

// An unimported constant in a `match` binds as a catch-all; these lints make that an
// error (this kind of bug was found in the units module).
#![deny(unreachable_patterns, non_snake_case, bindings_with_variant_name)]

pub mod calc;
pub mod check;
pub mod cutplan;
pub mod engine;
pub mod expr;
pub mod gate;
pub mod gen;
pub mod identity;
pub mod json;
pub mod matrix;
pub mod numeric;
pub mod poly;
pub mod q128;
pub mod render;
pub mod run;
pub mod sha256;
pub mod stop;
pub mod tool;
pub mod tools;
pub mod trace;
pub mod units;
pub mod value;
