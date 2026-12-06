//! A value written back as a term: the reading of a value one level deep
//! (`shape.rs`), quote (`quote.rs`), and what a rule writes back beside its
//! node (`writes.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub mod quote;
pub mod shape;
pub mod writes;
