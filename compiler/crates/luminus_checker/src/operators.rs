//! Operators and what is read as one: each operator, sugar for a name of
//! the library (`operation.rs`); literals (`literals.rs`); and
//! `decide(P)` (`decide.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod decide;
pub(crate) mod literals;
pub(crate) mod operation;
