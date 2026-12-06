//! Operators and what is read as one: each operator, sugar for a name of
//! the library (`operation.rs`), a comparison (`comparisons.rs`), an
//! operator that waits on the type of an operand (`waiting.rs`) and a
//! call of the function of an operation (`called.rs`); literals
//! (`literals.rs`); and `decide(P)` (`decide.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod called;
pub(crate) mod comparisons;
pub(crate) mod decide;
pub(crate) mod literals;
pub(crate) mod operation;
pub(crate) mod waiting;
