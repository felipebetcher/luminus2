//! The search for proofs: the deciders and their driver, decided
//! arithmetic and equality, the judgments, `Valid`, cases, contents, the
//! rules with a condition, the facts of tokens, and the decision the
//! table gives for the head of a goal.

pub mod cases;
pub(crate) mod conditional;
pub(crate) mod contents;
pub(crate) mod decided;
pub mod deciders;
pub mod decisions;
pub(crate) mod disjunction;
pub(crate) mod equality;
pub(crate) mod held;
pub(crate) mod judgment;
pub mod layer;
pub(crate) mod token_facts;
pub mod valid;
