//! The search for proofs: the deciders and their driver, decided
//! arithmetic and equality, the judgments, `Valid`, cases, contents, the
//! rules with a condition, the facts of tokens, and the decision the
//! table gives for the head of a goal.

// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]
// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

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
