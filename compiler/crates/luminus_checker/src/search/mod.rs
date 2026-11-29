//! The search for proofs: the deciders and their driver, decided
//! arithmetic and equality, the judgments, `Valid`, cases, contents, the
//! rules with a condition, the facts of tokens, and the decision the
//! table gives for the head of a goal. A module here calls only modules
//! of its folder and of the folders below it (`compiler/architecture.md`,
//! The checker).

pub(crate) mod cases;
pub(crate) mod conditional;
pub(crate) mod contents;
pub(crate) mod decided;
pub(crate) mod deciders;
pub(crate) mod decisions;
pub(crate) mod disjunction;
pub(crate) mod equality;
pub(crate) mod judgment;
pub(crate) mod layer;
pub(crate) mod token_facts;
pub(crate) mod valid;
