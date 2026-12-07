//! The search for proofs: the deciders and their driver, decided
//! arithmetic and equality, the judgments, `Valid`, cases, contents, the
//! rules with a condition, the facts of tokens, and the decision the
//! table gives for the head of a goal.
//!
//! tidy(costless): the modules of a crate of the checker
//!
//! tidy(scope ends): the checker, whose every walk ends

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_conversion`, `weak_head.rs`).
// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod answer;
pub mod case_readers;
pub mod cases;
pub(crate) mod conditional;
pub(crate) mod contents;
pub(crate) mod contradiction;
pub(crate) mod decided;
pub mod decisions;
pub(crate) mod disjunction;
pub mod driver;
pub(crate) mod equality;
pub(crate) mod goal;
pub(crate) mod held;
pub(crate) mod in_work;
pub(crate) mod judgment;
pub(crate) mod lemmas;
pub(crate) mod one_constructor;
pub mod report;
pub(crate) mod said;
pub mod table;
pub(crate) mod token_facts;
pub mod valid;
pub mod view;
