//! The decided theories of the search for proofs: arithmetic, decided
//! equality, the rules with a condition and the facts of tokens, each a
//! decider over the goals (`luminus_checker_goals`).
//!
//! tidy(costless): the modules of a crate of the checker
//!
//! tidy(scope ends): the checker, whose every walk ends

#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod conditional;
pub mod decided;
pub mod equality;
pub(crate) mod held;
pub(crate) mod token_facts;
