//! The search for proofs: the driver of the deciders and its table, the
//! deciders that ask the driver straight (cases, contradiction, one
//! constructor) and the report of a goal not proved. The goals, the
//! decided theories and the propositions are crates below it.
//!
//! tidy(costless): the modules of a crate of the checker
//!
//! tidy(scope ends): the checker, whose every walk ends

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_rules_conversion`, `weak_head.rs`).
// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod cases;
pub(crate) mod contradiction;
pub mod driver;
pub(crate) mod one_constructor;
pub mod report;
pub mod table;
