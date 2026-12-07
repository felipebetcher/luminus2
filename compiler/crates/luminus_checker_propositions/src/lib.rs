//! The deciders of the propositions about values and memory: the
//! contents of a value, `Valid`, the judgments and the disjunctions,
//! over the goals and the decided theories.
//!
//! tidy(costless): the modules of a crate of the checker
//!
//! tidy(scope ends): the checker, whose every walk ends

#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod contents;
pub mod disjunction;
pub mod judgment;
pub mod valid;
