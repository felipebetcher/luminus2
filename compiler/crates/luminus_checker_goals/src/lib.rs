//! What a decider of the search for proofs is given and answers: the
//! goal and its door back up to the driver (`DriverAbove`), the answer
//! and the messages a failure makes late, what the search keeps over the
//! block and its view, and what a decider reads of cases, lemmas and the
//! questions in work. Every decider names this crate and no driver.
//!
//! tidy(costless): the modules of a crate of the checker
//!
//! tidy(scope ends): the checker, whose every walk ends

#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod answer;
pub mod case_readers;
mod conditions_kept;
pub mod decisions;
pub mod goal;
pub mod hypotheses_read;
pub mod in_work;
pub mod lemmas;
mod proofs_kept;
pub mod said;
pub mod view;
