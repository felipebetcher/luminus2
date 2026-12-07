//! The readers and askers of the rules: unification and the questions
//! that go on from what conversion left blocked, the readers of a value
//! by its shape and where a step stands, addresses, views, the table of
//! instances, a member of the library by its role, the drivers of binders
//! and of a function, and what a request for a token reads.
//!
//! tidy(costless): the modules of a crate of the checker
//!
//! tidy(scope ends): the checker, whose every walk ends

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_rules_conversion`, `weak_head.rs`).
// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod actions;
pub mod addresses;
pub mod crossing;
pub mod function_drivers;
pub mod heads;
pub mod instances;
pub mod library;
pub mod log_entries;
pub mod operands;
pub mod parts;
pub mod shapes;
pub mod token_requests;
pub mod unify;
pub mod view;
pub mod views;
pub mod woken;
