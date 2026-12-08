//! The source into terms: each block of a file checked_block by running the
//! rules with unknowns, and admitted by what that check kept.
//!
//! tidy(costless): the modules of the crate and what it exports
//!
//! tidy(scope ends): the checker, whose every walk ends

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_rules_conversion`, `weak_head.rs`).
// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub(crate) mod blocks;
pub(crate) mod calls;
pub(crate) mod construction;
pub(crate) mod definitions;
pub(crate) mod dispatch;
pub(crate) mod front;
pub(crate) mod functions;
pub(crate) mod loops;
pub(crate) mod meetings;
pub(crate) mod names;
pub(crate) mod operators;
pub(crate) mod paths;
pub(crate) mod patterns;
pub(crate) mod places;
pub(crate) mod statement_end;
pub(crate) mod termination;
pub(crate) mod walk;
pub(crate) mod writes;

pub use definitions::block::check_block;
pub use definitions::build::{Built, check_build};
pub use definitions::root_module::MAIN;
pub use luminus_checker_report::printer::dump_core;
pub use places::starts::is_start;
