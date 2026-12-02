//! The checker's state over one block: the `Checker` and its scope,
//! the unknowns, the logs, the frames around the walk, what an answer
//! kept, the index of what the path used, and the lookups of names, roles
//! and instances.

// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]
// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod attributes;
pub mod checker;
pub mod context;
pub mod dependents;
pub mod kept;
pub mod layer;
pub mod logs;
pub mod main_of_build;
pub mod operations;
pub mod path_index;
pub mod resolve;
pub mod roles;
pub mod setting;
pub mod termination;
pub mod unknowns;
