//! The readers and askers of the rules: unification and the questions
//! that go on from what conversion left blocked, the readers of a value
//! by its shape and where a step stands, addresses, views, the table of
//! instances, a member of the library by its role, the drivers of binders
//! and of a function, and what a request for a token reads.

// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]
// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod actions;
pub mod addresses;
pub mod crossing;
pub mod function_drivers;
pub mod heads;
pub mod instances;
pub mod layer;
pub mod library;
pub mod log_entries;
pub mod operands;
pub mod parts;
pub mod shapes;
pub mod token_requests;
pub mod unify;
pub mod views;
pub mod woken;
