//! The source into terms: each block of a file checked_block by running the
//! rules with unknowns, and admitted by what that check kept.

// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]
// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub(crate) mod arrays;
pub(crate) mod call;
pub(crate) mod casts;
pub(crate) mod cells;
pub(crate) mod constructors;
pub(crate) mod decide;
pub(crate) mod definition;
pub(crate) mod ends;
pub(crate) mod environment;
pub(crate) mod expected_types;
pub(crate) mod expression;
pub(crate) mod front;
pub(crate) mod functions;
pub(crate) mod labels;
pub(crate) mod layer;
pub(crate) mod literals;
pub(crate) mod local;
pub(crate) mod logs_declared;
pub(crate) mod loop_heads;
pub(crate) mod loops;
pub(crate) mod measure;
pub(crate) mod meetings;
pub(crate) mod operators;
pub(crate) mod paths;
pub(crate) mod places;
pub(crate) mod records;
pub(crate) mod refreezing;
pub(crate) mod root_module;
pub(crate) mod rows;
pub(crate) mod servers;
pub(crate) mod signatures;
pub(crate) mod some;
pub(crate) mod starts;
pub(crate) mod statements;
pub(crate) mod steps;
pub(crate) mod tags;
pub(crate) mod tuples;
pub(crate) mod waits;
pub(crate) mod writes;

pub use definition::check_block;
pub use luminus_checker_report::printer::dump_core;
pub use root_module::MAIN;
pub use starts::is_start;
