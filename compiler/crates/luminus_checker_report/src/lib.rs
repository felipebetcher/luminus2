//! What the checker says: a refusal blamed, a term printed as the source
//! writes it, the classes and the count of uses, and what stops a
//! copy.

// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]
// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod blame;
pub mod copies;
pub mod printer;
pub mod usage;
pub mod written;
