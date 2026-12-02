//! Values and their evaluation: what can be said of a term without a
//! rule of typing.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod answers;
pub mod collect;
pub mod enumerations;
pub mod evaluate;
pub mod floats;
pub mod holds;
pub mod levels;
pub mod limits;
pub mod numbers;
pub mod reads;
pub mod shape;
pub mod value;
