//! The block in work and what every rule shares, the lowest layer of the
//! rules: the writer of the block with its unknowns (`builder.rs`), its
//! open entries (`entries.rs`), the rows and the rules of computation in
//! force (`stated.rs`, `rules_in_force.rs`), what a rule answers and
//! refuses and the limits of a check (`run.rs`), the check of a
//! certificate (`certificate.rs`),
//! and the check at this layer, which every layer above holds beneath
//! its own (`layer.rs`).

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod builder;
pub mod certificate;
pub mod entries;
pub mod for_rules;
pub mod layer;
pub mod rules_in_force;
pub mod run;
pub mod stated;

pub(crate) use luminus_values::{evaluate, value};
