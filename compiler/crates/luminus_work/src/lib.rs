//! The block in work and what every rule shares, the lowest layer of the
//! rules: the writer of the block with its unknowns (`builder.rs`), its
//! open entries (`entries.rs`), the rows and the rules of computation in
//! force (`stated.rs`, `rules_in_force.rs`), what a rule answers and
//! refuses and the limits of a check (`run.rs`), a map a checkpoint takes
//! back (`trailed.rs`), the check of a certificate (`certificate.rs`),
//! and the check at this layer, which every layer above holds beneath
//! its own (`layer.rs`).

pub mod builder;
pub mod certificate;
pub mod entries;
pub mod for_rules;
pub mod layer;
pub mod rules_in_force;
pub mod run;
pub mod stated;
pub mod trailed;

pub(crate) use luminus_values::{evaluate, value};
