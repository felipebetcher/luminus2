//! The block in work and what every rule shares, the lowest layer of the
//! rules: the writer of the block with its unknowns (`builder.rs`), its
//! open entries (`entries.rs`), the rows and the rules of computation in
//! force (`stated.rs`, `rules_in_force.rs`), what a rule answers and
//! refuses and the limits of a check (`run.rs`), the check of a
//! certificate (`certificate.rs`),
//! the check at this layer, which every layer above holds beneath
//! its own (`layer.rs`), and what it keeps beside the writer, the machine
//! and the entries (`kept.rs`).
//!
//! tidy(costless): the modules of a layer of the rules
//!
//! tidy(scope ends): the rules, whose every walk ends

pub mod builder;
pub mod certificate;
pub mod entries;
pub mod kept;
pub mod layer;
pub mod rules_in_force;
pub mod run;
pub mod stated;

pub(crate) use luminus_values::{evaluate, value};
