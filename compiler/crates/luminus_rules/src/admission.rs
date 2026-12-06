//! Admission: one check, the block in work and the rules run over it
//! (`check.rs`); what a statement and a block owe where they end, and
//! the judgment of a block from the check that wrote it (`ends.rs`); and
//! the blocks of a run that stood (`admitted.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod admitted;
pub(crate) mod check;
pub(crate) mod ends;
