//! The walk over the source: the layer it holds over the block
//! (`layer.rs`), and a step whose walk waits on an unknown, kept and
//! taken up (`steps.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod layer;
pub(crate) mod steps;
