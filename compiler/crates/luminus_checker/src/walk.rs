//! The walk over the source: its entries, `infer` and `check_against`
//! (`entries.rs`), the root it holds over the block (`root.rs`), and a
//! step whose walk waits on an unknown, kept and taken up (`steps.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod entries;
pub(crate) mod root;
pub(crate) mod steps;
