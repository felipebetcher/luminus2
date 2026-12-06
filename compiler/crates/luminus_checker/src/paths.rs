//! Paths: where a path ends (`path_end.rs`), and a label, the code after
//! a part that jumps out of itself (`labels.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod labels;
pub(crate) mod path_end;
