//! A `loop`, a function in a body that calls itself, and the jumps to
//! them (`join_point.rs`), and the decision of the parts of a loop's head
//! (`loop_heads.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod join_point;
pub(crate) mod loop_heads;
