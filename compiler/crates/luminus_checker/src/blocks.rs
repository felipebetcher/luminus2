//! A block of a body (`block.rs`), its statements (`statement.rs`) and
//! the binding of a statement's value (`binding.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod binding;
pub(crate) mod block;
pub(crate) mod statement;
