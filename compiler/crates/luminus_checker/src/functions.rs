//! A function and a lambda (`function.rs`), the binders of a function
//! type as the source writes them (`signatures.rs`), and the environment
//! of a lambda (`environment.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod environment;
pub(crate) mod function;
pub(crate) mod signatures;
