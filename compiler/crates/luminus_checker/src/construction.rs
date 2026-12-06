//! What builds a value of a type: a constructor applied to its fields
//! (`constructors.rs`), a tuple type and a tuple (`tuples.rs`), and some
//! value of a type (`some.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod constructors;
pub(crate) mod some;
pub(crate) mod tuples;
