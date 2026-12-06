//! Memory: an operand, a primary and the path after it (`operand.rs`), a
//! path of the source as one place (`place.rs`), a local with an address (`cells.rs`), a record as its fields (`records.rs`), a
//! write that starts a constructor (`starts.rs`), and an array
//! (`arrays.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod arrays;
pub(crate) mod cells;
pub(crate) mod operand;
pub(crate) mod place;
pub(crate) mod records;
pub(crate) mod starts;
