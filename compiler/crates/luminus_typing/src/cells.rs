//! Memory cells (`language/memory.md`): a record in a cell, its frame
//! (`frame.rs`), the cell of each field and the address of a field
//! (`fields.rs`), what an access is made of (`access.rs`), the cut of an
//! access and its mend (`cut_and_mend.rs`), lists and arrays
//! (`lists_and_arrays.rs`), views of a cell of a some-type (`views.rs`),
//! the cut by field through an instance of `Divisible` (`divided.rs`),
//! the value in a cell read for its tag (`tags.rs`), and the families a
//! cut reads through a known instance (`known.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub mod access;
pub mod cut_and_mend;
pub mod divided;
pub mod fields;
pub mod frame;
pub mod known;
pub mod lists_and_arrays;
pub mod tags;
pub mod views;
