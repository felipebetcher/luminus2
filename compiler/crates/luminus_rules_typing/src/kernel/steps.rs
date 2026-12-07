//! The steps a rule hands its driver: the attempt a step was made in
//! (`in_attempt.rs`), a step that waits on a comparison and how a rule goes
//! on (`waiting.rs`), the comparisons a check owes (`owed.rs`), a rule
//! whose premises are parts (`parts.rs`), and the brackets, the one way the
//! rules run code of whoever drives them (`brackets.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub mod brackets;
pub mod in_attempt;
pub mod owed;
pub mod parts;
pub mod waiting;
