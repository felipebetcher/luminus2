//! What the checker says: a refusal blamed, a term printed as the source
//! writes it, the classes and the count of uses, and what stops a
//! copy.

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_conversion`, `weak_head.rs`).
#![allow(deprecated)]
// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod blame;
pub mod copies;
pub mod printer;
pub mod usage;
pub mod written;
