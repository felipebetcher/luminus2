//! The count of uses: the log of events the rules write, its one replay and
//! the analyses the replay calls (uses, what is closed, what runs, the atomic
//! region, captures, copies compiled), looks, and the view of the log that
//! writes nothing.
//!
//! The third layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): it holds the layer of conversion beneath (`layer.rs`,
//! `Counting`), and knows nothing of typing, of a `Typed` or of a
//! statement.

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_conversion`, `weak_head.rs`).
#![allow(deprecated)]

pub mod action;
pub mod constant;
pub mod entries;
pub mod for_rules;
pub mod frames;
pub mod here;
pub mod layer;
pub mod log;
pub mod logged;
pub mod looks;
pub mod matching;
pub mod memos;
pub mod records;
pub mod replay;

pub(crate) use luminus_values::{evaluate, value};
