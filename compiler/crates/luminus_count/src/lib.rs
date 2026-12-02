//! The count of uses: the log of events the rules write, its one replay and
//! the analyses the replay calls (uses, what is closed, what runs, the atomic
//! region, captures, copies compiled), looks, and the view of the log that
//! writes nothing.
//!
//! The third layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): it holds the layer of conversion beneath (`layer.rs`,
//! `Counting`), and knows nothing of typing, of a `Typed` or of a
//! statement.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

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
