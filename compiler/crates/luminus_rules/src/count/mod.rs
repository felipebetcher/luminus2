//! The count of uses: the log of events the rules write, its one replay and
//! the analyses the replay calls (uses, what is closed, what runs, the atomic
//! region, captures, copies compiled), looks, and the view of the log that
//! writes nothing.

pub(crate) mod action;
pub(crate) mod constant;
pub(crate) mod entries;
pub(crate) mod frames;
pub(crate) mod layer;
pub(crate) mod log;
pub(crate) mod logged;
pub(crate) mod looks;
pub(crate) mod matching;
pub(crate) mod memos;
pub(crate) mod records;
pub(crate) mod replay;
