//! Where paths meet: the tokens the ends of a block, of a `match` and
//! the exits of a loop leave (`language/syntax.md`, Where paths meet;
//! `match`, Tokens). A block is a meeting of one path, so a token a
//! block gives back, by a call, a read through a cell or a binding,
//! leaves it as the tokens of a branch leave a `match`.
//!
//! The parts: a meeting begun and each end met (`meeting.rs`), what
//! crosses and the logs of what crosses (`crossing.rs`), what opens
//! (`opened.rs`), the meeting decided (`decision.rs`), and decided before
//! its ends (`decided_early.rs`), and a part read back over the variable a
//! `match` is on (`read_back.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod crossing;
pub(crate) mod decided_early;
pub(crate) mod decision;
pub(crate) mod meeting;
pub(crate) mod opened;
pub(crate) mod read_back;
