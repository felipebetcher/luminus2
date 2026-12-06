//! A call: the rule of a call over the entries of the source
//! (`call.rs`), the entries of a call read against the binders of its
//! callee (`entries.rs`), and a call the checker writes (`written.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod call;
pub(crate) mod entries;
pub(crate) mod written;
