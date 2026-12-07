//! The kernel of typing: what every rule reads and makes. A typed term and
//! its makers (`typed.rs`), the layer and what it keeps (`layer.rs`,
//! `memos.rs`), the open entries (`entries.rs`), the scope of a sequence
//! (`scope.rs`), what is read of the parts of work alone (`reads.rs`),
//! what every rule asks of a type (`types.rs`), the steps a
//! driver advances (`steps/`), a value written back as a term
//! (`readback/`), what may not end (`termination/`), the parts of evidence
//! a rule asks (`asked.rs`) and what a search asks of a `match`
//! (`search.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod asked;
pub mod entries;
pub mod layer;
mod memos;
pub(crate) mod readback;
pub mod reads;
pub mod scope;
pub mod search;
pub(crate) mod steps;
pub mod termination;
pub mod typed;
pub mod types;
