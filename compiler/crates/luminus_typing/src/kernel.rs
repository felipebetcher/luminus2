//! The kernel of typing: what every rule reads and makes. A typed term and
//! its makers (`typed.rs`), the layer and what it keeps (`layer.rs`,
//! `memos.rs`), the open entries (`entries.rs`), the scope of a sequence
//! (`scope.rs`), what every rule asks of a type (`types.rs`), the steps a
//! driver advances (`steps/`), a value written back as a term
//! (`readback/`), what may not end (`termination/`), the parts of evidence
//! a rule asks (`asked.rs`) and what a search asks of a `match`
//! (`search.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub mod asked;
pub mod entries;
pub mod layer;
pub mod memos;
pub mod readback;
pub mod scope;
pub mod search;
pub mod steps;
pub mod termination;
pub mod typed;
pub mod types;
