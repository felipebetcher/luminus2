//! Evaluation: from a term and an environment to a value.
//!
//! Normalization by evaluation with no substitution, glued (Kovács,
//! smalltt, `README.md` and `src/Evaluation.hs`): a mention of a definition
//! is not opened. It is a neutral value whose head is the definition, small
//! and the same wherever it is mentioned, and the value with the head
//! opened is computed when first asked and kept in the neutral's cell. An
//! elimination of such a neutral is a neutral again, so a comparison can
//! try the two as written before it opens either.
//!
//! The state of a check (`state.rs`); what the program says, read for
//! evaluation (`program.rs`); the machine (`machine.rs`), with its
//! sequences (`sequences.rs`); eliminations (`eliminate.rs`); and
//! opening and waiting (`opening.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub mod eliminate;
pub mod machine;
pub mod opening;
pub mod program;
pub mod sequences;
pub mod state;

pub use luminus_terms::Arm;

pub use crate::nodes::ConstructorShape;
pub use machine::*;
pub use program::*;
pub use state::*;
