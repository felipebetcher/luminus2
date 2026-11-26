//! The search that decides a hole: a problem of decided arithmetic in,
//! a certificate or a counterexample out (`language/proofs.md`, Decided
//! arithmetic). It reads no term: the checker reads the goal and its
//! hypotheses into the problem, and checks the certificate. And the
//! congruence closure of decided equality, over nodes the elaborator
//! interns, with the explanation a proof is written from (`closure.rs`).

mod bounded;
pub mod closure;
mod products;
mod search;
mod simplex;

pub use products::broken;
pub use search::{Answer, cut, decide};
