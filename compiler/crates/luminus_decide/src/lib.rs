//! The search that decides a hole: a problem of decided arithmetic in,
//! a certificate or a counterexample out (`language/proofs.md`, Decided
//! arithmetic). It reads no term: the rules read the goal and its
//! hypotheses into the problem, and checks the certificate. And the
//! congruence closure of decided equality, over nodes the checker
//! interns, with the explanation a proof is written from (`closure.rs`).
//!
//! tidy(costless): the modules of the crate
//!
//! tidy(scope ends): a solver the rules and the checker run, whose every walk ends

mod bounded;
pub mod closure;
mod cuts;
mod products;
mod search;
mod simplex;

pub use search::{Answer, decide};
