//! The search that decides a hole: a problem of decided arithmetic in,
//! a certificate or a counterexample out (`language/proofs.md`, Decided
//! arithmetic). It reads no term: the rules read the goal and its
//! hypotheses into the problem, and checks the certificate. And the
//! congruence closure of decided equality, over nodes the checker
//! interns, with the explanation a proof is written from (`closure.rs`).

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

mod bounded;
pub mod closure;
mod products;
mod search;
mod simplex;

pub use search::{Answer, cut, decide};
