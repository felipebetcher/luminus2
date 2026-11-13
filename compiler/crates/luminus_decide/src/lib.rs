//! The search that decides a hole: a problem of decided arithmetic in,
//! a certificate or a counterexample out (`language/proofs.md`, Decided
//! arithmetic). It reads no term: the kernel reads the goal and its
//! hypotheses into the problem, and checks the certificate.

mod bounded;
mod products;
mod search;
mod simplex;

pub use search::{Answer, cut, decide};
