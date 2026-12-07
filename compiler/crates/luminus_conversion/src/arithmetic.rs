//! Arithmetic: the one reader of numbers and propositions, which
//! conversion runs to compare two numbers by their linear forms and
//! decided arithmetic runs to read a hole into a problem; the key that
//! two atoms which convert share; the layers of a number; and what a
//! type is to a number written at it.
//!
//! Cost: none here; each module states the cost of its reading.

mod atom_keys;
mod depth;
mod fractions;
pub mod held_reading;
pub(crate) mod number_layers;
pub mod numbers;
mod polynomials;
pub mod propositions;
mod quotients;
pub mod reader;
mod stated_laws;

// What the rules above run of these modules (`crate::rules_only`).
pub use number_layers::NumberLayersForRules;
pub use polynomials::PolynomialsForRules;
pub use propositions::PropositionsForRules;
pub use stated_laws::StatedLawsForRules;
