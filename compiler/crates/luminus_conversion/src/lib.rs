//! Weak head, conversion and what it leaves blocked, the rules of computation
//! in force, the steps a comparison opens (equations, casts, rows of `Equal`,
//! layout, rep, floats), the reading of numbers, and what conversion asks of
//! a type (the walk, the class, what can be built, the judgments, levels).
//! It is one knot: each of these calls weak head or conversion back.
//!
//! The second layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): it holds the layer of work beneath (`layer.rs`,
//! `Converting`), and knows nothing of the count, of typing or of a
//! statement.
//!
//! tidy(costless): the modules of the crate

pub mod arithmetic;
pub mod comparison;
pub mod for_rules;
pub mod layer;
pub mod layout;
pub mod layout_node;
pub mod memos;
pub mod reduction;
pub mod rep;
pub mod sites;
pub mod types;

// The paths other crates name a module by.
pub use arithmetic::{numbers, reading};
pub use comparison::{convert, level, undecided, unify, values_of};
pub use reduction::rules_of_computation as computation;
pub use reduction::{addresses, checked, weak_head};
pub use types::{built, class, constructors, goals, judgment, known, mentions, telescope, walk};

pub(crate) use luminus_values::{answers, enumerations, evaluate, reads, value};
