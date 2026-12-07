//! Values and their evaluation: what can be said of a term without a
//! rule of typing.
//!
//! tidy(costless): the modules of the crate and what it exports
//! tidy(scope decides type_of_waiting): the values beneath the rules, where what they ask this of
//! is computed
//! tidy(scope decides fact_asked): the values beneath the rules, where what they ask this of is
//! computed
//! tidy(scope decides judgment_one_value): the values beneath the rules, where what they ask this
//! of is computed
//! tidy(scope decides global): the values beneath the rules, where what they ask this of is
//! computed
//! tidy(scope decides plain): the values beneath the rules, where what they ask this of is computed
//! tidy(scope decides origin_constant): the values beneath the rules, where what they ask this of
//! is computed
//! tidy(scope decides no_made): the values beneath the rules, where what they ask this of is
//! computed
//! tidy(scope decides branch_with): the values beneath the rules, where what they ask this of is
//! computed
//! tidy(scope decides bound_equations): the values beneath the rules, where what they ask this of
//! is computed
//!
//! tidy(scope ends): the values the rules evaluate, whose every walk ends

pub mod answers;
mod cells;
mod collect;
pub mod enumerations;
mod environment;
pub mod evaluate;
mod floats;
pub mod holds;
pub mod levels;
pub mod limits;
mod nodes;
pub mod numbers;
mod readings;
pub mod reads;
mod region;
pub mod shape;
pub mod value;
