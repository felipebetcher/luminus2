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

pub mod answers;
pub mod collect;
pub mod enumerations;
pub mod environment;
pub mod evaluate;
pub mod floats;
pub mod holds;
pub mod levels;
pub mod limits;
pub mod nodes;
pub mod numbers;
pub mod readings;
pub mod reads;
pub mod region;
pub mod shape;
pub mod value;
