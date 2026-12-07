//! The rules of the calculus, each written once.
//!
//! A rule is a method that owns the order of its steps and its checks, and
//! takes each part it types from whoever drives it: the type of an
//! argument, of a binder, of a branch. So a rule is written once and has
//! two drivers. The rules', `infer` and `check` (`finished/walk.rs`),
//! walks a finished term. A checker's walks the source, and writes the
//! term as each part is typed. A rule with parts is a value its driver
//! advances, a step at a time (`call.rs`, whose top says the pattern).
//! Here are `sort`, `mention`, `variable` and `projection`, which answer
//! at once (`at_once.rs`), the rules of a sequence (`sequence.rs`), `call`
//! and `tuple` (`call.rs`), `function_type`, `tuple_type`, `function` and
//! `function_of` (`binders.rs`), `eliminate` and `take_statement`
//! (`matching.rs`), the join point and the label (`join.rs`), `cast` and
//! `ap` (`equality.rs`), `decided` (`decided.rs`), and the rules of a
//! declaration (`declarations.rs`). Whether a call is a term, and what a
//! definition runs, are the rules of `action.rs`, which `call`,
//! `mention_type` and `function` ask.
//!
//! The rule of a call asks its driver for every argument and searches for
//! none (`call.rs`). A default is a part of the function type: the rules
//! of a function type and of a tuple type ask their driver for it and
//! check it against its binder. A type that has one value is built by
//! `one_value`, for a binder or a hole of such a type.
//!
//! A rule also says where each part it asks for stands, for the count of
//! uses (`log.rs`): erased, given to a binder of a type and a mark, the
//! result of a function. It says so before it asks its driver for the
//! part, and a driver says only where the part is in the source
//! (`Check::at`) and, for a part it walks before the rule that takes it,
//! that it is a subject (`Check::subject`). So a driver holds nothing of
//! the classes or of the count. The kind of a function type that states
//! none, and whether a type belongs to a marked sort, are found by the
//! rules of `class.rs`.
//!
//! Cost: a rule is O(1) for each part it is given, beside the class of
//! the type of a binder; each module states the cost of its part.

mod at_once;
pub mod binders;
pub mod call;
pub(crate) mod decided;
pub mod declarations;
pub mod equality;
pub mod join;
mod keys;
mod main_type;
pub mod matching;
mod numbers;
pub(crate) mod proposition;
pub(crate) mod sequence;
pub(crate) mod verdict;
