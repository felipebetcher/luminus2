//! The checker's state over one block: the `Checker` and its scope,
//! the unknowns, the logs, the frames around the walk, what an answer
//! kept, the index of what the path used, and the lookups of names, roles
//! and instances.
//!
//! A driver hands on what only the rules make and makes none of it: the
//! type a part is asked at (`Expected`) and a comparison asked
//! (`Comparison`). Each block below is a line this crate cannot write,
//! and the code of what the compiler says of it.
//!
//! An `Expected` has no maker outside the rules:
//!
//! ```compile_fail,E0599
//! fn forge(value: luminus_rules::Value) -> luminus_rules::Expected {
//!     luminus_rules::Expected::made(value, 0)
//! }
//! ```
//!
//! Nor a literal:
//!
//! ```compile_fail,E0451
//! fn forge(value: luminus_rules::Value) -> luminus_rules::Expected {
//!     luminus_rules::Expected { type_: value, attempt: 0 }
//! }
//! ```
//!
//! A `Comparison` has no maker on its type:
//!
//! ```compile_fail,E0599
//! fn forge(value: luminus_rules::Value) {
//!     let _ = luminus_rules::Comparison::new(value, value);
//! }
//! ```
//!
//! Nor one a driver can call on the view of conversion it is lent, where
//! the makers are methods of a trait of the rules alone:
//!
//! ```compile_fail,E0599
//! use luminus_rules::HoldsConverting;
//!
//! fn forge(check: &mut luminus_rules::Typing<'_>, value: luminus_rules::Value) {
//!     let _ = check.converting().comparison_to_fit(value, value);
//! }
//! ```
//!
//! Nor through that trait, which it cannot name:
//!
//! ```compile_fail,E0433
//! use luminus_rules_conversion::rules_only::UndecidedForRules;
//! ```
//!
//! Nor a literal:
//!
//! ```compile_fail,E0451
//! fn forge(value: luminus_rules::Value) -> luminus_rules::Comparison {
//!     luminus_rules::Comparison { found: value, expected: value, refined: None, attempt: 0, fit: true }
//! }
//! ```
//!
//! And a driver changes nothing of one it holds:
//!
//! ```compile_fail,E0616
//! fn forge(mut held: luminus_rules::Comparison) {
//!     held.attempt = 0;
//! }
//! ```
//!
//! An attempt is a bracket of the rules (`luminus_rules::attempt`): a
//! driver marks the check through none of its own.
//!
//! ```compile_fail,E0599
//! fn forge(check: &mut luminus_rules::Typing<'_, '_>) {
//!     let _ = check.mark_whole();
//! }
//! ```
//!
//! Nor makes a stack of attempts that no bracket ends:
//!
//! ```compile_fail,E0451
//! fn forge<'s>(check: &mut luminus_rules::Check<'s>) {
//!     let _ = luminus_rules::Stack { driver: check, open: Vec::new() };
//! }
//! ```
//!
//! Nor keeps the stack of a bracket past it:
//!
//! ```compile_fail,E0521
//! fn forge<'a, 's>(
//!     check: &'a mut luminus_rules::Check<'s>,
//!     kept: &mut Option<&'a mut luminus_rules::Stack<'a, 's, luminus_rules::Check<'s>>>,
//! ) {
//!     luminus_rules::attempts(check, |stack| {
//!         *kept = Some(stack);
//!         (luminus_rules::End::Keep, ())
//!     });
//! }
//! ```
//!
//! tidy(costless): the modules of a crate of the checker
//!
//! tidy(scope ends): the checker, whose every walk ends

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_rules_conversion`, `weak_head.rs`).
// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod attributes;
pub mod checker;
pub mod context;
pub mod dependents;
pub mod events;
pub mod here;
pub mod holder;
pub mod kept;
pub mod logs;
pub mod main_of_build;
pub mod members;
pub mod operations;
pub mod path_index;
pub mod resolve;
pub mod roles;
pub(crate) mod said;
pub mod scope;
pub mod termination;
pub mod unknowns;
pub mod waited;
