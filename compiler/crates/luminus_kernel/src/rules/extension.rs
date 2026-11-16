//! The door between the core rules and what stands beside them.
//!
//! The core is the rules of types and of the count of uses. A subject
//! beside it, as memory is, is an `Extension`: the core asks it the
//! questions below and knows nothing else of it. So a subject is added,
//! or changed, with no line of the core changing, and the core names
//! none. A question answers none where what is asked is not the
//! extension's, and the core then goes on by its own rules.
//!
//! Who runs the rules names the extensions it runs them with
//! (`Run::Extensions`). Every run names the same ones
//! (`crate::Extensions`), so a block is written and admitted under one
//! set of rules.
//!
//! A question is asked only where the core has no rule of its own for
//! what it reads: a declared function with no body, a form the core has
//! no rule for. Each costs what the extension's rule costs, and the call
//! through the door is a direct call, found when the compiler is built:
//! rustc keeps its trait solver apart from who runs it the same way, by
//! a trait and no table of functions (`rustc_type_ir`, `Interner`).

use luminus_terms::Term;

use crate::rules::check::Check;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::typing::Telescope;
use crate::rules::value::{Arguments, Environment, RigidNode, Value};

/// What a rule of typing answers through the door.
pub type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A subject beside the core, by the questions the core asks of it.
pub trait Extension<'s, R: Run<'s>> {
    /// The value of a call of a declared function at runs of arguments:
    /// none where the function is not the extension's, and of one that
    /// is, the value it computes to, or none where the call is stuck.
    /// Evaluation and conversion ask it of every such call
    /// (`equation.rs`, `called_value`).
    fn computes(
        _check: &mut Check<'s, R>,
        _member: RigidNode,
        _runs: &[Arguments],
    ) -> Option<Result<Option<Value<R::Unknown>>, Wrong>> {
        None
    }

    /// The type of a finished term whose form the extension has the rule
    /// of: none for a term of any other form. The driver of a finished
    /// term asks it (`typing.rs`, `infer_form`).
    fn typed(
        _check: &mut Check<'s, R>,
        _term: Term,
        _environment: Environment,
    ) -> Option<Rule<'s, Typed<R::Unknown>, R>> {
        None
    }

    /// The type of a call of `function`, whose binders `telescope` was
    /// given, where a rule of the extension types it otherwise than by
    /// the result of its function type: none for any other call
    /// (`typing.rs`, `call_result`).
    fn call_type(
        _check: &mut Check<'s, R>,
        _function: Value<R::Unknown>,
        _telescope: &Telescope,
    ) -> Option<Rule<'s, Value<R::Unknown>, R>> {
        None
    }
}
