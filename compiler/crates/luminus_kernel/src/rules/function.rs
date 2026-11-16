//! Functions (`language/theory.md`, Functions): a function type, a
//! function and a call.

use luminus_terms::{Form, Tag};

use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Table};
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{ClosureNode, Elimination, Value};

/// The rules of functions.
pub struct Functions;

impl<'s, R: Run<'s>> Extension<'s, R> for Functions {
    const RULES: Table<'s, R> = Table::of("functions")
        .evaluates(Tag::FunctionType, "a function type", |state, _, closure| {
            Ok(Control::Return(Value::FunctionType(
                state.region.closure(closure),
            )))
        })
        .evaluates(Tag::Function, "a function", |state, _, closure| {
            Ok(Control::Return(Value::Function(
                state.region.closure(closure),
            )))
        })
        // The arguments are given their values, and the function is
        // entered with the call waiting for its value.
        .evaluates(Tag::Application, "a call", |state, run, closure| {
            let Form::Application {
                function,
                arguments,
            } = state.form_at(run, closure)
            else {
                return Err(Wrong::Malformed);
            };
            let given = state.region.reserve(arguments.len());
            for (position, argument) in arguments.iter().enumerate() {
                let value = state.argument(run, closure.instance, argument, closure.environment)?;
                state.region.give(given.start + position as u32, value);
            }
            state.eliminates_next(Elimination::Apply(given));
            Ok(Control::Enter(ClosureNode {
                term: function,
                ..closure
            }))
        });
}
