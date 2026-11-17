//! Functions (`language/theory.md`, Functions): a function type, a
//! function and a call.

use luminus_terms::{Binder, Form, Kinded, Read, Tag, Term};

use crate::rules::check::Check;
use crate::rules::convert::Next;
use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Rule, Table};
use crate::rules::level::Found;
use crate::rules::run::{Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::typing::Binds;
use crate::rules::value::{ClosureNode, Elimination, EliminationKind, Environment, Value};

/// The rules of functions.
pub struct Functions;

impl<'s, R: Run<'s>> Extension<'s, R> for Functions {
    const RULES: Table<'s, R> = Table::<'s, R>::of("functions")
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
            let given = state.arguments_of(run, closure, arguments.len(), arguments.iter())?;
            Ok(Control::EnterFor(
                ClosureNode {
                    term: function,
                    ..closure
                },
                Elimination::Apply(given),
            ))
        })
        .eliminates(
            EliminationKind::Apply,
            "a function given its arguments",
            |state, run, value, elimination| {
                let Elimination::Apply(arguments) = elimination else {
                    return Err(Wrong::Malformed);
                };
                state.apply(run, value, arguments)
            },
        )
        .spine(
            EliminationKind::Apply,
            "two calls that wait",
            false,
            Check::same_applied,
        )
        .apart(
            &[crate::rules::convert::Compared::FunctionType],
            &[
                crate::rules::convert::Compared::Sort,
                crate::rules::convert::Compared::Function,
                crate::rules::convert::Compared::Rigid,
                crate::rules::convert::Compared::TupleType,
                crate::rules::convert::Compared::Tuple,
                crate::rules::convert::Compared::Word,
                crate::rules::convert::Compared::List,
                crate::rules::convert::Compared::Other,
            ],
        )
        .apart(
            &[crate::rules::convert::Compared::Function],
            &[
                crate::rules::convert::Compared::Sort,
                crate::rules::convert::Compared::FunctionType,
                crate::rules::convert::Compared::Rigid,
                crate::rules::convert::Compared::TupleType,
                crate::rules::convert::Compared::Tuple,
                crate::rules::convert::Compared::Word,
                crate::rules::convert::Compared::List,
                crate::rules::convert::Compared::Other,
            ],
        )
        .decides(
            &[crate::rules::convert::Compared::Over],
            &[crate::rules::convert::Compared::Over],
            "two row types",
            |check, left, right, mode, _| check.decide_rows(left, right, mode),
        )
        .decides(
            &[crate::rules::convert::Compared::Over],
            crate::rules::convert::Compared::BESIDE_OVER,
            "a row type against a type",
            |check, left, right, mode, _| check.decide_rows(left, right, mode),
        )
        .decides(
            crate::rules::convert::Compared::BESIDE_OVER,
            &[crate::rules::convert::Compared::Over],
            "a type against a row type",
            |check, left, right, mode, _| check.decide_rows(left, right, mode),
        )
        .decides(
            &[crate::rules::convert::Compared::FunctionType],
            &[crate::rules::convert::Compared::FunctionType],
            "two function types",
            |check, left, right, mode, fit| {
                let (Value::FunctionType(left), Value::FunctionType(right)) = (left, right) else {
                    return Err(Wrong::Malformed);
                };
                check
                    .compare_binders(left, right, mode, fit)
                    .map(Next::Answer)
            },
        )
        .decides(
            &[crate::rules::convert::Compared::Function],
            &[crate::rules::convert::Compared::Function],
            "two functions",
            |check, left, right, mode, _| {
                let (Value::Function(left), Value::Function(right)) = (left, right) else {
                    return Err(Wrong::Malformed);
                };
                check.compare_functions(left, right, mode).map(Next::Answer)
            },
        )
        .types(
            Tag::FunctionType,
            "a function type",
            |check, term, environment| check.infer_function_type(term, environment, None),
        )
        .checks(
            Tag::Function,
            "a function",
            Wrong::FunctionUnexpected,
            Check::check_function,
        )
        .types(Tag::Application, "a call", Check::infer_application);
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a function type over a finished term. The kind the
    /// term holds is stated: whoever wrote the term found it where the
    /// source wrote none, and a type written back keeps the kind it had
    /// before its parameters were given, which the rule would no longer
    /// find. `builds` says the term is the type of a constructor, with
    /// how many binders of its former it starts with.
    pub(crate) fn infer_function_type(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        self.infer_function_type_levels(term, environment, builds)
            .map(|(typed, _)| typed)
    }

    /// The rule of a function type over a finished term, with the level
    /// of the sort of each binder.
    pub(crate) fn infer_function_type_levels(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<'s, (Typed<R::Unknown>, Vec<Found>), R> {
        let Form::FunctionType {
            kind,
            binders,
            result,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        // A finished term states its kind.
        let Kinded::Is(kind) = kind else {
            return Err(Wrong::Malformed.into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let count = binders.len();
        let (typed, _, levels) = self.function_type_levels(
            Self::read_node(term, environment),
            count,
            Some(kind),
            builds,
            |check, position, inside| check.binder(binders[position], inside),
            |check, position, inside, asked| check.default(binders[position], inside, asked),
            |_, _, _| {},
            |check, inside| check.infer(result, inside),
        )?;
        Ok((typed, levels))
    }

    /// The type of a call of a finished term.
    #[inline(never)]
    fn infer_application(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Application {
            function,
            arguments,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let arguments: Vec<Term> = arguments.iter().collect();
        let subject = self.subject();
        let function = self.infer(function, environment)?;
        self.call(
            Self::read_node(term, environment),
            function,
            &subject,
            arguments.len(),
            |check, parameter| {
                check.check(
                    arguments[parameter.position],
                    environment,
                    parameter.expected.type_(),
                )
            },
        )
    }

    /// A function of a finished term against the type expected of it,
    /// apart from `check` as the forms of `infer_form` are from it.
    #[inline(never)]
    fn check_function(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Function {
            kind,
            binders,
            body,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let Kinded::Is(kind) = kind else {
            return Err(Wrong::Malformed.into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let count = binders.len();
        let expected = self.expected(expected);
        self.function(
            Self::read_node(term, environment),
            expected,
            Some(kind),
            count,
            |check, position, inside, _| {
                let part = check.binder(binders[position], inside)?;
                let asked = check.value(&part.type_)?;
                let asked = check.expected(asked);
                let default = check.default(binders[position], inside, asked)?;
                Ok(Binds::Written { part, default })
            },
            |_, _, _, _| {},
            |check, inside, asked| check.check(body, inside, asked.type_()),
        )
    }
}
