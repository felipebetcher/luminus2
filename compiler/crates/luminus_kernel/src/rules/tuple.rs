//! Tuples (`language/syntax.md`, Tuple types): a tuple type, a tuple and
//! the field of one, by the questions the core asks (`extension.rs`).
//! The rules a driver hands parts to (`Check::tuple_type`, `tuple`,
//! `projection`) are in `typing.rs`.

use luminus_terms::{Binder, Form, Read, Term};

use crate::rules::check::Check;
use crate::rules::convert::Next;
use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Rule, Rule_};
use crate::rules::run::{Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::value::{ClosureNode, Elimination, Environment, Value};

/// Tuples, as the core asks them.
pub struct Tuples;

impl<'s, R: Run<'s>> Extension<'s, R> for Tuples {
    fn name() -> &'static str {
        "tuples"
    }

    fn rules<'a>() -> &'a [Rule_<'s, R>] {
        &[
            Rule_::Evaluates {
                name: "a tuple type",
                form: |form| matches!(form, Form::TupleType { .. }),
                to: |state, _, closure| {
                    Ok(Control::Return(Value::TupleType(
                        state.region.closure(closure),
                    )))
                },
            },
            Rule_::Evaluates {
                name: "a tuple",
                form: |form| matches!(form, Form::Tuple { .. }),
                to: |state, run, closure| {
                    let Form::Tuple { fields } = state.form(run, closure.instance, closure.term)
                    else {
                        return Err(Wrong::Malformed);
                    };
                    let given = state.region.reserve(fields.len());
                    for (position, field) in fields.iter().enumerate() {
                        let value =
                            state.argument(run, closure.instance, field, closure.environment)?;
                        state.region.give(given.start + position as u32, value);
                    }
                    Ok(Control::Return(state.region.tuple(given)))
                },
            },
            Rule_::Evaluates {
                name: "the field of a tuple",
                form: |form| matches!(form, Form::Projection { .. }),
                to: |state, run, closure| {
                    let Form::Projection { value, field } =
                        state.form(run, closure.instance, closure.term)
                    else {
                        return Err(Wrong::Malformed);
                    };
                    state.eliminates_next(Elimination::Project(field));
                    Ok(Control::Enter(ClosureNode {
                        term: value,
                        ..closure
                    }))
                },
            },
            Rule_::Same {
                name: "two tuple types",
                shapes: |left, right| {
                    matches!((left, right), (Value::TupleType(_), Value::TupleType(_)))
                },
                when: |check, left, right, mode| {
                    let (Value::TupleType(left), Value::TupleType(right)) = (left, right) else {
                        return Err(Wrong::Malformed);
                    };
                    check
                        .compare_binders(left, right, mode, false)
                        .map(Next::Answer)
                },
            },
            Rule_::Same {
                name: "two tuples",
                shapes: |left, right| matches!((left, right), (Value::Tuple(_), Value::Tuple(_))),
                when: |check, left, right, mode| {
                    let (Value::Tuple(left), Value::Tuple(right)) = (left, right) else {
                        return Err(Wrong::Malformed);
                    };
                    let (left, right) = (
                        check.state.region.tuples[left.0].fields,
                        check.state.region.tuples[right.0].fields,
                    );
                    check.compare_calls(left, right, mode, None)
                },
            },
            Rule_::Types {
                name: "a tuple type",
                form: |form| matches!(form, Form::TupleType { .. }),
                is: |check, term, environment| check.infer_tuple_type(term, environment),
            },
            Rule_::Types {
                name: "the field of a tuple",
                form: |form| matches!(form, Form::Projection { .. }),
                is: |check, term, environment| check.infer_projection(term, environment),
            },
            Rule_::Checks {
                name: "a tuple against a tuple type",
                form: |form| matches!(form, Form::Tuple { .. }),
                against: |check, term, environment, expected| {
                    check.check_tuple(term, environment, expected)
                },
            },
        ]
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The type of a tuple type of a finished term. Each form that holds
    /// parts stands apart from the walk of the forms, as this one does,
    /// so that the frame of that walk holds the locals of no form: the
    /// walk nests once for each level of a term, and a build that is not
    /// optimized gives every arm of a `match` its own place in the frame.
    #[inline(never)]
    fn infer_tuple_type(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::TupleType { binders } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        self.tuple_type(
            Self::read_node(term, environment),
            binders.len(),
            |check, position, inside| check.binder(binders[position], inside),
            |check, position, inside, asked| check.default(binders[position], inside, asked),
            |_, _, _| {},
        )
    }

    /// The type of a field of a value of a finished term.
    #[inline(never)]
    fn infer_projection(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Projection { value, field } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let subject = self.subject();
        let value = self.infer(value, environment)?;
        self.projection(Self::read_node(term, environment), value, &subject, field)
    }

    /// A tuple of a finished term against the type expected of it.
    #[inline(never)]
    fn check_tuple(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Tuple { fields } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let fields: Vec<Term> = fields.iter().collect();
        let expected = self.expected(expected);
        self.tuple(
            Self::read_node(term, environment),
            expected,
            fields.len(),
            |check, parameter| {
                check.check(
                    fields[parameter.position],
                    environment,
                    parameter.expected.type_(),
                )
            },
        )
    }
}
