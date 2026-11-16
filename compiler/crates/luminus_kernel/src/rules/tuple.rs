//! Tuples (`language/syntax.md`, Tuple types): the rules of a tuple
//! type, of a tuple and of the field of one (`extension.rs`). The rules
//! a driver hands parts to (`Check::tuple_type`, `tuple`, `projection`)
//! are in `typing.rs`.

use luminus_terms::{Binder, Form, Read, Tag, Term};

use crate::rules::check::Check;
use crate::rules::convert::Next;
use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Rule, Table};
use crate::rules::run::{Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::value::{
    ClosureNode, Elimination, EliminationKind, Environment, Value, ValueKind,
};

/// The rules of tuples.
pub struct Tuples;

impl<'s, R: Run<'s>> Extension<'s, R> for Tuples {
    const RULES: Table<'s, R> = Table::<'s, R>::of("tuples")
        .evaluates(Tag::TupleType, "a tuple type", |state, _, closure| {
            Ok(Control::Return(Value::TupleType(
                state.region.closure(closure),
            )))
        })
        .evaluates(Tag::Tuple, "a tuple", |state, run, closure| {
            let Form::Tuple { fields } = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
            let given = state.arguments_of(run, closure, fields.len(), fields.iter())?;
            Ok(Control::Return(state.region.tuple(given)))
        })
        .evaluates(
            Tag::Projection,
            "the field of a tuple",
            |state, run, closure| {
                let Form::Projection { value, field } = state.form_at(run, closure) else {
                    return Err(Wrong::Malformed);
                };
                Ok(Control::EnterFor(
                    ClosureNode {
                        term: value,
                        ..closure
                    },
                    Elimination::Project(field),
                ))
            },
        )
        .eliminates(
            EliminationKind::Project,
            "the field of a tuple taken",
            |state, run, value, elimination| {
                let Elimination::Project(field) = elimination else {
                    return Err(Wrong::Malformed);
                };
                Ok(Control::Return(state.field(run, value, field)?))
            },
        )
        .types(Tag::TupleType, "a tuple type", Check::infer_tuple_type)
        .types(
            Tag::Projection,
            "the field of a tuple",
            Check::infer_projection,
        )
        .checks(
            Tag::Tuple,
            "a tuple",
            Wrong::TupleUnexpected,
            Check::check_tuple,
        )
        .fields(
            crate::rules::convert::Compared::TupleType,
            "the fields of a tuple type",
            |check, type_| {
                let Value::TupleType(closure) = type_ else {
                    return Err(Wrong::Malformed);
                };
                Ok(Some(crate::rules::typing::Record {
                    telescope: Some(check.telescope_of(closure)?),
                    parameters: 0,
                    constructor: None,
                }))
            },
        )
        .sees(
            ValueKind::TupleType,
            ValueKind::TupleType,
            "a tuple seen at another tuple type",
            |check, from, to, value| {
                let (Value::TupleType(from), Value::TupleType(to)) = (from, to) else {
                    return Err(Wrong::Malformed);
                };
                check.cast_fields(from, to, value)
            },
        )
        .same(
            ValueKind::TupleType,
            "two tuple types",
            |check, left, right, mode, _| {
                let (Value::TupleType(left), Value::TupleType(right)) = (left, right) else {
                    return Err(Wrong::Malformed);
                };
                check
                    .compare_binders(left, right, mode, false)
                    .map(Next::Answer)
            },
        )
        .same(
            ValueKind::Tuple,
            "two tuples",
            |check, left, right, mode, _| {
                let (Value::Tuple(left), Value::Tuple(right)) = (left, right) else {
                    return Err(Wrong::Malformed);
                };
                let (left, right) = (
                    check.state.region.tuples[left.0].fields,
                    check.state.region.tuples[right.0].fields,
                );
                check.compare_calls(left, right, mode, None)
            },
        );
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
