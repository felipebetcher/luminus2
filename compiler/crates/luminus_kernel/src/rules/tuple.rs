//! Tuples (`language/syntax.md`, Tuple types): a tuple type, a tuple and
//! the field of one, by the questions the core asks (`extension.rs`).
//! The rules a driver hands parts to (`Check::tuple_type`, `tuple`,
//! `projection`) are in `typing.rs`.

use luminus_terms::{Binder, Form, Read, Term};

use crate::rules::check::Check;
use crate::rules::convert::{Mode, Next};
use crate::rules::evaluate::{Control, State};
use crate::rules::extension::{Extension, Rule};
use crate::rules::run::{Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::value::{ClosureNode, Elimination, Environment, Value};

/// Tuples, as the core asks them.
pub struct Tuples;

impl<'s, R: Run<'s>> Extension<'s, R> for Tuples {
    fn evaluates(
        state: &mut State<'s, R::Unknown>,
        run: &R,
        closure: ClosureNode,
    ) -> Option<Result<Control<R::Unknown>, Wrong>> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        match state.form(run, instance, term) {
            Form::TupleType { .. } => Some(Ok(Control::Return(Value::TupleType(
                state.region.closure(closure),
            )))),
            Form::Tuple { fields } => Some((|| {
                let given = state.region.reserve(fields.len());
                for (position, field) in fields.iter().enumerate() {
                    let value = state.argument(run, instance, field, environment)?;
                    state.region.give(given.start + position as u32, value);
                }
                Ok(Control::Return(state.region.tuple(given)))
            })()),
            Form::Projection { value, field } => {
                state.eliminates_next(Elimination::Project(field));
                Some(Ok(Control::Enter(ClosureNode {
                    instance,
                    term: value,
                    environment,
                })))
            }
            _ => None,
        }
    }

    fn same(
        check: &mut Check<'s, R>,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Option<Result<Next<R::Unknown>, Wrong>> {
        match (left, right) {
            (Value::TupleType(left), Value::TupleType(right)) => Some(
                check
                    .compare_binders(left, right, mode, false)
                    .map(Next::Answer),
            ),
            (Value::Tuple(left), Value::Tuple(right)) => {
                let (left, right) = (
                    check.state.region.tuples[left.0].fields,
                    check.state.region.tuples[right.0].fields,
                );
                Some(check.compare_calls(left, right, mode, None))
            }
            _ => None,
        }
    }

    fn typed(
        check: &mut Check<'s, R>,
        term: Term,
        environment: Environment,
    ) -> Option<Rule<'s, Typed<R::Unknown>, R>> {
        match check.run.root().form(term) {
            Form::TupleType { .. } => Some(check.infer_tuple_type(term, environment)),
            Form::Projection { .. } => Some(check.infer_projection(term, environment)),
            _ => None,
        }
    }

    fn checked(
        check: &mut Check<'s, R>,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Option<Rule<'s, Typed<R::Unknown>, R>> {
        match check.run.root().form(term) {
            Form::Tuple { .. } => Some(check.check_tuple(term, environment, expected)),
            _ => None,
        }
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
