//! Tuples (`language/syntax.md`, Tuple types): the rules of a tuple
//! type, of a tuple and of the field of one, whole: what the table
//! finds (`extension.rs`) and the rules a driver hands parts to
//! (`Check::tuple_type`, `tuple`, `projection`).

use luminus_terms::{Binder, Class, Form, Tag, Term};

use crate::rules::check::Check;
use crate::rules::convert::Next;
use crate::rules::count::{Given, Subject, SubjectKind};
use crate::rules::door::Door;
use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Rule, Table};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Expected, Over, Typed};
use crate::rules::typing::{
    Argument, BinderPart, Builds, DefaultPart, Parameter, Record, refusal, written_binders,
};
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
        .types(
            Tag::TupleType,
            "a tuple type",
            |check, term, environment| check.door().infer_tuple_type(term, environment),
        )
        .types(
            Tag::Projection,
            "the field of a tuple",
            |check, term, environment| check.door().infer_projection(term, environment),
        )
        .checks(
            Tag::Tuple,
            "a tuple",
            Wrong::TupleUnexpected,
            |check, term, environment, expected| {
                check.door().check_tuple(term, environment, expected)
            },
        )
        .spine(
            EliminationKind::Project,
            "two fields of what waits",
            false,
            Check::same_projected,
        )
        .fields(
            crate::rules::convert::Compared::TupleType,
            "the fields of a tuple type",
            |check, type_| {
                let Value::TupleType(closure) = type_ else {
                    return Err(Wrong::Malformed);
                };
                Ok(Some(crate::rules::typing::Record {
                    telescope: Some(check.door().telescope_of(closure)?),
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
                check.door().cast_fields(from, to, value)
            },
        )
        .apart(
            &[crate::rules::convert::Compared::TupleType],
            &[
                crate::rules::convert::Compared::Sort,
                crate::rules::convert::Compared::FunctionType,
                crate::rules::convert::Compared::Function,
                crate::rules::convert::Compared::Rigid,
                crate::rules::convert::Compared::Tuple,
                crate::rules::convert::Compared::Word,
                crate::rules::convert::Compared::List,
                crate::rules::convert::Compared::Other,
            ],
        )
        .apart(
            &[crate::rules::convert::Compared::Tuple],
            &[
                crate::rules::convert::Compared::Sort,
                crate::rules::convert::Compared::FunctionType,
                crate::rules::convert::Compared::Function,
                crate::rules::convert::Compared::Rigid,
                crate::rules::convert::Compared::TupleType,
                crate::rules::convert::Compared::Word,
                crate::rules::convert::Compared::List,
                crate::rules::convert::Compared::Other,
            ],
        )
        .decides(
            &[crate::rules::convert::Compared::TupleType],
            &[crate::rules::convert::Compared::TupleType],
            "two tuple types",
            |check, left, right, mode, _| {
                let (Value::TupleType(left), Value::TupleType(right)) = (left, right) else {
                    return Err(Wrong::Malformed);
                };
                check
                    .door()
                    .compare_binders(left, right, mode, false)
                    .map(Next::Answer)
            },
        )
        .decides(
            &[crate::rules::convert::Compared::Tuple],
            &[crate::rules::convert::Compared::Tuple],
            "two tuples",
            |check, left, right, mode, _| {
                let (Value::Tuple(left), Value::Tuple(right)) = (left, right) else {
                    return Err(Wrong::Malformed);
                };
                let mut door = check.door();
                let (left, right) = (door.tuple_fields(left), door.tuple_fields(right));
                door.compare_calls(left, right, mode, None)
            },
        );
}

impl<'s, R: Run<'s>> Door<'_, 's, R> {
    /// The rule of a tuple type: each field's type is a type, under
    /// variables for the fields before it. `binder`, `default` and `bound`
    /// are those of `function_type`.
    ///
    /// # Errors
    ///
    /// `NotAType`, the unknown a type waits on, and what `binder` refuses.
    pub fn tuple_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        mut binder: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
        ) -> Result<BinderPart<R::Unknown>, E>
        + Send,
        mut default: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        mut bound: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>),
    ) -> Result<Typed<R::Unknown>, E> {
        let environment = self.environment_of(node);
        let mut levels = Vec::with_capacity(count);
        let mut written = Vec::with_capacity(count);
        self.enter_type();
        let typed = self.binders(
            node,
            environment,
            count,
            (false, false),
            &mut binder,
            &mut default,
            &mut bound,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut levels,
            &mut written,
        );
        self.leave();
        self.stands_in(node, environment);
        typed?;
        // A tuple type stands at the `max` of the levels of its fields,
        // the lowest level for none.
        let level = self.highest(&levels);
        Ok(self.typed(node, Value::Sort(None, level), None, |builder| {
            builder.tuple_type(&written_binders(&written))
        }))
    }

    /// The rule of a tuple: the type expected is a tuple type of `count`
    /// fields, and each field has the type of its binder under the fields
    /// before it. `field` is given a position and the type expected there,
    /// and answers the value of the field once it has that type. The
    /// answer is the tuple as a value.
    ///
    /// # Errors
    ///
    /// `TupleUnexpected`, `FieldCount`, the unknown the type waits on, and
    /// what `field` refuses.
    pub fn tuple<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        count: usize,
        mut field: impl FnMut(&mut Check<'s, R>, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let mut telescope = match self.weak_head(expected.type_()).map_err(refusal)? {
            Value::TupleType(closure) => self.telescope_of(closure).map_err(refusal)?,
            // A proof of an equality that stands for a tuple of them.
            other => match self.equality(other).map_err(refusal)? {
                Some(_) => match self.record(other).map_err(refusal)? {
                    Some(Record {
                        telescope: Some(telescope),
                        ..
                    }) => telescope,
                    _ => return Err(self.refuse(other, Wrong::TupleUnexpected).into()),
                },
                None => return Err(self.refuse(other, Wrong::TupleUnexpected).into()),
            },
        };
        let skipped = telescope.given();
        if (telescope.count() - skipped) as usize != count {
            return Err(refusal(Wrong::FieldCount));
        }
        let (parts, held) = self.fill(
            &mut telescope,
            (false, Some(Builds::Constructor { parameters: 0 })),
            Given::Field,
            &mut field,
            &mut |_, _, _, _, _| Ok(()),
        )?;
        let holding = Self::built_holds(
            held.into_iter()
                .zip(0u32..)
                .map(|(holding, field)| (field, holding)),
        );
        let fields: Vec<Term> = parts.iter().map(|part| self.here(part)).collect();
        let typed = self.typed(node, expected.type_(), holding, |builder| {
            builder.tuple(&fields)
        });
        Ok(typed)
    }

    /// The rule of a projection: the type of the value is a record with
    /// that field, and the projection has the type of the field under the
    /// fields before it, each the projection of the value. The answer is
    /// that type and the field as a value. The value is what the driver
    /// walked as `subject`: where it is a local, the use is of that field
    /// of it alone. O(the fields before it).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn projection(
        &mut self,
        node: Over<'s, R>,
        value: Typed<R::Unknown>,
        subject: &Subject,
        field: u32,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let holding = self.take_passing(&value)?;
        let value_type = value.type_();
        let whole = self.value(&value)?;
        let (mark, type_) = self.field_type(value_type, whole, field)?;
        // A field of a proof is read only where it is a proposition.
        if self.is_proposition(value_type)? && !self.is_proposition(type_)? {
            return Err(Wrong::Fault(crate::rules::count::FaultKind::DataOutOfProof).into());
        }
        self.names_its_value(subject)?;
        self.take_subject(
            subject,
            SubjectKind::Project {
                whole: value_type,
                field,
                type_,
                mark,
            },
        );
        let part = self.here(&value);
        let holding = self.field_holds(holding, field)?;
        let typed = self.typed(node, type_, holding, |builder| {
            builder.projection(part, field)
        });
        Ok(typed)
    }

    /// The mark and the type of a field of a value, under the fields
    /// before it, read off its constructor (`record_by_constructor`). O(the
    /// fields before it).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn field_type(
        &mut self,
        value_type: Value<R::Unknown>,
        whole: Value<R::Unknown>,
        field: u32,
    ) -> Rule<'s, (Option<Class>, Value<R::Unknown>), R> {
        let Some((record, _)) = self.record_by_constructor(value_type, Some(whole))? else {
            let weak = self.weak_head(value_type)?;
            return Err(self.refuse(weak, Wrong::NotARecord));
        };
        let (Some(mut telescope), true) = (record.telescope, field < record.fields()) else {
            return Err(Wrong::FieldCount.into());
        };
        for before in 0..field {
            let projected = self.project(whole, before)?;
            self.give(&mut telescope, projected)?;
        }
        let mark = self.next_binder(&telescope)?.mark;
        Ok((mark, self.parameter(&telescope)?))
    }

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
        let Form::TupleType { binders } = self.form(term) else {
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
        let Form::Projection { value, field } = self.form(term) else {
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
        let Form::Tuple { fields } = self.form(term) else {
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

/// What whoever drives the rules calls: each hands the rule of the
/// construct its door, and does nothing else.
impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a tuple type (`Door::tuple_type`).
    ///
    /// # Errors
    ///
    /// `NotAType`, the unknown a type waits on, and what `binder` refuses.
    pub fn tuple_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        binder: impl FnMut(&mut Self, usize, Environment) -> Result<BinderPart<R::Unknown>, E> + Send,
        default: impl FnMut(
            &mut Self,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        bound: impl FnMut(&mut Self, usize, Value<R::Unknown>),
    ) -> Result<Typed<R::Unknown>, E> {
        self.door().tuple_type(node, count, binder, default, bound)
    }

    /// The rule of a tuple (`Door::tuple`).
    ///
    /// # Errors
    ///
    /// `TupleUnexpected`, `FieldCount`, the unknown the type waits on, and
    /// what `field` refuses.
    pub fn tuple<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        count: usize,
        field: impl FnMut(&mut Self, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.door().tuple(node, expected, count, field)
    }

    /// The rule of a projection (`Door::projection`).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn projection(
        &mut self,
        node: Over<'s, R>,
        value: Typed<R::Unknown>,
        subject: &Subject,
        field: u32,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        self.door().projection(node, value, subject, field)
    }

    /// The mark and the type of a field of a value (`Door::field_type`).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn field_type(
        &mut self,
        value_type: Value<R::Unknown>,
        whole: Value<R::Unknown>,
        field: u32,
    ) -> Rule<'s, (Option<Class>, Value<R::Unknown>), R> {
        self.door().field_type(value_type, whole, field)
    }
}
