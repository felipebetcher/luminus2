//! Sequences (`language/syntax.md`, Blocks): statements in their order,
//! then a result.

use luminus_terms::{Form, Read, SequenceStatement, StatementCursor, Tag, Term};

use crate::rules::check::Check;
use crate::rules::extension::{Extension, Rule, Table};
use crate::rules::run::{Run, Wrong};
use crate::rules::typed::{Expected, Typed};
use crate::rules::typing::{Opened, Sequence, Statement};
use crate::rules::value::{Elimination, EliminationKind, Environment, Value};

/// The rules of sequences.
pub struct Sequences;

impl<'s, R: Run<'s>> Extension<'s, R> for Sequences {
    const RULES: Table<'s, R> = Table::<'s, R>::of("sequences")
        .evaluates(Tag::Sequence, "a sequence", |state, run, closure| {
            let Form::Sequence { statements, .. } = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
            let frame = state
                .region
                .frame(closure.environment, statements.slots() as usize);
            state.sequence_from(run, closure, frame, 0, None, None)
        })
        .spine(
            EliminationKind::Take,
            "two sequences that wait at a statement that takes one value apart",
            true,
            |door, left, right, mode| door.engine().same_taken(left, right, mode),
        )
        .eliminates(
            EliminationKind::Take,
            "a sequence given the value a statement takes apart",
            |state, run, value, elimination| {
                let Elimination::Take(stopped, cursor) = elimination else {
                    return Err(Wrong::Malformed);
                };
                let stopped = state.region.closures[stopped.0];
                state.sequence_taken_up(run, stopped, cursor, value)
            },
        )
        // A sequence that takes a value apart is checked against a type
        // and never has its type found (`matching.rs`); any other has
        // one where its result does.
        .types_or_checks(
            Tag::Sequence,
            "a sequence",
            |door, term, environment| door.engine().infer_sequence(term, environment),
            |door, term, environment, expected| {
                door.engine().check_sequence(term, environment, expected)
            },
            |root, term| {
                let Form::Sequence { statements, result } = root.form(term) else {
                    return None;
                };
                let takes = statements
                    .iter()
                    .any(|statement| matches!(statement, SequenceStatement::Take { .. }));
                (!takes).then_some(result)
            },
        );
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The type of a sequence of a finished term where none is expected.
    #[inline(never)]
    fn infer_sequence(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let (sequence, result) = self.statements(term, environment, None)?;
        let inside = sequence.inside();
        let result = self.infer(result, inside)?;
        self.sequence_ends(Self::read_node(term, environment), sequence, result)
    }

    /// A sequence of a finished term against the type expected of it.
    #[inline(never)]
    fn check_sequence(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let asked = self.expected(expected);
        let (sequence, result) = self.statements(term, environment, Some(asked))?;
        let inside = sequence.inside();
        let checked = self.check(result, inside, expected);
        let result = match checked {
            Ok(result) => result,
            Err(refused) => {
                let mut sequence = sequence;
                for opened in sequence.opened.drain(..).rev() {
                    match opened {
                        Opened::Taking(taking) => self.take_ends(taking),
                        Opened::Refined(before) => self.state.region.restore(before),
                        // The member is refused whole: the label's body
                        // ends as it is.
                        Opened::Label(frame) => {
                            let _ = self.label_frame_ends(frame);
                        }
                    }
                }
                return Err(refused);
            }
        };
        self.sequence_ends(Self::read_node(term, environment), sequence, result)
    }

    /// The statements of a sequence of a finished term, each by its rule,
    /// in a loop: the sequence they fill, and its result. One level of
    /// nesting whatever their number. `expected` is the type of the
    /// sequence where it is checked against one.
    fn statements(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Expected<R::Unknown>>,
    ) -> Rule<'s, (Sequence<R::Unknown>, Term), R> {
        let Form::Sequence { statements, result } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let (slots, mut cursor) = (statements.slots() as usize, statements.start());
        let mut sequence = self.sequence(Self::read_node(term, environment), expected, slots);
        loop {
            // The statement is read again from its place, so that nothing
            // of the term is held while a rule runs.
            let read: Option<(Statement, StatementCursor)> = match self.run.root().form(term) {
                Form::Sequence { statements, .. } => {
                    statements.read(cursor).map(|(statement, next)| {
                        let statement = match statement {
                            SequenceStatement::Bind {
                                type_,
                                mark,
                                constant,
                                value,
                                ..
                            } => Statement::Bind {
                                type_,
                                mark,
                                constant,
                                value,
                            },
                            SequenceStatement::Open { value, names } => Statement::Open {
                                value,
                                count: names.len(),
                            },
                            SequenceStatement::Join {
                                type_, value, ends, ..
                            } => match ends {
                                luminus_terms::Ends::Order(order) => Statement::Join {
                                    type_,
                                    value,
                                    order: Some(order.to_vec()),
                                },
                                luminus_terms::Ends::Unbounded => Statement::Join {
                                    type_,
                                    value,
                                    order: None,
                                },
                                luminus_terms::Ends::Rest(_) => Statement::Label {
                                    type_,
                                    entry: value,
                                },
                            },
                            SequenceStatement::Take {
                                value,
                                type_,
                                constructor,
                                names,
                                others,
                                default,
                                ..
                            } => Statement::Take {
                                value,
                                type_,
                                constructor,
                                count: names.len(),
                                own: others.iter().map(|(number, _)| number).collect(),
                                default: default.is_some(),
                            },
                        };
                        (statement, next)
                    })
                }
                _ => None,
            };
            let Some((statement, next)) = read else {
                break;
            };
            self.state.step()?;
            match statement {
                Statement::Bind {
                    type_,
                    mark,
                    constant,
                    value,
                } => {
                    let inside = sequence.inside();
                    let binding = self.bind_type(
                        Self::read_node(term, inside),
                        mark,
                        constant,
                        |check, inside| check.infer(type_, inside).map(Some),
                    )?;
                    let declared = binding.declared().ok_or(Wrong::Malformed)?;
                    let inside = sequence.inside();
                    let value = self.check(value, inside, declared)?;
                    self.bind_value(&mut sequence, binding, value, None)?;
                }
                Statement::Join {
                    type_,
                    value,
                    order,
                } => {
                    let inside = sequence.inside();
                    let binding = self.join_begins(
                        Self::read_node(term, inside),
                        &mut sequence,
                        None,
                        |check, inside| check.infer(type_, inside),
                    )?;
                    let inside = sequence.inside();
                    let value = self.check(value, inside, binding.type_())?;
                    self.join_ends(&mut sequence, binding, value, order.as_deref())?;
                }
                Statement::Label { type_, entry } => {
                    let inside = sequence.inside();
                    let binding = self.label_begins(
                        Self::read_node(term, inside),
                        &mut sequence,
                        None,
                        |check, inside| check.infer(type_, inside),
                    )?;
                    let inside = sequence.inside();
                    let entry = self.check(entry, inside, binding.expected().type_())?;
                    self.label_ends(&mut sequence, binding, entry, |_, _, _| None)?;
                }
                Statement::Open { value, count } => {
                    let inside = sequence.inside();
                    let subject = self.subject();
                    let value = self.infer(value, inside)?;
                    self.open_statement(&mut sequence, value, &subject, count, |_, _, _| None)?;
                }
                Statement::Take {
                    value,
                    type_,
                    constructor,
                    count,
                    own,
                    default,
                } => {
                    let inside = sequence.inside();
                    let subject = self.subject();
                    let value = self.infer(value, inside)?;
                    let mut fields = 0;
                    // A statement that failed left its branches open: the
                    // member is refused whole.
                    self.take_statement(
                        &mut sequence,
                        value,
                        &subject,
                        constructor,
                        &own,
                        default,
                        |check, inside, _| check.infer(type_, inside),
                        |_, _, _| {
                            fields += 1;
                            None
                        },
                        |check, hypothesis| {
                            check.stated_hypothesis(term, Some(cursor), &hypothesis)
                        },
                        |check, offer| check.branch(term, Some(cursor), &offer),
                        |_, _| Wrong::MissingBranch.into(),
                    )?;
                    if fields != count {
                        return Err(Wrong::FieldCount.into());
                    }
                }
            }
            cursor = next;
        }
        if sequence.names.given != sequence.names.slots {
            return Err(Wrong::Malformed.into());
        }
        Ok((sequence, result))
    }
}
