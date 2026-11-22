//! The forms with no part (`language/theory.md`, Terms): a variable, a
//! mention of a declared name, a sort, and an unknown of the block in
//! work.

use luminus_terms::{Form, Read, Tag, Term};

use crate::rules::check::Check;
use crate::rules::convert::Next;
use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Rule, Table};
use crate::rules::level::Found;
use crate::rules::run::{Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::value::{ClosureNode, Environment, Flexible, FlexibleNode, Value, ValueKind};

/// The rules of the forms with no part.
pub struct Atoms;

impl<'s, R: Run<'s>> Extension<'s, R> for Atoms {
    const RULES: Table<'s, R> = Table::<'s, R>::of("atoms")
        .evaluates(Tag::Variable, "a variable", |state, run, closure| {
            let Form::Variable(index) = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
            Ok(Control::Return(state.lookup(closure.environment, index)?))
        })
        .evaluates(Tag::Mention, "a mention", |state, run, closure| {
            let Form::Mention(target, site) = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
            Ok(Control::Return(state.mention(
                run,
                closure.instance,
                target,
                site,
            )?))
        })
        .evaluates(Tag::Sort, "a sort", |state, run, closure| {
            let Form::Sort(class, site) = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
            let level = match site {
                Some(site) => state.sort_level(run, closure.instance, site)?,
                None => Found::LOWEST,
            };
            Ok(Control::Return(Value::Sort(class, level)))
        })
        // An unknown that has its solution is that term, read outside
        // the binders the unknown stands under.
        .evaluates(Tag::Unknown, "an unknown", |state, run, closure| {
            let Form::Unknown { unknown, renaming } = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
            let under = renaming.under().ok_or(Wrong::Malformed)?;
            let environment = state.outside(closure.environment, under)?;
            Ok(match run.solution(unknown) {
                Some(solution) => Control::Enter(ClosureNode {
                    term: solution,
                    environment,
                    ..closure
                }),
                None => Control::Return(Value::Unknown(Flexible(state.region.flexibles.push(
                    FlexibleNode {
                        unknown,
                        environment,
                        solved: None,
                    },
                )))),
            })
        })
        .sees(
            ValueKind::Sort,
            ValueKind::Sort,
            "a type seen at another sort",
            |_, _, _, value| Ok(Some(value)),
        )
        .apart(
            &[crate::rules::convert::Compared::Sort],
            &[
                crate::rules::convert::Compared::FunctionType,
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
            &[crate::rules::convert::Compared::Rigid],
            &[
                crate::rules::convert::Compared::Sort,
                crate::rules::convert::Compared::FunctionType,
                crate::rules::convert::Compared::Function,
                crate::rules::convert::Compared::TupleType,
                crate::rules::convert::Compared::Tuple,
                crate::rules::convert::Compared::Word,
                crate::rules::convert::Compared::Other,
            ],
        )
        .apart(
            &[crate::rules::convert::Compared::Other],
            &[
                crate::rules::convert::Compared::Sort,
                crate::rules::convert::Compared::FunctionType,
                crate::rules::convert::Compared::Function,
                crate::rules::convert::Compared::Rigid,
                crate::rules::convert::Compared::TupleType,
                crate::rules::convert::Compared::Tuple,
                crate::rules::convert::Compared::Word,
                crate::rules::convert::Compared::List,
                crate::rules::convert::Compared::Other,
            ],
        )
        .decides(
            crate::rules::convert::Compared::WAITING,
            crate::rules::convert::Compared::WAITING,
            "two values that wait",
            |door, left, right, mode, fit| door.engine().compare_waiting(left, right, mode, fit),
        )
        .decides(
            crate::rules::convert::Compared::WAITING,
            crate::rules::convert::Compared::BESIDE_WAITING,
            "a value that waits against one that does not",
            |door, left, right, mode, _| {
                door.engine().compare_with_waiting(left, right, mode, false)
            },
        )
        .decides(
            crate::rules::convert::Compared::BESIDE_WAITING,
            crate::rules::convert::Compared::WAITING,
            "a value against one that waits",
            |door, left, right, mode, _| {
                door.engine().compare_with_waiting(right, left, mode, true)
            },
        )
        .decides(
            &[crate::rules::convert::Compared::Sort],
            &[crate::rules::convert::Compared::Sort],
            "two sorts",
            |door, left, right, _, fit| {
                door.engine()
                    .compare_sorts(left, right, fit)
                    .map(Next::Answer)
            },
        )
        .decides(
            &[crate::rules::convert::Compared::Rigid],
            &[crate::rules::convert::Compared::Rigid],
            "two mentions at their arguments",
            |door, left, right, mode, fit| door.engine().compare_rigids(left, right, mode, fit),
        )
        .types(Tag::Variable, "a variable", |door, term, environment| {
            door.engine().infer_variable(term, environment)
        })
        .types(Tag::Mention, "a mention", |door, term, environment| {
            door.engine().infer_mention(term, environment)
        })
        .types(Tag::Sort, "a sort", |door, term, environment| {
            door.engine().infer_sort(term, environment)
        })
        .types(Tag::Unknown, "an unknown", |door, term, environment| {
            door.engine().infer_unknown(term, environment)
        });
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The type of a variable of a finished term.
    fn infer_variable(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Variable(index) = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        match self.state.lookup(environment, index)? {
            Value::Local(local) => self.variable(Self::read_node(term, environment), local),
            _ => Err(Wrong::Malformed.into()),
        }
    }

    /// The type of a mention of a finished term.
    fn infer_mention(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Mention(target, _) = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        self.mention(Self::read_node(term, environment), target)
    }

    /// The type of a sort of a finished term.
    fn infer_sort(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Sort(class, site) = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        self.sort(Self::read_node(term, environment), class, site.is_none())
    }

    /// The type of an unknown. A finished term holds none; one of the
    /// block in work has the type whoever runs the rules gave it.
    fn infer_unknown(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Unknown { unknown, .. } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let type_ = self.run.unknown_type(unknown).ok_or(Wrong::Malformed)?;
        Ok(self.found(term, environment, type_, None))
    }
}
