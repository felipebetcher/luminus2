//! The forms with no part (`language/theory.md`, Terms): a variable, a
//! mention of a declared name, a sort, and an unknown of the block in
//! work.

use luminus_terms::{Form, Tag};

use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Table};
use crate::rules::level::Found;
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{ClosureNode, Flexible, FlexibleNode, Value};

/// The rules of the forms with no part.
pub struct Atoms;

impl<'s, R: Run<'s>> Extension<'s, R> for Atoms {
    const RULES: Table<'s, R> = Table::of("atoms")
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
            let Form::Unknown { unknown, under } = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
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
        });
}
