//! What a term reads of the environment it stands in.
//!
//! Two `match`es of one term that wait are one where they wait on the
//! same value and read the same of their scope, a variable read only
//! through fields being compared at those fields
//! (`language/theory.md`, Conversion and equality). So the comparison
//! needs, of a term, the variables of its environment that it reads, and
//! of each whether it is read whole or by which fields.
//!
//! The answer is found by one walk of the term as written, on a stack of
//! its own, and kept for the term: O(the term) in time the first time a
//! term is asked, O(1) after, and in space one entry for each variable
//! read and each field it is read by. A term that holds an unknown is
//! not kept, since the solution of the unknown reads what it will; one
//! that holds an unsolved unknown reads its whole free range.
//!
//! `parts` is how a term is walked one level deep with the binders that
//! stand around each part; whoever walks terms as written goes through
//! it (`mentions.rs`).

use std::fmt::Debug;
use std::hash::Hash;

use luminus_terms::{Default, Form, SequenceStatement, Term};

use crate::evaluate::State;
use crate::run::{Run, Wrong};
use crate::value::{ClosureNode, Instance};

/// The mark of a variable read whole, in the place of a field.
pub(crate) const WHOLE: u32 = u32::MAX;

impl<'s, U: Copy + Eq + Ord + Hash + Debug> State<'s, U> {
    /// Each part of a term, one level deep, with how many binders of the
    /// term stand around it. A variable, a mention, a sort and an unknown
    /// have none.
    pub(crate) fn parts<R: Run<'s, Unknown = U>>(
        &self,
        run: &R,
        instance: Instance,
        term: Term,
        part: &mut dyn FnMut(Term, u32),
    ) {
        match self.form(run, instance, term) {
            Form::Variable(_) | Form::Mention(..) | Form::Sort(..) | Form::Unknown { .. } => {}
            Form::FunctionType {
                binders,
                result: inside,
                ..
            }
            | Form::Function {
                binders,
                body: inside,
                ..
            } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    part(binder.type_, position as u32);
                    if let Default::Given(default) = binder.default {
                        part(default, position as u32);
                    }
                }
                part(inside, binders.len() as u32);
            }
            Form::TupleType { binders } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    part(binder.type_, position as u32);
                    if let Default::Given(default) = binder.default {
                        part(default, position as u32);
                    }
                }
            }
            Form::Application {
                function,
                arguments,
            } => {
                part(function, 0);
                for argument in arguments.iter() {
                    part(argument, 0);
                }
            }
            Form::Match {
                scrutinee,
                motive,
                branches,
                default,
                respects,
            } => {
                part(scrutinee, 0);
                let branches = std::iter::once(motive)
                    .chain(branches.iter().map(|(_, branch)| branch))
                    .chain(default)
                    .chain(respects);
                for branch in branches {
                    for (term, under) in self.branch_form(run, instance, branch).parts() {
                        part(term, under);
                    }
                }
            }
            Form::Sequence { statements, result } => {
                let mut before = 0;
                for statement in statements.iter() {
                    match statement {
                        SequenceStatement::Bind { type_, value, .. } => {
                            part(type_, before);
                            part(value, before);
                        }
                        SequenceStatement::Open { value, .. } => part(value, before),
                        SequenceStatement::Take {
                            value,
                            others,
                            default,
                            ..
                        } => {
                            part(value, before);
                            for (type_, under) in statement.stated() {
                                part(type_, before + under);
                            }
                            for other in others.iter().map(|(_, other)| other).chain(default) {
                                for (term, under) in self.branch_form(run, instance, other).parts()
                                {
                                    part(term, before + under);
                                }
                            }
                        }
                    }
                    before += statement.slots();
                }
                part(result, before);
            }
            Form::Tuple { fields } => {
                for field in fields.iter() {
                    part(field, 0);
                }
            }
            Form::Projection { value, .. } => part(value, 0),
            Form::Number { type_, .. } => part(type_, 0),
            Form::Offset { type_, rest, .. } => {
                part(type_, 0);
                part(rest, 0);
            }
            Form::List { type_, items } => {
                part(type_, 0);
                for item in items.iter() {
                    part(item, 0);
                }
            }
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                for term in [from, to, proof, value] {
                    part(term, 0);
                }
            }
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => {
                for term in [family, left, right, proof] {
                    part(term, 0);
                }
            }
        }
    }

    /// What the term of a closure reads of its environment: each variable
    /// by its index there, with the field it is read by or `WHOLE`, in
    /// the order of the indices, a variable read whole once. None where
    /// the term holds an unsolved unknown: it may read all it sees. With
    /// `past_scrutinee` the term is a `match` and its scrutinee is not
    /// walked: what the `match` waits on is compared apart.
    pub(crate) fn reads<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        closure: ClosureNode,
        past_scrutinee: bool,
    ) -> Result<Option<(u32, u32)>, Wrong> {
        let source = self.region.instances[closure.instance.0].source.0;
        let key = (source, closure.term, past_scrutinee);
        if self.shortcuts.kept
            && let Some(kept) = self.region.reads.get(&key)
        {
            return Ok(*kept);
        }
        let instance = closure.instance;
        let mut found: Vec<(u32, u32)> = Vec::new();
        let mut keeps = true;
        // A term, the binders of the walk around it, and by how much its
        // variables are raised, as the solution of an unknown is.
        let mut work: Vec<(Term, u32, u32)> = Vec::new();
        let push_parts = |state: &Self, work: &mut Vec<(Term, u32, u32)>, term, depth, raised| {
            state.parts(run, instance, term, &mut |part, binders| {
                work.push((part, depth + binders, raised));
            });
        };
        match (past_scrutinee, self.form(run, instance, closure.term)) {
            (true, Form::Match { .. }) => {
                push_parts(self, &mut work, closure.term, 0, 0);
                // The scrutinee is the first part of a `match`.
                work.remove(0);
            }
            _ => work.push((closure.term, 0, 0)),
        }
        while let Some((term, depth, raised)) = work.pop() {
            self.step()?;
            let outside = |index: u32| (index + raised).checked_sub(depth);
            match self.form(run, instance, term) {
                Form::Variable(index) => {
                    if let Some(index) = outside(index) {
                        found.push((index, WHOLE));
                    }
                }
                Form::Projection { value, field } => match self.form(run, instance, value) {
                    Form::Variable(index) => {
                        if let Some(index) = outside(index) {
                            found.push((index, field));
                        }
                    }
                    _ => work.push((value, depth, raised)),
                },
                Form::Unknown { unknown, under } => {
                    keeps = false;
                    match run.solution(unknown) {
                        Some(solution) => work.push((solution, depth, raised + under)),
                        None => return Ok(None),
                    }
                }
                _ => push_parts(self, &mut work, term, depth, raised),
            }
        }
        found.sort_unstable();
        found.dedup();
        // A variable read whole is compared whole, whatever fields it
        // is read by beside.
        let whole: Vec<u32> = found
            .iter()
            .filter(|(_, field)| *field == WHOLE)
            .map(|(index, _)| *index)
            .collect();
        found.retain(|(index, field)| *field == WHOLE || whole.binary_search(index).is_err());
        let start = self.region.read_entries.len() as u32;
        let range = (start, found.len() as u32);
        self.region.read_entries.extend(found);
        if keeps {
            self.region.reads.insert(key, Some(range));
        }
        Ok(Some(range))
    }
}
