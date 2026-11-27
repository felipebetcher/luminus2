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

use luminus_terms::{Form, Term};

use crate::rules::evaluate::State;
use crate::rules::run::Wrong;
use crate::rules::typed::Work;
use crate::rules::value::{ClosureNode, Instance};

/// The mark of a variable read whole, in the place of a field.
pub(crate) const WHOLE: u32 = u32::MAX;

impl<'s, U: Copy + Eq + Ord + Hash + Debug> State<'s, U> {
    /// Each part of a term, one level deep, with how many binders of the
    /// term stand around it. A variable, a mention, a sort and an unknown
    /// have none.
    pub(crate) fn parts<W: Work<'s, Unknown = U>>(
        &self,
        work: &W,
        instance: Instance,
        term: Term,
        part: &mut dyn FnMut(Term, u32),
    ) {
        let branch_form = |branch| self.branch_form(work, instance, branch);
        self.form(work, instance, term).parts(branch_form, part);
    }

    /// What the term of a closure reads of its environment: each variable
    /// by its index there, with the field it is read by or `WHOLE`, in
    /// the order of the indices, a variable read whole once. None where
    /// the term holds an unsolved unknown: it may read all it sees. With
    /// `past_scrutinee` the term is a `match` and its scrutinee is not
    /// walked: what the `match` waits on is compared apart.
    pub(crate) fn reads<W: Work<'s, Unknown = U>>(
        &mut self,
        work: &W,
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
        let mut pending: Vec<(Term, u32, u32)> = Vec::new();
        let push_parts =
            |state: &Self, pending: &mut Vec<(Term, u32, u32)>, term, depth, raised| {
                state.parts(work, instance, term, &mut |part, binders| {
                    pending.push((part, depth + binders, raised));
                });
            };
        match (past_scrutinee, self.form(work, instance, closure.term)) {
            (true, Form::Match { .. }) => {
                push_parts(self, &mut pending, closure.term, 0, 0);
                // The scrutinee is the first part of a `match`.
                pending.remove(0);
            }
            _ => pending.push((closure.term, 0, 0)),
        }
        while let Some((term, depth, raised)) = pending.pop() {
            self.step()?;
            let outside = |index: u32| (index + raised).checked_sub(depth);
            match self.form(work, instance, term) {
                Form::Variable(index) => {
                    if let Some(index) = outside(index) {
                        found.push((index, WHOLE));
                    }
                }
                Form::Projection { value, field } => match self.form(work, instance, value) {
                    Form::Variable(index) => {
                        if let Some(index) = outside(index) {
                            found.push((index, field));
                        }
                    }
                    _ => pending.push((value, depth, raised)),
                },
                Form::Unknown { unknown, under } => {
                    keeps = false;
                    match work.solution(unknown) {
                        Some(solution) => pending.push((solution, depth, raised + under)),
                        None => return Ok(None),
                    }
                }
                _ => push_parts(self, &mut pending, term, depth, raised),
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
