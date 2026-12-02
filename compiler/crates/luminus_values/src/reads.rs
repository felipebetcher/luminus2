//! What a term reads of the environment it stands in.
//!
//! Two cases of one term that wait are one where they wait on the same
//! value and read the same of their scope, a variable read only through
//! fields being compared at those fields (`language/theory.md`,
//! Conversion and equality). So the comparison needs, of a term, the
//! variables of its environment that it reads, and of each whether it is
//! read whole or by which fields.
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

use luminus_terms::Read as _;

use luminus_terms::{Depth, Form, Index, Inside, Term};

use crate::evaluate::State;
use crate::limits::Wrong;
use crate::value::{ClosureNode, Environment, Instance, Value};
use luminus_terms::TermBuilder;

/// The mark of a variable read whole, in the place of a field.
pub const WHOLE: u32 = u32::MAX;

/// What two closures of one term are compared at (`convert.rs`): the
/// `inner` values innermost of their environments, each whole, then what
/// the term reads of the values outside those (`State::reads`), or each
/// of them whole where the term may read all it sees.
#[derive(Clone, Copy)]
pub struct TermReads {
    inner: u32,
    /// How many values are compared whole before the reads.
    whole: u32,
    /// The entries of the reads.
    entries: (u32, u32),
}

impl TermReads {
    /// How many values are compared.
    #[inline]
    pub fn count(self) -> u32 {
        self.whole + self.entries.1
    }
}

impl<'s> State<'s> {
    /// Each part of a term, one level deep, with how many binders of the
    /// term stand around it. A variable, a mention, a sort and an unknown
    /// have none.
    #[inline]
    pub fn parts(
        &self,
        work: &TermBuilder<'s>,
        instance: Instance,
        term: Term,
        part: &mut dyn FnMut(Term, u32),
    ) {
        let branch_form = |branch| self.branch_form(work, instance, branch);
        self.form(work, instance, term).parts(branch_form, part);
    }

    /// What a closure of a term is compared at with another closure of
    /// it, `inner` values of its environment innermost compared whole
    /// (`TermReads`). O(1) once the term's reads are kept.
    pub fn term_reads(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        inner: u32,
        from: Option<u32>,
    ) -> Result<TermReads, Wrong> {
        let reads = self.reads(work, closure, from)?;
        let whole = match reads {
            Some(_) => inner,
            None => {
                let seen = self.free_range(work, closure);
                inner + seen.binders_since(Depth::OUTERMOST).unwrap_or(0)
            }
        };
        Ok(TermReads {
            inner,
            whole,
            entries: reads.unwrap_or((0, 0)),
        })
    }

    /// The value at `at` of what a closure of a term is compared at, in
    /// the environment of the closure, and the field it is read by or
    /// `WHOLE`. O(the frames walked).
    pub fn read_at(
        &self,
        reads: TermReads,
        environment: Environment,
        at: u32,
    ) -> Result<(Value, u32), Wrong> {
        if at < reads.whole {
            let value = self.lookup(environment, Index::INNERMOST.under(at))?;
            return Ok((value, WHOLE));
        }
        let entry = reads.entries.0 + (at - reads.whole);
        let (variable, field) = self.region.read_entries[entry as usize];
        let value = self.lookup(environment, variable.under(reads.inner))?;
        Ok((value, field))
    }

    /// What the term of a closure reads of its environment: each variable
    /// by its index there, with the field it is read by or `WHOLE`, in
    /// the order of the indices, a variable read whole once. None where
    /// the term holds an unsolved unknown: it may read all it sees. With
    /// `from` the term is a sequence stopped at the case at that cursor,
    /// and what is walked is the sequence from there, past the value the
    /// case takes apart: what the case waits on is compared apart, and
    /// the names bound before it whole. O(the statements before the
    /// cursor) beside the walk.
    pub(crate) fn reads(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        from: Option<u32>,
    ) -> Result<Option<(u32, u32)>, Wrong> {
        let source = self.region.instances[closure.instance.0].source.0;
        let key = (source, closure.term, from);
        if self.takes(crate::limits::Shortcut::Kept)
            && let Some(kept) = self.region.reads.get(&key)
        {
            return Ok(*kept);
        }
        let instance = closure.instance;
        let mut found: Vec<(Index, u32)> = Vec::new();
        let mut keeps = true;
        // A term, and where it stands in the term walked.
        let mut pending: Vec<(Term, Inside)> = Vec::new();
        let push_parts = |state: &Self, pending: &mut Vec<(Term, Inside)>, term, inside: Inside| {
            state.parts(work, instance, term, &mut |part, binders| {
                pending.push((part, inside.under(binders)));
            });
        };
        match (from, self.form(work, instance, closure.term)) {
            (Some(cursor), Form::Sequence { statements, result }) => {
                let branch_form = |branch| self.branch_form(work, instance, branch);
                let (mut at, mut before) = (statements.start(), 0);
                let mut past = false;
                while let Some((statement, next)) = statements.read(at) {
                    if at == statements.at(cursor) {
                        // The value the case takes apart is its first
                        // part.
                        let mut first = true;
                        statement.parts(&branch_form, &mut |part, under| {
                            if !std::mem::take(&mut first) {
                                pending.push((part, Inside::ROOT.under(before + under)));
                            }
                        });
                        past = true;
                    } else if past {
                        statement.parts(&branch_form, &mut |part, under| {
                            pending.push((part, Inside::ROOT.under(before + under)));
                        });
                    }
                    before += statement.slots();
                    at = next;
                }
                if !past {
                    return Err(Wrong::malformed());
                }
                if let Some(result) = result {
                    pending.push((result, Inside::ROOT.under(before)));
                }
            }
            (Some(_), _) => return Err(Wrong::malformed()),
            (None, _) => pending.push((closure.term, Inside::ROOT)),
        }
        while let Some((term, inside)) = pending.pop() {
            self.step()?;
            match self.form(work, instance, term) {
                Form::Variable(index) => {
                    if let Some(index) = inside.outside(index) {
                        found.push((index, WHOLE));
                    }
                }
                Form::Projection { value, field } => {
                    match self.form(work, instance, value.term()) {
                        Form::Variable(index) => {
                            if let Some(index) = inside.outside(index) {
                                found.push((index, field));
                            }
                        }
                        Form::Mention(..)
                        | Form::Sort(..)
                        | Form::FunctionType { .. }
                        | Form::Function { .. }
                        | Form::Application { .. }
                        | Form::Sequence { .. }
                        | Form::TupleType { .. }
                        | Form::Tuple { .. }
                        | Form::Projection { .. }
                        | Form::Primitive { .. }
                        | Form::Cast { .. }
                        | Form::Decided { .. }
                        | Form::Ap { .. }
                        | Form::Number { .. }
                        | Form::Offset { .. }
                        | Form::List { .. }
                        | Form::Unknown { .. } => pending.push((value.term(), inside)),
                    }
                }
                Form::Unknown { unknown, under } => {
                    keeps = false;
                    match work.solution(unknown) {
                        Some(solution) => pending.push((solution, inside.solution(under))),
                        None => return Ok(None),
                    }
                }
                Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. } => push_parts(self, &mut pending, term, inside),
            }
        }
        found.sort_unstable();
        found.dedup();
        // A variable read whole is compared whole, whatever fields it
        // is read by beside.
        let whole: Vec<Index> = found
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
