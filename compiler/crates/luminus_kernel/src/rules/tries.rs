//! A block admitted with alternatives of its terms tried in place
//! (`Kernel::admit_trying`).
//!
//! A try is a term `at` of the block and another term of the same block,
//! `alternative`, that the members never reach. The tries are data the
//! check of the kernel's walk is given when it is made (`Check::keeping`).
//! Where its driver first walks `at` (`infer`, `check`), it walks each
//! alternative of it instead, from the state the walk has there, at the
//! same environment and against the same expected type; it comes back to
//! that state (`Check::checkpoint`, which takes the facts about levels
//! back with the rest, and the steps) and walks `at` itself. So one
//! walk of the block answers for every block that is it with one `at`
//! written as an alternative: the mutant schemata of Untch, Offutt and
//! Harrold ("Mutation analysis using mutant schemata", 1993), each chosen
//! at its place as Major's conditional mutation does (Just, Schweiggert
//! and Kapfhammer, 2011), and the fork at the place of a mutation of
//! AccMut (Wang et al., ISSTA 2017), with the trail of the check in place
//! of a process.
//!
//! **Why a try is the check of its block.** Let `at` stand at one place
//! of the block, and let the other block be the block with that place
//! written as the alternative. The two differ in `at` and in the terms
//! above it, which differ only in the term one slot names. So until `at`
//! is read, the walks of the two are one walk, with the terms above `at`
//! renamed. Where the first read of `at` is the driver's walk of it, the
//! walk of the alternative there is the other block's next step, and a
//! refusal of it is the other block's refusal: a refusal of the driver's
//! walk of a term is never caught (the rules that catch one catch it from
//! a class question or the walk of a type, which walk no term). So the
//! reader of the block notes each read of a term that has tries, and a
//! try answers `Tried::Read` where `at` was read before the driver walked
//! it, or while an alternative of it was walked (a label's rest or a body
//! opened that reaches `at`, where the other block reaches the
//! alternative). An alternative that stands where it is tried answers
//! `Tried::Stood`: whether the other block stands is then decided above
//! `at`, and only a check of it whole says.
//!
//! A read of a term's tag (`Read::tag`), its form without its parts, is
//! not noted: an alternative is its term written again below its head,
//! so the two have one tag, and a rule that asks no more of a term before
//! it walks it, as `define` of a member's root, reads the same of both.
//!
//! The reader is a type of the run, so the run of every other admission
//! reads the block itself and pays nothing for the notes, and its driver
//! one test of the tries it was given for each term it walks.
//!
//! Time: one walk of the block, and for each try the walk of its
//! alternative to where it ends or is refused, and a rollback of what it
//! made. Space: O(the tries).

use std::cell::Cell;

use luminus_terms::{
    Block, Branch, BranchForm, Declaration, Form, Member, Name, Never, OfSite, Read, Site, Stated,
    Term, Written,
};

use crate::rules::check::Check;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::value::{Environment, Value};
use luminus_structures::Map;

/// What a try answered.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tried {
    /// The alternative is refused where it stands, for this reason: so is
    /// the block with it.
    Refused(Wrong),
    /// The alternative stands where it is tried.
    Stood,
    /// The term was read where the block with the alternative would not
    /// have read it the same: before the driver walked it, or while the
    /// alternative was walked.
    Read,
    /// The driver never walked the term.
    NotWalked,
}

/// The terms of a block with tries, read with each read of a term that
/// has them noted.
pub(crate) struct Trying<'s> {
    block: &'s Block,
    /// The group of each term that has tries.
    groups: Map<Term, usize>,
    /// For each group, its tries: the index of each and its alternative.
    tries: Vec<Vec<(usize, Term)>>,
    /// Whether each group's term was read.
    read: Vec<Cell<bool>>,
    /// The group whose alternatives are being walked.
    trying: Cell<Option<usize>>,
    /// Whether that group's own term was read while they were.
    spoiled: Cell<bool>,
    answers: Vec<Cell<Tried>>,
}

impl<'s> Trying<'s> {
    pub(crate) fn new(block: &'s Block, tries: &[(Term, Term)]) -> Self {
        let mut groups: Map<Term, usize> = Map::default();
        let mut grouped: Vec<Vec<(usize, Term)>> = Vec::new();
        for (index, &(at, alternative)) in tries.iter().enumerate() {
            let group = *groups.entry(at).or_insert_with(|| {
                grouped.push(Vec::new());
                grouped.len() - 1
            });
            grouped[group].push((index, alternative));
        }
        Self {
            block,
            read: (0..grouped.len()).map(|_| Cell::new(false)).collect(),
            groups,
            tries: grouped,
            trying: Cell::new(None),
            spoiled: Cell::new(false),
            answers: (0..tries.len())
                .map(|_| Cell::new(Tried::NotWalked))
                .collect(),
        }
    }

    /// What each try answered, in their order.
    pub(crate) fn answers(&self) -> Vec<Tried> {
        self.answers.iter().map(Cell::get).collect()
    }

    /// Notes a read of a term.
    fn note(&self, term: Term) {
        let Some(&group) = self.groups.get(&term) else {
            return;
        };
        match self.trying.get() {
            Some(trying) if trying == group => self.spoiled.set(true),
            Some(_) => {}
            None => self.read[group].set(true),
        }
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Where the driver begins to walk a term that has tries and was not
    /// read, each alternative is walked in its place and the check comes
    /// back to where it was. One test for a check given no tries;
    /// O(the tries of the term), and their walks, for one that was.
    pub(crate) fn try_alternatives(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Value<R::Unknown>>,
    ) {
        let Some(trying) = self.tries() else {
            return;
        };
        if trying.trying.get().is_some() {
            return;
        }
        let Some(&group) = trying.groups.get(&term) else {
            return;
        };
        let read = trying.read[group].replace(true);
        if read {
            // Read before the driver walked it; a second walk of the
            // driver, as `check` makes through `infer`, leaves the tries
            // answered.
            for &(index, _) in &trying.tries[group] {
                let answer = &trying.answers[index];
                if answer.get() == Tried::NotWalked {
                    answer.set(Tried::Read);
                }
            }
            return;
        }
        for &(index, alternative) in &trying.tries[group] {
            let steps = self.state.steps;
            let checkpoint = self.checkpoint();
            trying.trying.set(Some(group));
            trying.spoiled.set(false);
            let walked = match expected {
                None => self.infer(alternative, environment).map(|_| ()),
                Some(expected) => self.check(alternative, environment, expected).map(|_| ()),
            };
            trying.trying.set(None);
            self.rollback(checkpoint);
            self.state.steps = steps;
            // An alternative that waits on an unknown is not refused where
            // it stands, so only a check of its block whole says; the
            // kernel's walk, the one given tries, meets no unknown.
            trying.answers[index].set(match (trying.spoiled.get(), walked) {
                (true, _) => Tried::Read,
                (false, Ok(()) | Err(Refusal::Stuck(_))) => Tried::Stood,
                (false, Err(Refusal::Wrong(reason) | Refusal::Differs(reason, _))) => {
                    Tried::Refused(reason)
                }
            });
        }
    }
}

impl<'s> luminus_terms::Imports<'s> for Trying<'s> {
    fn imported(&self, import: luminus_terms::Import) -> (&'s std::sync::Arc<Block>, Member) {
        let block: &'s Block = self.block;
        block.imported(import)
    }
}

impl Read for Trying<'_> {
    type Unknown = Never;

    fn solution(&self, unknown: Never) -> Option<Term> {
        match unknown {}
    }

    fn form(&self, term: Term) -> Form<'_, Never> {
        self.note(term);
        self.block.form(term)
    }

    fn branch_form(&self, branch: Branch) -> BranchForm<'_> {
        self.block.branch_form(branch)
    }

    fn text(&self, name: Name) -> &str {
        self.block.text(name)
    }

    fn free_range(&self, term: Term) -> u32 {
        self.note(term);
        self.block.free_range(term)
    }

    /// Not noted: an alternative is its term written again below its
    /// head, which it keeps.
    fn tag(&self, term: Term) -> luminus_terms::Tag {
        self.block.tag(term)
    }

    fn declaration(&self, member: Member) -> Option<Declaration> {
        self.block.declaration(member)
    }

    fn constructors(&self, former: Member) -> &[Member] {
        self.block.constructors(former)
    }

    fn height(&self, member: Member) -> u32 {
        self.block.height(member)
    }

    fn stated(&self, member: Member) -> Option<&Stated> {
        self.block.stated(member)
    }

    fn written(&self, member: Member) -> Option<Written> {
        self.block.written(member)
    }

    fn of_site(&self, site: Site) -> OfSite {
        self.block.of_site(site)
    }

    fn defined(&self, site: Site) -> Option<&[luminus_terms::Atom]> {
        self.block.defined(site)
    }
}
