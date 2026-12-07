//! What a rule read that may change, and the refinements in force.
//!
//! **Refinements.** A branch of a `match` learns what some variables
//! are: the scrutinee is its constructor, and an index of its type is
//! what the constructor fixes (`unify.rs`). Such a variable is given the
//! value for the extent of the branch, and is a binding there: nothing is
//! substituted in the types that mention it, where Agda and Lean's
//! `subst` rewrite the context. The refinements made so far are a tree,
//! of which those in force are one path, so that whoever takes up work it
//! left under a branch stands under that branch again (`restore`), as a
//! persistent array is rerooted (Baker, "Shallow binding makes functional
//! arrays fast", 1991). What read a refinement is forgotten when it ends:
//! the unfolding kept for a neutral whose head is a variable, and each
//! answer that lives in it (`answers.rs`). O(1) to define a variable, and
//! O(1) for each cell written under it and each answer that lives in it
//! to end it.
//!
//! **Readings.** What a rule read that may change is noted here as it is
//! read, by the one place that reads it: an unknown met unsolved
//! (`met`), a read that rests on a refinement and which one
//! (`dependent`, `refined_reads`), a step past a variable with no value
//! that a refinement to come may define (`passed_a_variable`), and a read
//! of a member of the block in work, which rests on the position
//! (`positional`). Two more are noted where they are read, and make an
//! answer no final one, which no memo keeps (`answers.rs`): a fact of the
//! block in work that is only the least so far (`Least`), and a premise
//! taken to hold (`Values::assume`). The one reader that answers
//! "not final" for them takes them back where it does
//! (`take_not_final`), so no reading around it rests on them. A reading is a
//! place in those notes (`ReadingStart`), and what it read is what was
//! noted since: so readings nest with nothing saved, and an answer is
//! kept with what its reading read (`reads_since`, `answers.rs`).
//!
//! tidy(tests_variant Head::Local): the refinements, which forget what read a variable they
//! defined when they end

use crate::answers::{Kept, Reads};
use crate::nodes::{Head, Local, Refinement};
use crate::region::{Cell, Region};
use crate::value::Value;
use luminus_terms::Unknown;

#[derive(Clone, Copy, Debug)]
pub struct RefinementNode {
    /// The refinement this one was made under.
    parent: Option<Refinement>,
    gives: Gives,
}

/// What a refinement puts in force: a variable defined, or a rule of
/// computation the rules read where it is in force.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Gives {
    Local(Local, Value),
    Rule(RuleInForce),
}

/// A rule of computation a refinement puts in force for what is computed
/// under it. An answer that read one lives in that refinement, and one
/// found before it that waits is not read under it, as for a variable a
/// refinement defines (`answers.rs`), so no answer depends on whether a
/// rule was in force where it was found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RuleInForce {
    /// In a run of the checker an allocation never fails
    /// (`language/values.md`, The checker's memory).
    AllocationNeverFails,
}

/// A refinement in force, with where the trail stood when it came into
/// force and how many times a refinement had come into force then, this
/// one with them (`Region::enterings`).
pub(crate) struct InForce {
    pub(crate) refinement: Refinement,
    trail: usize,
    pub(crate) entered: u32,
}

/// What a read that rests on a refinement rested on
/// (`Region::refined_reads`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum RestedOn {
    /// A refinement in force where it was read.
    Refinement(Refinement),
    /// A refinement made in an attempt given up since: a step of the
    /// attempt's own work.
    GivenUp,
    /// A variable with no value that an opening went past
    /// (`Region::passed_a_variable`).
    PassedVariable,
    /// What is no final answer: a fact of the block in work that is only
    /// the least so far (`Least`), or a premise taken to hold
    /// (`Values::assume`). No memo keeps an answer that read one.
    NotFinal,
    /// Such a read, which the trial that read it answered "not final"
    /// for (`take_not_final`): no reading around it rests on it.
    Answered,
}

/// Where an opening began, among the reads that may rest on a
/// refinement (`Region::since`). Only the region makes one, and a cell
/// is written by evaluation only with one (`Region::keep_step`,
/// `keep_weak_head`), so no step is kept without asking what it read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Since {
    pub(crate) dependent: u64,
    pub(crate) positional: u64,
    pub(crate) passed: u64,
}

/// Where a reading began: what a rule read from here on, of what may
/// change, is what its answer rests on (`Check::reads`). Only the region
/// makes one, and nested readings need no saving and restoring, since
/// each is a place in what the region notes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReadingStart {
    pub(crate) dependent: u64,
    pub(crate) positional: u64,
    met: u32,
    refined: u32,
    /// How many refinements were made: one made since came into force
    /// inside the reading.
    refinements: u32,
}

/// Which refinement in force a reading read, the deepest: what it found
/// holds wherever that refinement is in force (`Check::read_under`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadUnder {
    /// It read nothing a refinement gave: it holds under every one.
    Nothing,
    /// It read what this refinement gave, and none deeper.
    Refinement(Refinement),
    /// It read what a refinement no longer in force gave: it holds
    /// nowhere from here on.
    Ended,
}

/// What whoever reads values keeps beside the region that follows its
/// refinements and the position, as the answers of the region do
/// (`answers.rs`): an answer lives in the refinement innermost in force
/// it read, and goes when it ends. The region tells each change, so no
/// caller has to remember to.
pub trait Follows {
    /// A refinement came into force (`Region::refine`, `restore`).
    fn entered(&mut self);
    /// The innermost refinement in force ended (`Region::restore`,
    /// `rollback`).
    fn lifted(&mut self);
    /// The rules stand at another position of the block
    /// (`Region::position_moved`).
    fn position_moved(&mut self);
}

/// What is only the least so far of a fact of the block in work, which
/// rises as the block goes on: a kind found of the members read so far.
/// It is read only through `noted`, which notes the read (`unfinished`),
/// so no rule reads one without its answer saying it is not final.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use]
pub struct Least<T>(T);

impl<T> Least<T> {
    /// What the fact is so far, which whoever reads the fact makes.
    #[inline]
    pub fn new(value: T) -> Self {
        Self(value)
    }

    /// What it is so far, the read noted. O(1).
    #[inline]
    pub fn noted(self, mut values: crate::region::Values<'_>) -> T {
        values.read_not_final();
        self.0
    }
}

/// A fact of the block in work as it stands: final, or the least so far.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Standing<T> {
    Final(T),
    Least(Least<T>),
}

/// Where the reads that make an answer not final stood
/// (`Region::finality_mark`): moved into the one `take_not_final` that
/// answers for those noted since.
#[derive(Debug)]
#[must_use]
pub struct FinalityMark(u32);

/// Where the unknowns a reading met stood (`Region::met_mark`): moved
/// into the one `unmet` that takes back those met since, or dropped
/// where they stay.
#[derive(Debug)]
#[must_use]
pub struct MetMark(usize);

impl Region {
    /// Where an opening begins: what it reads from here on says whether
    /// what it finds is kept in a cell (`keep_step`, `keep_weak_head`).
    #[inline]
    pub fn since(&self) -> Since {
        Since {
            dependent: self.dependent,
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed),
            passed: self.passed,
        }
    }

    /// Where a reading begins (`ReadingStart`). O(1).
    #[inline]
    pub(crate) fn reading_starts(&mut self) -> ReadingStart {
        self.latest_reading = self.refined_reads.len() as u32;
        ReadingStart {
            dependent: self.dependent,
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed),
            met: self.met.len() as u32,
            refined: self.refined_reads.len() as u32,
            refinements: self.refinements.len() as u32,
        }
    }

    /// Whether a reading that began at `start` read what may rest on a
    /// refinement. O(1).
    #[inline]
    pub fn read_refined_since(&self, start: ReadingStart) -> bool {
        self.dependent != start.dependent
    }

    /// The deepest refinement in force a reading that began at `start`
    /// read. O(the refinements it read, each noted once in a row, times
    /// those in force).
    #[inline]
    pub fn read_under(&self, start: ReadingStart) -> ReadUnder {
        match self.deepest_read(start) {
            Some(Some(depth)) => ReadUnder::Refinement(self.in_force[depth].refinement),
            Some(None) => ReadUnder::Nothing,
            None => ReadUnder::Ended,
        }
    }

    /// The depth among those in force of the deepest refinement a reading
    /// that began at `start` read, none where it read none; none at all
    /// where it read one no longer in force that was in force where it
    /// began. A refinement the reading made itself and ended, as the walk
    /// of a type ends that of each branch of a `match` it reads, or made
    /// in an attempt it gave up, is a step of its own work: what it found
    /// holds outside it.
    fn deepest_read(&self, start: ReadingStart) -> Option<Option<usize>> {
        let mut deepest = None;
        for read in self
            .refined_reads
            .get(start.refined as usize..)
            .unwrap_or(&[])
        {
            let refinement = match *read {
                RestedOn::Refinement(refinement) => refinement,
                RestedOn::GivenUp
                | RestedOn::PassedVariable
                | RestedOn::NotFinal
                | RestedOn::Answered => continue,
            };
            match self
                .in_force
                .iter()
                .position(|in_force| in_force.refinement == refinement)
            {
                Some(depth) => deepest = deepest.max(Some(depth)),
                None if refinement.0.index() >= start.refinements as usize => {}
                None => return None,
            }
        }
        Some(deepest)
    }

    /// What a reading that began at `start` read that may change, for an
    /// answer to be kept with (`answers.rs`): the deepest refinement in
    /// force it read, whether it read the position, whether it went past a
    /// variable with no value (`passed_a_variable`), and the unknowns it
    /// met that `unsolved` says are still not solved. None where it read a
    /// refinement in force where it began that is no longer
    /// (`deepest_read`). The one maker of `Reads`. O(`read_under`, and the
    /// unknowns it met).
    pub(crate) fn reads_since(
        &self,
        start: ReadingStart,
        unsolved: impl Fn(Unknown) -> bool,
    ) -> Option<Reads> {
        let depth = self.deepest_read(start)?;
        let mut unknowns: Vec<Unknown> = Vec::new();
        for &unknown in self.met_since(start) {
            if unsolved(unknown) && !unknowns.contains(&unknown) {
                unknowns.push(unknown);
            }
        }
        Some(Reads {
            under: depth.map(|depth| (depth, self.in_force[depth].refinement)),
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed)
                != start.positional,
            passed: self.passed_in(start),
            unknowns,
            not_final: self.not_final_in(start.refined),
        })
    }

    /// Notes a read of what is no final answer (`NotFinal`): a `Least`
    /// read, or a premise taken to hold. O(1).
    #[inline]
    pub(crate) fn read_not_final(&mut self) {
        self.note_read(RestedOn::NotFinal);
    }

    /// Whether what was noted from `from` on holds a read of what is no
    /// final answer. O(the reads noted since).
    fn not_final_in(&self, from: u32) -> bool {
        self.refined_reads
            .get(from as usize..)
            .is_some_and(|reads| reads.contains(&RestedOn::NotFinal))
    }

    /// Where the reads that make an answer not final stand
    /// (`take_not_final`). O(1).
    #[inline]
    pub fn finality_mark(&self) -> FinalityMark {
        FinalityMark(self.refined_reads.len() as u32)
    }

    /// Whether a read of what is no final answer was noted since a mark,
    /// taken back: the caller answers "not final" for it, where a
    /// judgment is owed to the end of the block or a comparison reads its
    /// type again, so no reading around it rests on what it read. O(the
    /// reads noted since).
    pub(crate) fn take_not_final(&mut self, mark: FinalityMark) -> bool {
        let mut read = false;
        for note in self
            .refined_reads
            .get_mut(mark.0 as usize..)
            .unwrap_or(&mut [])
        {
            if *note == RestedOn::NotFinal {
                *note = RestedOn::Answered;
                read = true;
            }
        }
        read
    }

    /// An answer kept, once the reading in work is told what it rested
    /// on: the refinement it lives in, the position, and the unknowns a
    /// waiting answer hangs on. The one way a kept answer is read.
    #[inline]
    pub(crate) fn answer<V>(&mut self, kept: Kept<V>) -> V {
        if let Some(refinement) = kept.under {
            self.read_refinement(refinement);
        }
        if kept.positional {
            self.read_position();
        }
        if kept.passed {
            self.passed_a_variable();
        }
        self.met.extend(kept.unknowns);
        kept.answer
    }

    /// Notes a read that rests on the position: a member of the block in
    /// work. O(1).
    #[inline]
    pub(crate) fn read_position(&self) {
        self.positional
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    /// The unknowns met unsolved since a reading began, solved since or
    /// not. Empty where none was, which costs one comparison.
    #[inline]
    pub fn met_since(&self, start: ReadingStart) -> &[Unknown] {
        self.met.get(start.met as usize..).unwrap_or(&[])
    }

    /// Where the unknowns noted stand, for a trial of conversion to take
    /// back what it read (`unmet`), or to ask whether it met one
    /// (`met_past`). O(1).
    #[inline]
    pub fn met_mark(&self) -> MetMark {
        MetMark(self.met.len())
    }

    /// Whether an unknown was noted since a mark, or one noted before it
    /// was taken back. O(1).
    #[inline]
    #[must_use]
    pub fn met_past(&self, mark: &MetMark) -> bool {
        self.met.len() != mark.0
    }

    /// Takes back the unknowns noted since a mark: a trial of
    /// conversion given up, whose reads no answer rests on.
    #[inline]
    pub(crate) fn unmet(&mut self, mark: MetMark) {
        self.met.truncate(mark.0);
    }

    /// Notes an unknown a read found unsolved where a rule needed its
    /// value. O(1).
    #[inline]
    pub(crate) fn met(&mut self, unknown: Unknown) {
        self.met.push(unknown);
    }

    /// Forgets what was met: no reading is open, as at the head of a
    /// statement of whoever drives the rules.
    #[inline]
    pub(crate) fn forget_met(&mut self) {
        self.met.clear();
        self.refined_reads.clear();
        self.latest_reading = 0;
    }

    /// Keeps of what was met the unknowns `keep` answers for: those that
    /// outlive an attempt given up. O(what was met).
    #[inline]
    pub(crate) fn keep_met(&mut self, keep: impl Fn(Unknown) -> bool) {
        self.met.retain(|&unknown| keep(unknown));
    }

    /// Notes that an opening read what may rest on a refinement: a
    /// variable a refinement defined, a cell a rule that compares filled,
    /// an answer kept under a refinement. No opening that began before
    /// keeps what it finds.
    pub(crate) fn read_refined(&mut self, by: Option<Local>) {
        // The refinement that defines the variable, or where it is not
        // known which, the innermost in force.
        let refinement = self
            .in_force
            .iter()
            .rev()
            .find(|in_force| {
                by.is_none_or(|local| {
                    matches!(self.refinements[in_force.refinement.0].gives,
                        Gives::Local(defined, _) if defined == local)
                })
            })
            .or(self.in_force.last())
            .map(|in_force| in_force.refinement);
        match refinement {
            Some(refinement) => self.read_refinement(refinement),
            None => self.dependent += 1,
        }
    }

    /// Notes that a read rested on a refinement, known by name: an answer
    /// kept that lives in it. No opening that began before keeps what it
    /// finds.
    fn read_refinement(&mut self, refinement: Refinement) {
        self.dependent += 1;
        self.note_read(RestedOn::Refinement(refinement));
    }

    /// Notes that an opening went past a variable that has no value, at
    /// a place of the list of a call (`passed`). O(1).
    pub(crate) fn passed_a_variable(&mut self) {
        self.passed += 1;
        self.note_read(RestedOn::PassedVariable);
    }

    /// Notes what a read rested on for the readings open, once in a row
    /// inside them all. O(1).
    fn note_read(&mut self, read: RestedOn) {
        let noted_inside = self.refined_reads.len() > self.latest_reading as usize;
        if !(noted_inside && self.refined_reads.last() == Some(&read)) {
            self.refined_reads.push(read);
        }
    }

    /// Whether an opening that began at `since` went past a variable that
    /// has no value (`passed`). O(1).
    pub(crate) fn passed_since(&self, since: Since) -> bool {
        self.passed != since.passed
    }

    /// Whether a reading that began at `start` went past a variable that
    /// has no value (`passed`). O(the reads it noted).
    pub(crate) fn passed_in(&self, start: ReadingStart) -> bool {
        self.refined_reads
            .get(start.refined as usize..)
            .is_some_and(|reads| reads.contains(&RestedOn::PassedVariable))
    }

    /// Whether nothing read since `since` rests on a refinement or on the
    /// position: what was found then holds under every refinement and at
    /// every position, and a cell, which outlives the refinement in force
    /// and a move of the position, may keep it. A definition of the block
    /// in work opened where its cycle is whole is so read nowhere it is
    /// not, though a walk may go back from the position where every
    /// cycle is whole to that of a body.
    pub(crate) fn keeps(&self, since: Since) -> bool {
        self.dependent == since.dependent
            && self.positional.load(std::sync::atomic::Ordering::Relaxed) == since.positional
    }

    /// The refinement in force, the innermost.
    #[inline]
    pub fn refined(&self) -> Option<Refinement> {
        self.in_force.last().map(|in_force| in_force.refinement)
    }

    /// Whether a refinement is in force: none is always. O(the refinements
    /// in force).
    #[inline]
    pub fn in_force(&self, refinement: Option<Refinement>) -> bool {
        refinement.is_none_or(|refinement| {
            self.in_force
                .iter()
                .any(|in_force| in_force.refinement == refinement)
        })
    }

    /// Whether `inner` is `outer` or was made under it: what holds under
    /// `outer` holds under `inner`. None encloses every refinement.
    /// O(the refinements between the two).
    #[inline]
    pub fn encloses(&self, outer: Option<Refinement>, inner: Option<Refinement>) -> bool {
        let mut at = inner;
        loop {
            if at == outer {
                return true;
            }
            match at.and_then(|refinement| self.refinements.get(refinement.0)) {
                Some(node) => at = node.parent,
                None => return false,
            }
        }
    }

    /// The variables defined by the refinements in force that were made
    /// under `since` and after it, the innermost first.
    #[inline]
    pub fn refined_under(&self, since: Option<Refinement>) -> Vec<Local> {
        self.in_force
            .iter()
            .rev()
            .take_while(|in_force| Some(in_force.refinement) != since)
            .filter_map(
                |in_force| match self.refinements[in_force.refinement.0].gives {
                    Gives::Local(local, _) => Some(local),
                    Gives::Rule(_) => None,
                },
            )
            .collect()
    }

    /// Whether a rule of computation is in force, read as a variable a
    /// refinement defines is: an answer that reads it lives in the
    /// refinement that puts it in force. O(the refinements in force).
    pub(crate) fn rule_in_force(&mut self, rule: RuleInForce) -> bool {
        let found = self
            .in_force
            .iter()
            .rev()
            .map(|in_force| in_force.refinement)
            .find(|refinement| self.refinements[refinement.0].gives == Gives::Rule(rule));
        if let Some(refinement) = found {
            self.read_refinement(refinement);
        }
        found.is_some()
    }

    /// Puts a rule of computation in force for what is computed from here
    /// to the `restore` that ends it. O(1).
    pub(crate) fn put_in_force(
        &mut self,
        rule: RuleInForce,
        beside: &mut dyn Follows,
    ) -> Refinement {
        let refinement = Refinement(self.refinements.push(RefinementNode {
            parent: self.refined(),
            gives: Gives::Rule(rule),
        }));
        self.enforce(refinement, beside);
        refinement
    }

    /// Defines a variable for what is checked from here to the `restore`
    /// that ends it. O(1).
    #[inline]
    pub(crate) fn refine(
        &mut self,
        local: Local,
        value: Value,
        beside: &mut dyn Follows,
    ) -> Refinement {
        let refinement = Refinement(self.refinements.push(RefinementNode {
            parent: self.refined(),
            gives: Gives::Local(local, value),
        }));
        self.enforce(refinement, beside);
        refinement
    }

    fn enforce(&mut self, refinement: Refinement, beside: &mut dyn Follows) {
        if let Gives::Local(local, value) = self.refinements[refinement.0].gives {
            self.locals[local.0].value = Some(value);
            self.locals[local.0].refined = true;
            // A step past a variable with no value may not be taken where
            // the variable has one: each is taken again if asked.
            for neutral in std::mem::take(&mut self.passed_cells) {
                if let Some(node) = self.neutrals.get_mut(neutral.0)
                    && node.passed
                {
                    node.unfolded = None;
                    node.whole = false;
                    node.passed = false;
                }
            }
        }
        self.enterings = self.enterings.saturating_add(1);
        self.in_force.push(InForce {
            refinement,
            trail: self.trail.len(),
            entered: self.enterings,
        });
        self.through.enter();
        self.stuck.enter();
        beside.entered();
    }

    /// Ends the innermost refinement in force: its variable has no value,
    /// and what read it is forgotten: the cells through the variable, and
    /// the answers that live in it (`answers.rs`).
    fn lift(&mut self, beside: &mut dyn Follows) {
        let Some(in_force) = self.in_force.pop() else {
            return;
        };
        if let Gives::Local(local, _) = self.refinements[in_force.refinement.0].gives {
            self.locals[local.0].value = None;
            self.locals[local.0].refined = false;
        }
        for cell in &self.trail[in_force.trail.min(self.trail.len())..] {
            // Only an unfolding through a variable reads what a variable
            // is defined as: evaluation opens no binding. A value a rule
            // computed under the refinement reads it too.
            if let Cell::Unfolded(neutral) = cell
                && let Some(node) = self.neutrals.get_mut(neutral.0)
                && (matches!(node.head, Head::Local(_)) || node.while_refined)
            {
                node.unfolded = None;
                node.whole = false;
                node.while_refined = false;
            }
        }
        if self.checkpoints == 0 {
            self.trail.truncate(in_force.trail);
        }
        self.through.lift();
        self.stuck.lift();
        beside.lifted();
    }

    /// Makes the refinements in force those on the way to `to`: the ones
    /// down to the first the two ways share are ended, and those of the
    /// other come into force again. O(the refinements between the two),
    /// beside what ending one forgets.
    pub(crate) fn restore(&mut self, to: Option<Refinement>, beside: &mut dyn Follows) {
        let mut entered = Vec::new();
        let mut at = to;
        // A refinement is made after the one it stands under, so the two
        // ways are walked down by the greater of their ends.
        loop {
            let here = self.refined();
            if here == at {
                break;
            }
            match (here, at) {
                (Some(inner), Some(target)) if target.0 > inner.0 => {
                    entered.push(target);
                    at = self.refinements[target.0].parent;
                }
                (None, Some(target)) => {
                    entered.push(target);
                    at = self.refinements[target.0].parent;
                }
                _ => self.lift(beside),
            }
        }
        for refinement in entered.into_iter().rev() {
            self.enforce(refinement, beside);
        }
    }

    /// Says that the rules stand at another position of the block: the
    /// answers that read a member of the block in work go, since its
    /// declaration and whether it unfolds may not be the same
    /// (`termination.rs`). O(those answers).
    #[inline]
    pub(crate) fn position_moved(&mut self, beside: &mut dyn Follows) {
        self.through.forget_positional();
        self.stuck.forget_positional();
        beside.position_moved();
    }
}
