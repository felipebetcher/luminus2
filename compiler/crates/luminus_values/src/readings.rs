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
//! (`dependent`, `noted`), a step past a variable with no value
//! that a refinement to come may define (`passed_a_variable`), and a read
//! of a member of the block in work, which rests on the position
//! (`positional`). Two more are noted where they are read, and make an
//! answer no final one, which no memo keeps (`answers.rs`): a fact of the
//! block in work that is only the least so far (`Least`), and a premise
//! taken to hold (`Values::assume`). The one reader that answers
//! "not final" for them takes them back where it does
//! (`take_not_final`), so no reading around it rests on them. A reading is a
//! time on the clock of those notes (`ReadingStart`), and what it read is
//! what was noted since: so readings nest with nothing saved, and an
//! answer is kept with what its reading read (`reads_since`, `answers.rs`).
//!
//! **Each read held once.** A reading asks which refinements it read, a
//! set, and whether it went past a variable or read what is not final.
//! So each refinement is held once, at the time it was last noted, in a
//! list ordered by that time (`noted`): a note moves it to the end. A
//! reading's set is the refinements noted at or after its start, read
//! from the end of the list back to it, O(the refinements in the set). A
//! step past a variable is held as the time of the last one, and the
//! reads that are not final as the times of each, once since the last
//! place taken. Nothing grows with the count of reads: what the logs
//! hold is bounded by the refinements made, and the notes of what is not
//! final taken at distinct places.
//!
//! A reading ends with no event: the one around it is then the innermost,
//! and its set is what was noted since it began, which holds all that was
//! noted inside the one that ended, since that began later. Nothing is
//! done or merged at the end, which costs nothing. No reading loses a
//! read: a note only moves a refinement to a later time, still at or
//! after every start it was at or after; a refinement goes from the list
//! only where the attempt that made it is taken back (`back`), and a read
//! not final only where the trial that read it answers for it
//! (`take_not_final`), which no reading around them rests on.
//!
//! **Cells.** Whether a cell keeps what an opening found is a question
//! of what it read since it began (`keep_step`, `keep_weak_head`,
//! `keep_forced`), so the cells are written here, through the nodes, the
//! trail and the run that each write changes, which each function takes
//! by name. Its fields are private to this module (`Readings`), and so
//! are the refinements', which come into force and end here, through the
//! nodes, the trail and the answers they change (`enforce`, `lift`).

use crate::answers::{Kept, KeptAnswers, Reads};
use crate::cells::{Cell, Cells};
use crate::nodes::tables::Nodes;
use crate::nodes::tables::collect::Collection;
use crate::nodes::{Flexible, Local, Neutral, Refinement, Suspended};
use crate::region::Region;
use crate::value::Value;
use luminus_structures::Table;
use luminus_terms::Unknown;

#[derive(Clone, Copy, Debug)]
pub struct RefinementNode {
    /// The refinement this one was made under.
    parent: Option<Refinement>,
    gives: Gives,
    /// The time it was made on the clock of the notes: one made at or
    /// after a reading's start came into force inside the reading.
    made_at: u64,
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
/// force.
pub(crate) struct InForce {
    pub(crate) refinement: Refinement,
    trail: usize,
}

/// Where a refinement read stands in the list of those noted
/// (`Readings::noted`): the time it was last noted, and the ones noted
/// just before it and just after.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Noted {
    at: u64,
    before: Option<Refinement>,
    after: Option<Refinement>,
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
    failures: u32,
    /// The time on the clock of the notes (`Readings::clock`).
    at: u64,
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
    /// A refinement came into force (`Readings::refine`, `restore`).
    fn entered(&mut self);
    /// The innermost refinement in force ended (`Readings::restore`,
    /// `rollback`).
    fn lifted(&mut self);
    /// The rules stand at another position of the block
    /// (`Values::position_moved`).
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
pub struct FinalityMark(u64);

/// Where the unknowns a reading met stood (`Region::met_mark`): moved
/// into the one `unmet` that takes back those met since, or dropped
/// where they stay.
#[derive(Debug)]
#[must_use]
pub struct MetMark(usize);

/// What the readings in work read that may change, and the refinements
/// made and in force. Only this module writes them: a read is noted by
/// the one place that reads it, a refinement comes into force and ends
/// here, and a cell is kept only where what was read since its opening
/// began says it may be (`keep_step`).
pub(crate) struct Readings {
    /// How many times a read rested on the position: a member of the
    /// block in work was read, whose declaration and whether it unfolds
    /// follow where the rules stand (`State::declaration`). Read only by
    /// equality, through `reads_since`; an atomic count, since a read of
    /// a declaration borrows the region to read, and no other thread
    /// reads it.
    positional: std::sync::atomic::AtomicU64,
    /// How many times an opening read what may rest on a refinement: a
    /// variable a refinement defined, a cell a rule that compares
    /// filled, an answer kept under a refinement (`machine.rs`,
    /// `Pending::Opening`). Read only through `since` and `keeps`, by
    /// equality, so it is wide enough never to come back to a value.
    dependent: u64,
    /// How many times an opening went past a variable that has no value,
    /// at a place of the list of a call (`machine.rs`, `Pending::Piece`):
    /// the argument there was no piece, so the call unfolded, and a
    /// refinement that gives the variable a value may make it one, where
    /// the call does not unfold (`language/syntax.md`, When a definition
    /// unfolds). So what went past one holds until a refinement gives a
    /// variable a value: a step kept in a cell is listed
    /// (`passed_cells`), a weak head and a forced value are not kept, and
    /// an answer is not read under a refinement that came into force
    /// after it (`answers.rs`). Read by equality, as `dependent` is.
    passed: u64,
    /// The neutrals whose cell holds a step that went past a variable
    /// with no value, kept since a refinement last gave a variable a
    /// value: the next one empties their cells (`enforce`), and a step
    /// asked again under it is kept again. O(1) a cell, which is emptied
    /// once.
    passed_cells: Vec<Neutral>,
    /// Each unknown a read found unsolved where a rule needed its value,
    /// in the order met: one met again is noted again, since a reading
    /// that began between the two reads it too. It
    /// is written in one place, where evaluation gives back a value whose
    /// head is such an unknown (`State::force`, `machine`), so no rule
    /// notes one by hand; a reading reads it from where it began
    /// (`Check::rests_on`). A rollback leaves it: what an attempt given up
    /// read is what its answer, which leaves it, rests on; whoever drives
    /// the rules drops the unknowns the attempt made (`keep_met`), and
    /// empties it where no reading is open (`forget_met`). The rules'
    /// own run has no unknown and never writes it.
    met: Vec<Unknown>,
    /// The evidence of each member that failed a comparison found a side
    /// stuck on (`State::stuck_on_failure`), in the order found: a
    /// difference made by a reading that began before one rests on an
    /// error already said. Emptied where `met` is, and kept by a rollback
    /// as `met` is.
    failures: Vec<luminus_terms::Failed>,
    /// The time of the next note: each note of a refinement, a step past
    /// a variable or a read not final takes one, and a reading begins at
    /// one.
    clock: u64,
    /// Each refinement read, by its number, where it stands in the list
    /// of those noted, ordered by the time each was last noted; none for
    /// one not read. Emptied where `met` is.
    noted: Vec<Option<Noted>>,
    /// The refinement noted last, the end of the list.
    last_noted: Option<Refinement>,
    /// The time of the last step past a variable with no value.
    passed_at: Option<u64>,
    /// The times of the reads of what is not final, rising, one at most
    /// since the last place taken (`placed`).
    not_final_at: Vec<u64>,
    /// The time of the last place taken, a reading's start or a mark of
    /// what is not final: a read not final noted since is in the reach of
    /// every place, and is not noted again. Atomic, as `positional` is,
    /// since a mark is taken through a borrow that reads.
    placed: std::sync::atomic::AtomicU64,
    /// Every refinement made, each under the one it was made under.
    refinements: Table<RefinementNode>,
    /// Those in force, outermost first.
    in_force: Vec<InForce>,
}

/// A refinement, read by its handle. O(1).
impl std::ops::Index<Refinement> for Readings {
    type Output = RefinementNode;

    #[inline]
    fn index(&self, refinement: Refinement) -> &RefinementNode {
        &self.refinements[refinement.0]
    }
}

/// Where the readings stood at a mark of the region.
pub(crate) struct ReadingsMark {
    /// The refinement in force, which the region restores first
    /// (`Region::rollback`).
    refined: Option<Refinement>,
    refinements: usize,
    dependent: u64,
    passed: u64,
    passed_cells: usize,
}

impl ReadingsMark {
    /// The refinement in force at the mark.
    #[inline]
    pub(crate) fn refined(&self) -> Option<Refinement> {
        self.refined
    }
}

/// An attempt taken back leaves what it read read, as `met` is left, and
/// takes back the refinements it made: a read of one is a step of its own
/// work. The refinements in force are restored before (`restore`), since
/// ending one reads the trail and the nodes.
impl luminus_structures::Part for Readings {
    type Mark = ReadingsMark;

    fn mark(&mut self) -> ReadingsMark {
        let Self {
            positional: _,
            dependent,
            passed,
            passed_cells,
            met: _,
            failures: _,
            clock: _,
            noted: _,
            last_noted: _,
            passed_at: _,
            not_final_at: _,
            placed: _,
            refinements,
            in_force,
        } = self;
        ReadingsMark {
            refined: in_force.last().map(|in_force| in_force.refinement),
            refinements: refinements.len(),
            dependent: *dependent,
            passed: *passed,
            passed_cells: passed_cells.len(),
        }
    }

    fn keep(&mut self, _: ReadingsMark) {}

    fn back(&mut self, mark: ReadingsMark) {
        self.dependent = mark.dependent;
        self.passed = mark.passed;
        self.passed_cells.truncate(mark.passed_cells);
        // What was read stays read, as `met` does; a refinement the
        // attempt made is gone, and its number is made again: a read of
        // it was a step of the attempt's own work, which no reading
        // around rests on.
        for number in mark.refinements..self.noted.len() {
            let refinement = Refinement(luminus_structures::Id::from_index(number));
            self.unlink(refinement);
        }
        self.noted.truncate(mark.refinements);
        self.refinements.truncate(mark.refinements);
    }
}

impl Readings {
    pub(crate) fn new() -> Self {
        Self {
            positional: std::sync::atomic::AtomicU64::new(0),
            dependent: 0,
            passed: 0,
            passed_cells: Vec::new(),
            met: Vec::new(),
            failures: Vec::new(),
            clock: 0,
            noted: Vec::new(),
            last_noted: None,
            passed_at: None,
            not_final_at: Vec::new(),
            placed: std::sync::atomic::AtomicU64::new(0),
            refinements: Table::new(),
            in_force: Vec::new(),
        }
    }

    /// Nothing read, no refinement made.
    pub(crate) fn clear(&mut self) {
        self.positional
            .store(0, std::sync::atomic::Ordering::Relaxed);
        self.dependent = 0;
        self.passed = 0;
        self.passed_cells.clear();
        self.met.clear();
        self.forget_noted();
        self.refinements.truncate(0);
        self.in_force.clear();
    }

    /// Whether a refinement is in force, whose end may take back a cell
    /// written now (`cells.rs`). O(1).
    #[inline]
    pub(crate) fn refining(&self) -> bool {
        !self.in_force.is_empty()
    }

    /// How many cells that went past a variable are listed, where a run
    /// of the machine begins (`collect.rs`). O(1).
    pub(crate) fn passed_cells(&self) -> usize {
        self.passed_cells.len()
    }

    /// Asks again about every neutral listed from `position` on, as a
    /// collection renames or drops them. O(those neutrals).
    pub(crate) fn keep_passed_since(
        &mut self,
        position: usize,
        mut kept: impl FnMut(Neutral) -> Option<Neutral>,
    ) {
        let noted = position.min(self.passed_cells.len());
        let mut to = noted;
        for at in noted..self.passed_cells.len() {
            if let Some(neutral) = kept(self.passed_cells[at]) {
                self.passed_cells[to] = neutral;
                to += 1;
            }
        }
        self.passed_cells.truncate(to);
    }
}

/// What the rules read of the readings through the region.
impl Region {
    /// Where an opening begins (`Readings::since`).
    #[inline]
    #[must_use]
    pub fn since(&self) -> Since {
        self.readings.since()
    }

    /// Whether a reading that began at `start` read what may rest on a
    /// refinement. O(1).
    #[inline]
    #[must_use]
    pub fn read_refined_since(&self, start: ReadingStart) -> bool {
        self.readings.read_refined_since(start)
    }

    /// The deepest refinement in force a reading that began at `start`
    /// read (`Readings::read_under`).
    #[inline]
    #[must_use]
    pub fn read_under(&self, start: ReadingStart) -> ReadUnder {
        self.readings.read_under(start)
    }

    /// Where the reads that make an answer not final stand. O(1).
    #[inline]
    pub fn finality_mark(&self) -> FinalityMark {
        self.readings.finality_mark()
    }

    /// The unknowns met unsolved since a reading began. O(1).
    #[inline]
    #[must_use]
    pub fn met_since(&self, start: ReadingStart) -> &[Unknown] {
        self.readings.met_since(start)
    }

    /// The evidence of a member that failed a comparison found a side
    /// stuck on since a reading began (`Readings::failed_since`). O(1).
    #[inline]
    #[must_use]
    pub fn failed_since(&self, start: ReadingStart) -> Option<luminus_terms::Failed> {
        self.readings.failed_since(start)
    }

    /// Where the unknowns noted stand (`Readings::met_mark`). O(1).
    #[inline]
    pub fn met_mark(&self) -> MetMark {
        self.readings.met_mark()
    }

    /// Whether an unknown was noted since a mark. O(1).
    #[inline]
    #[must_use]
    pub fn met_past(&self, mark: &MetMark) -> bool {
        self.readings.met_past(mark)
    }

    /// The refinement in force, the innermost.
    #[inline]
    #[must_use]
    pub fn refined(&self) -> Option<Refinement> {
        self.readings.refined()
    }

    /// Whether a refinement is in force: none is always.
    #[inline]
    #[must_use]
    pub fn in_force(&self, refinement: Option<Refinement>) -> bool {
        self.readings.in_force(refinement)
    }

    /// Whether `inner` is `outer` or was made under it.
    #[inline]
    #[must_use]
    pub fn encloses(&self, outer: Option<Refinement>, inner: Option<Refinement>) -> bool {
        self.readings.encloses(outer, inner)
    }

    /// The variables defined by the refinements in force made under
    /// `since` and after it, the innermost first.
    #[inline]
    #[must_use]
    pub fn refined_under(&self, since: Option<Refinement>) -> Vec<Local> {
        self.readings.refined_under(since)
    }

    /// The variables whose values a reading that began at `start` read,
    /// each defined by a refinement in force (`Readings::read_variables`).
    #[inline]
    #[must_use]
    pub fn read_variables(&self, start: ReadingStart) -> Vec<Local> {
        self.readings.read_variables(start)
    }
}

impl Readings {
    /// Where an opening begins: what it reads from here on says whether
    /// what it finds is kept in a cell (`keep_step`, `keep_weak_head`).
    #[inline]
    pub(crate) fn since(&self) -> Since {
        Since {
            dependent: self.dependent,
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed),
            passed: self.passed,
        }
    }

    /// Where a reading begins (`ReadingStart`). O(1).
    #[inline]
    pub(crate) fn reading_starts(&mut self) -> ReadingStart {
        ReadingStart {
            dependent: self.dependent,
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed),
            met: self.met.len() as u32,
            failures: self.failures.len() as u32,
            at: self.place(),
        }
    }

    /// Whether a reading that began at `start` read what may rest on a
    /// refinement. O(1).
    #[inline]
    pub(crate) fn read_refined_since(&self, start: ReadingStart) -> bool {
        self.dependent != start.dependent
    }

    /// The deepest refinement in force a reading that began at `start`
    /// read. O(the refinements it read, each once, times those in force).
    #[inline]
    pub(crate) fn read_under(&self, start: ReadingStart) -> ReadUnder {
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
        let mut at = self.last_noted;
        while let Some(refinement) = at {
            let Some(noted) = self.noted[refinement.0.index()] else {
                break;
            };
            if noted.at < start.at {
                break;
            }
            at = noted.before;
            match self
                .in_force
                .iter()
                .position(|in_force| in_force.refinement == refinement)
            {
                Some(depth) => deepest = deepest.max(Some(depth)),
                None if self.refinements[refinement.0].made_at >= start.at => {}
                None => return None,
            }
        }
        Some(deepest)
    }

    /// The variables whose values a reading that began at `start` read:
    /// each defined by a refinement in force noted since it began. A
    /// refinement read where it is not known which variable was read
    /// counts as the innermost in force (`Readings::read_refined`). O(the
    /// refinements noted since, times those in force).
    pub(crate) fn read_variables(&self, start: ReadingStart) -> Vec<Local> {
        let mut read = Vec::new();
        let mut at = self.last_noted;
        while let Some(refinement) = at {
            let Some(noted) = self.noted[refinement.0.index()] else {
                break;
            };
            if noted.at < start.at {
                break;
            }
            at = noted.before;
            let in_force = self
                .in_force
                .iter()
                .any(|in_force| in_force.refinement == refinement);
            if let (true, Gives::Local(local, _)) = (in_force, self.refinements[refinement.0].gives)
            {
                read.push(local);
            }
        }
        read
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
            not_final: self.not_final_in(start.at),
        })
    }

    /// Notes a read of what is no final answer (`NotFinal`): a `Least`
    /// read, or a premise taken to hold. O(1).
    #[inline]
    pub(crate) fn read_not_final(&mut self) {
        let placed = self.placed.load(std::sync::atomic::Ordering::Relaxed);
        if self.not_final_at.last().is_none_or(|&at| at < placed) {
            let at = self.tick();
            self.not_final_at.push(at);
        }
    }

    /// Whether a read of what is no final answer was noted from `from`
    /// on. O(1).
    fn not_final_in(&self, from: u64) -> bool {
        self.not_final_at.last().is_some_and(|&at| at >= from)
    }

    /// Where the reads that make an answer not final stand
    /// (`take_not_final`). O(1).
    #[inline]
    pub(crate) fn finality_mark(&self) -> FinalityMark {
        FinalityMark(self.place())
    }

    /// The time of what is noted or made now, and the clock moved past
    /// it. O(1).
    #[inline]
    fn tick(&mut self) -> u64 {
        let at = self.clock;
        self.clock += 1;
        at
    }

    /// Takes a place on the clock, a reading's start or a mark: what is
    /// noted from here on is in its reach. O(1).
    #[inline]
    fn place(&self) -> u64 {
        self.placed
            .store(self.clock, std::sync::atomic::Ordering::Relaxed);
        self.clock
    }

    /// Whether a read of what is no final answer was noted since a mark,
    /// taken back: the caller answers "not final" for it, where a
    /// judgment is owed to the end of the block or a comparison reads its
    /// type again, so no reading around it rests on what it read. O(the
    /// reads taken back).
    pub(crate) fn take_not_final(&mut self, mark: FinalityMark) -> bool {
        let kept = self.not_final_at.partition_point(|&at| at < mark.0);
        let read = kept < self.not_final_at.len();
        self.not_final_at.truncate(kept);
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
    pub(crate) fn met_since(&self, start: ReadingStart) -> &[Unknown] {
        self.met.get(start.met as usize..).unwrap_or(&[])
    }

    /// Where the unknowns noted stand, for a trial of conversion to take
    /// back what it read (`unmet`), or to ask whether it met one
    /// (`met_past`). O(1).
    #[inline]
    pub(crate) fn met_mark(&self) -> MetMark {
        MetMark(self.met.len())
    }

    /// Whether an unknown was noted since a mark, or one noted before it
    /// was taken back. O(1).
    #[inline]
    #[must_use]
    pub(crate) fn met_past(&self, mark: &MetMark) -> bool {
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

    /// Notes a member that failed a comparison found a side stuck on.
    /// O(1).
    #[inline]
    pub(crate) fn met_failure(&mut self, failed: luminus_terms::Failed) {
        self.failures.push(failed);
    }

    /// The evidence of a member that failed found since a reading began.
    /// O(1).
    #[inline]
    pub(crate) fn failed_since(&self, start: ReadingStart) -> Option<luminus_terms::Failed> {
        self.failures.get(start.failures as usize).copied()
    }

    /// Forgets what was met: no reading is open, as at the head of a
    /// statement of whoever drives the rules.
    #[inline]
    pub(crate) fn forget_met(&mut self) {
        self.met.clear();
        self.failures.clear();
        self.forget_noted();
    }

    /// Forgets every read noted. O(the refinements noted).
    fn forget_noted(&mut self) {
        self.noted.clear();
        self.last_noted = None;
        self.passed_at = None;
        self.not_final_at.clear();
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
        self.unlink(refinement);
        let number = refinement.0.index();
        if self.noted.len() <= number {
            self.noted.resize(number + 1, None);
        }
        let at = self.tick();
        self.noted[number] = Some(Noted {
            at,
            before: self.last_noted,
            after: None,
        });
        if let Some(before) = self.last_noted
            && let Some(noted) = &mut self.noted[before.0.index()]
        {
            noted.after = Some(refinement);
        }
        self.last_noted = Some(refinement);
    }

    /// Takes a refinement out of the list of those noted, where it is
    /// in it. O(1).
    fn unlink(&mut self, refinement: Refinement) {
        let Some(Some(noted)) = self.noted.get(refinement.0.index()).copied() else {
            return;
        };
        if let Some(before) = noted.before
            && let Some(link) = &mut self.noted[before.0.index()]
        {
            link.after = noted.after;
        }
        match noted.after {
            Some(after) => {
                if let Some(link) = &mut self.noted[after.0.index()] {
                    link.before = noted.before;
                }
            }
            None => self.last_noted = noted.before,
        }
        self.noted[refinement.0.index()] = None;
    }

    /// Notes that an opening went past a variable that has no value, at
    /// a place of the list of a call (`passed`). O(1).
    pub(crate) fn passed_a_variable(&mut self) {
        self.passed += 1;
        self.passed_at = Some(self.tick());
    }

    /// Whether an opening that began at `since` went past a variable that
    /// has no value (`passed`). O(1).
    pub(crate) fn passed_since(&self, since: Since) -> bool {
        self.passed != since.passed
    }

    /// Whether a reading that began at `start` went past a variable that
    /// has no value (`passed`). O(1).
    pub(crate) fn passed_in(&self, start: ReadingStart) -> bool {
        self.passed_at.is_some_and(|at| at >= start.at)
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
    pub(crate) fn refined(&self) -> Option<Refinement> {
        self.in_force.last().map(|in_force| in_force.refinement)
    }

    /// Whether a refinement is in force: none is always. O(the refinements
    /// in force).
    #[inline]
    pub(crate) fn in_force(&self, refinement: Option<Refinement>) -> bool {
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
    pub(crate) fn encloses(&self, outer: Option<Refinement>, inner: Option<Refinement>) -> bool {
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
    pub(crate) fn refined_under(&self, since: Option<Refinement>) -> Vec<Local> {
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
        nodes: &mut Nodes,
        cells: &mut Cells,
        answers: &mut KeptAnswers,
        beside: &mut dyn Follows,
    ) -> Refinement {
        let made_at = self.tick();
        let refinement = Refinement(self.refinements.push(RefinementNode {
            parent: self.refined(),
            gives: Gives::Rule(rule),
            made_at,
        }));
        self.enforce(refinement, nodes, cells, answers, beside);
        refinement
    }

    /// Defines a variable for what is checked from here to the `restore`
    /// that ends it. O(1).
    #[inline]
    pub(crate) fn refine(
        &mut self,
        local: Local,
        value: Value,
        nodes: &mut Nodes,
        cells: &mut Cells,
        answers: &mut KeptAnswers,
        beside: &mut dyn Follows,
    ) -> Refinement {
        let made_at = self.tick();
        let refinement = Refinement(self.refinements.push(RefinementNode {
            parent: self.refined(),
            gives: Gives::Local(local, value),
            made_at,
        }));
        self.enforce(refinement, nodes, cells, answers, beside);
        refinement
    }

    fn enforce(
        &mut self,
        refinement: Refinement,
        nodes: &mut Nodes,
        cells: &mut Cells,
        answers: &mut KeptAnswers,
        beside: &mut dyn Follows,
    ) {
        if let Gives::Local(local, value) = self.refinements[refinement.0].gives {
            nodes.define(local, value);
            // A step past a variable with no value may not be taken where
            // the variable has one: each is taken again if asked.
            for neutral in std::mem::take(&mut self.passed_cells) {
                nodes.forget_passed(neutral);
            }
        }
        self.in_force.push(InForce {
            refinement,
            trail: cells.position(),
        });
        answers.enter();
        beside.entered();
    }

    /// Ends the innermost refinement in force: its variable has no value,
    /// and what read it is forgotten: the cells through the variable, and
    /// the answers that live in it (`answers.rs`).
    fn lift(
        &mut self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        answers: &mut KeptAnswers,
        beside: &mut dyn Follows,
    ) {
        let Some(in_force) = self.in_force.pop() else {
            return;
        };
        if let Gives::Local(local, _) = self.refinements[in_force.refinement.0].gives {
            nodes.undefine(local);
        }
        for cell in cells.since(in_force.trail) {
            if let Cell::Unfolded(neutral) = *cell {
                nodes.forget_refined(neutral);
            }
        }
        cells.lifted(in_force.trail);
        answers.lift();
        beside.lifted();
    }

    /// The trail was taken back to `end` (`Region::rollback`). A
    /// refinement in force since before the mark began at or before it,
    /// but one ended and put in force again after the mark (`restore`)
    /// began where the trail then ended, past it: it begins at `end`, so
    /// each cell written under it from here is on its part of the trail
    /// and is forgotten where it ends (`lift`). O(the refinements that
    /// began past `end`), the innermost last in force and latest begun.
    pub(crate) fn trail_taken_back(&mut self, end: usize) {
        for in_force in self.in_force.iter_mut().rev() {
            if in_force.trail <= end {
                break;
            }
            in_force.trail = end;
        }
    }

    /// Makes the refinements in force those on the way to `to`: the ones
    /// down to the first the two ways share are ended, and those of the
    /// other come into force again. O(the refinements between the two),
    /// beside what ending one forgets.
    pub(crate) fn restore(
        &mut self,
        to: Option<Refinement>,
        nodes: &mut Nodes,
        cells: &mut Cells,
        answers: &mut KeptAnswers,
        beside: &mut dyn Follows,
    ) {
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
                _ => self.lift(nodes, cells, answers, beside),
            }
        }
        for refinement in entered.into_iter().rev() {
            self.enforce(refinement, nodes, cells, answers, beside);
        }
    }

    /// Keeps a neutral opened one step, found since `since`, where
    /// nothing read since rests on the position, which a cell outlives.
    /// Where it read a refinement in force, a reader rests on the
    /// refinements in force and the cell goes where the innermost ends
    /// (`lift`), as a value a rule computed does (`keep_computed`); and
    /// where it went past a variable with no value, the cell goes where
    /// a refinement gives one (`passed`). Whether it was kept. The one way
    /// evaluation writes the step of a cell.
    #[inline]
    pub(crate) fn keep_step(
        &mut self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        neutral: Neutral,
        value: Value,
        since: Since,
    ) -> bool {
        if self.positional.load(std::sync::atomic::Ordering::Relaxed) != since.positional {
            return false;
        }
        let rests = self.dependent != since.dependent;
        let refined = rests && !self.in_force.is_empty();
        self.write_cell(nodes, cells, collection, neutral, value, false);
        if self.passed_since(since) {
            nodes.note_passed(neutral);
            self.passed_cells.push(neutral);
        }
        nodes.note_step(neutral, rests, refined);
        true
    }

    /// `keep_weak_head` for an opening that is the reading that began at
    /// `start`, which notes a step past a variable among its reads
    /// (`passed_in`).
    #[inline]
    pub(crate) fn keep_read_weak_head(
        &self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        neutral: Neutral,
        value: Value,
        start: ReadingStart,
    ) -> bool {
        let since = Since {
            dependent: start.dependent,
            positional: start.positional,
            passed: self.passed,
        };
        !self.passed_in(start)
            && self.keep_weak_head(nodes, cells, collection, neutral, value, since)
    }

    /// Keeps the weak head of a neutral in place of its one step, found
    /// since `since`: a value that is no neutral, with nothing read
    /// since that rests on a refinement. Whether it was kept. The one
    /// way evaluation writes a weak head into a cell.
    #[inline]
    pub(crate) fn keep_weak_head(
        &self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        neutral: Neutral,
        value: Value,
        since: Since,
    ) -> bool {
        let keeps = crate::nodes::is_whole(value) && self.keeps(since) && !self.passed_since(since);
        if keeps && nodes[neutral].unfolded != Some(value) {
            self.write_cell(nodes, cells, collection, neutral, value, true);
        }
        keeps
    }

    /// Keeps what a rule that compares computed a neutral to, found since
    /// `since`, for as long as what it read holds, as a step is kept
    /// (`keep_step`); nothing is kept where it went past a variable with
    /// no value. O(1).
    #[inline]
    pub(crate) fn keep_computed(
        &mut self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        neutral: Neutral,
        value: Value,
        since: Since,
    ) {
        if !self.passed_since(since) {
            self.keep_step(nodes, cells, collection, neutral, value, since);
        }
    }

    /// Keeps what a rule that compares opened a neutral to, found since
    /// `since`: a cell that rests on the refinements in force wherever it
    /// is read, where nothing read since rests on the position, which a
    /// cell outlives (`keeps`).
    #[inline]
    pub(crate) fn unfold_compared(
        &self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        neutral: Neutral,
        value: Value,
        since: Since,
    ) {
        if self.positional.load(std::sync::atomic::Ordering::Relaxed) == since.positional
            && !self.passed_since(since)
        {
            self.write_cell(nodes, cells, collection, neutral, value, false);
            nodes.note_step(neutral, true, false);
        }
    }

    /// Gives a cell the weak head another cell on its way already holds,
    /// or gives back the one it held: nothing is read, so nothing rests
    /// on a refinement that the cell it came from did not.
    #[inline]
    pub(crate) fn give_weak_head(
        &self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        neutral: Neutral,
        value: Value,
    ) {
        self.write_cell(nodes, cells, collection, neutral, value, true);
    }

    fn write_cell(
        &self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        neutral: Neutral,
        value: Value,
        whole: bool,
    ) {
        nodes.write_unfolded(neutral, value, whole);
        self.wrote(cells, collection, Cell::Unfolded(neutral));
    }

    /// Keeps the value of a suspension, found since `since`, where
    /// nothing read since rests on a refinement or the position: the
    /// suspension is the one value of its term in its environment
    /// wherever it is read (`suspended`), which may be under no
    /// refinement and at another position. Whether it was kept. The one
    /// way evaluation writes a forced cell.
    #[inline]
    pub(crate) fn keep_forced(
        &self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        suspended: Suspended,
        value: Value,
        since: Since,
    ) -> bool {
        let keeps = self.keeps(since) && !self.passed_since(since);
        if keeps {
            nodes.write_forced(suspended, value);
            self.wrote(cells, collection, Cell::Forced(suspended));
        }
        keeps
    }

    /// Writes the solution of an unknown into its cell. O(1).
    #[inline]
    pub(crate) fn solve(
        &self,
        nodes: &mut Nodes,
        cells: &mut Cells,
        collection: &mut Collection,
        flexible: Flexible,
        value: Value,
    ) {
        nodes.write_solved(flexible, value);
        self.wrote(cells, collection, Cell::Solved(flexible));
    }

    /// Notes a cell that was written: for a checkpoint or a refinement to take it back, and,
    /// where the node is older than the run in work, for a collection
    /// to find what it holds.
    fn wrote(&self, cells: &mut Cells, collection: &mut Collection, cell: Cell) {
        cells.wrote(cell, self.refining());
        collection.wrote_cell(cell);
    }
}
