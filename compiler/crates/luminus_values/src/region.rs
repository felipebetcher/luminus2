//! The region of one check, which holds its values, and what the rules
//! may change of it (`Values`).
//!
//! **Space.** What a run of the machine of evaluation made and nothing
//! reaches is dropped while it runs and when it ends (`collect.rs`), so
//! the region holds what the rules made outside the machine, what each
//! run gave back or wrote into a cell, and, while a run is in work,
//! what its stack holds: the steps of evaluation do not count, and
//! `Limits::space` bounds the bytes. A member mentioned under one
//! reading is one value (`mentions`), so the body of a definition is held
//! once. What
//! the rules made outside a run is released when the check ends, when
//! the region is cleared whole and keeps its memory, and by `rollback`,
//! for a comparison that is given up: it empties every cell written
//! since its mark and forgets every answer kept since, which both name
//! values past the mark.
//!
//! Time: O(1) for each value made, each cell written and each read by
//! handle; a rollback, the cells written and the answers kept since its
//! mark; a clear, what the region held.
//!
//! tidy(tests_variant Value): the region of the crate of values, which reads the kind of each
//! value it holds
//! tidy(tests_variant Elimination): the region, which makes and reads the neutrals it holds

use crate::answers::{Kept, KeptAnswers, KeptAnswersMark};
use crate::cells::{Cell, Cells, CellsMark};
use crate::environment::{Arguments, Environment, Mention};
use crate::levels::{Found, Level, LevelTables, LevelsMark};
use crate::nodes::collect::{Collection, CollectionMark};
use crate::nodes::{
    Ap, ApNode, Cast, CastNode, Closure, ClosureNode, Constructed, ConstructedNode, Elimination,
    Flexible, FlexibleNode, Frame, FrameNode, Head, Instance, InstanceNode, Literal, LiteralNode,
    Local, LocalNode, LocalsMade, Magnitude, Neutral, NeutralNode, Origin, Over, Refinement, Rigid,
    RigidNode, RowNode, Suspended, SuspensionNode, Tuple, TupleNode, Words,
};
use crate::nodes::{Nodes, NodesMark};
use crate::readings::{
    FinalityMark, Follows, InForce, MetMark, ReadingStart, RefinementNode, RestedOn, RuleInForce,
    Since,
};
use crate::reads::TermReadsKept;
use crate::value::Value;
use luminus_structures::Part as _;
use luminus_structures::Table;
use luminus_terms::Unknown;

/// The storage of the values of one check. It is handed from one check to
/// the next, cleared, so that its memory is asked for once.
pub struct Region {
    /// The nodes of the values, by table (`nodes.rs`).
    pub(crate) nodes: Nodes,
    /// The levels read and the `max`es found (`levels.rs`).
    pub(crate) levels: LevelTables,
    /// What evaluation keeps of the neutrals (`answers.rs`).
    pub(crate) answers: KeptAnswers,
    /// What each term asked reads of its environment (`reads.rs`).
    pub(crate) term_reads: TermReadsKept,
    /// The cells written that a mark or a refinement may take back
    /// (`cells.rs`).
    pub(crate) cells: Cells,
    /// The run of the machine in work and what it wrote into older
    /// values (`collect.rs`).
    pub(crate) collection: Collection,
    /// How many times a read rested on the position: a member of the
    /// block in work was read, whose declaration and whether it unfolds
    /// follow where the rules stand (`State::declaration`). Read only by
    /// equality, through `reads_since`; an atomic count, since a read of
    /// a declaration borrows the region to read, and no other thread
    /// reads it.
    pub(crate) positional: std::sync::atomic::AtomicU64,
    /// How many times an opening read what may rest on a refinement: a
    /// variable a refinement defined, a cell a rule that compares
    /// filled, an answer kept under a refinement (`machine.rs`,
    /// `Pending::Opening`). Read only through `since` and `keeps`, by
    /// equality, so it is wide enough never to come back to a value.
    pub(crate) dependent: u64,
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
    pub(crate) passed: u64,
    /// The neutrals whose cell holds a step that went past a variable
    /// with no value, kept since a refinement last gave a variable a
    /// value: the next one empties their cells (`enforce`), and a step
    /// asked again under it is kept again. O(1) a cell, which is emptied
    /// once.
    pub(crate) passed_cells: Vec<Neutral>,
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
    pub(crate) met: Vec<Unknown>,
    /// What each read that rests on a refinement rested on, in the order
    /// read, and each step past a variable with no value (`passed`). A
    /// reading reads it from where it began (`read_under`,
    /// `reads_since`), and it is emptied where `met` is.
    pub(crate) refined_reads: Vec<RestedOn>,
    /// Where the latest reading began in `refined_reads`. A read of the
    /// refinement noted last is noted again where that note stands
    /// before it: every reading open began there or before, so none
    /// misses a read, and one read again in a row inside them all is
    /// noted once.
    pub(crate) latest_reading: u32,
    /// Every refinement made, each under the one it was made under.
    pub(crate) refinements: Table<RefinementNode>,
    /// Those in force, outermost first.
    pub(crate) in_force: Vec<InForce>,
}

macro_rules! read_by_handle {
    ($($handle:ident => $node:ident),* $(,)?) => {
        $(
            /// A node of the region, read by its handle. O(1).
            impl std::ops::Index<$handle> for Region {
                type Output = $node;

                #[inline]
                fn index(&self, handle: $handle) -> &$node {
                    &self.nodes[handle]
                }
            }
        )*
    };
}

read_by_handle!(
    Closure => ClosureNode,
    Rigid => RigidNode,
    Tuple => TupleNode,
    Constructed => ConstructedNode,
    Local => LocalNode,
    Neutral => NeutralNode,
    Suspended => SuspensionNode,
    Flexible => FlexibleNode,
    Cast => CastNode,
    Over => RowNode,
    Ap => ApNode,
    Literal => LiteralNode,
    Frame => FrameNode,
    Instance => InstanceNode,
);

/// A refinement of the region, read by its handle. O(1).
impl std::ops::Index<Refinement> for Region {
    type Output = RefinementNode;

    #[inline]
    fn index(&self, refinement: Refinement) -> &RefinementNode {
        &self.refinements[refinement.0]
    }
}

/// The state of a region to come back to (`Typing::mark_whole`), moved
/// into the one `rollback` or `commit` that ends it.
#[must_use]
pub struct RegionMark {
    nodes: NodesMark,
    levels: LevelsMark,
    answers: KeptAnswersMark,
    refined_reads: usize,
    cells: CellsMark,
    dependent: u64,
    passed: u64,
    passed_cells: usize,
    refined: Option<Refinement>,
    refinements: usize,
    collection: CollectionMark,
}

/// What the rules may change of the region: the values they make, the
/// refinements they put in force and end, the answers they keep and
/// what a reading rested on, and the marks of a check. Every other
/// change of the region is evaluation's own; the rules read the region
/// whole (`State::region`) and change it only through this
/// (`State::values`). Each method is the region's own, given here.
pub struct Values<'r>(pub(crate) &'r mut Region);

impl Values<'_> {
    /// A frame of `count` values, each to be given once, inside `parent`.
    #[inline]
    pub fn frame(&mut self, parent: Environment, count: usize) -> Frame {
        self.0.nodes.frame(parent, count)
    }

    /// A closure: a term with the environment it is read in.
    #[inline]
    pub fn closure(&mut self, closure: ClosureNode) -> Closure {
        self.0.nodes.closure(closure)
    }

    /// A new variable of a type.
    #[inline]
    pub fn local(&mut self, type_: Value) -> Local {
        self.0.nodes.local(type_)
    }

    /// A run of `count` values, each to be given once. The values are a
    /// table indexed by 32 bits, as every table of the region is
    /// (`luminus_structures::Id`), and stop as they do past it.
    #[inline]
    pub fn reserve(&mut self, count: usize) -> Arguments {
        self.0.nodes.reserve(count)
    }

    /// Gives the value at a position of a run reserved (`reserve`).
    ///
    /// # Panics
    ///
    /// Past the end of the run, as an index past the end of a slice.
    #[inline]
    pub fn give(&mut self, run: Arguments, position: u32, value: impl Into<Value>) {
        self.0.give(run, position, value.into());
    }

    /// Gives the value at a position of a frame (`frame`): the binder
    /// opened there.
    #[inline]
    pub fn give_in_frame(&mut self, frame: Frame, position: u32, value: impl Into<Value>) {
        self.0.give_in_frame(frame, position, value.into());
    }

    /// A tuple over a run of values.
    #[inline]
    pub fn tuple(&mut self, fields: Arguments) -> Value {
        self.0.nodes.tuple(fields)
    }

    /// Notes that a premise that is no judgment was taken to hold: an
    /// answer that rests on it is no final answer. O(1).
    #[inline]
    pub fn assume(&mut self) {
        self.0.read_not_final()
    }

    /// Notes a read of what is no final answer (`Least::noted`). O(1).
    #[inline]
    pub(crate) fn read_not_final(&mut self) {
        self.0.read_not_final()
    }

    /// Whether a read of what is no final answer was noted since a mark,
    /// taken back (`readings.rs`, `take_not_final`).
    #[inline]
    pub fn take_not_final(&mut self, mark: FinalityMark) -> bool {
        self.0.take_not_final(mark)
    }

    /// Takes back the unknowns noted since a mark: a trial of
    /// conversion given up, whose reads no answer rests on.
    #[inline]
    pub fn unmet(&mut self, mark: MetMark) {
        self.0.unmet(mark)
    }

    /// An answer kept, once the reading in work is told what it rested
    /// on: the refinement it lives in, the position, and the unknowns a
    /// waiting answer hangs on. The one way a kept answer is read.
    #[inline]
    pub fn answer<V>(&mut self, kept: Kept<V>) -> V {
        self.0.answer(kept)
    }

    /// Gives a local the value it is bound to, or none. O(1).
    #[inline]
    pub fn set_value(&mut self, local: Local, value: Option<Value>) {
        self.0.nodes.set_value(local, value)
    }

    /// Says where a local comes from, which says how it is held. O(1).
    #[inline]
    pub fn set_origin(&mut self, local: Local, origin: Origin) {
        self.0.nodes.set_origin(local, origin)
    }

    /// Where a reading begins (`ReadingStart`). O(1).
    #[inline]
    pub fn reading_starts(&mut self) -> ReadingStart {
        self.0.reading_starts()
    }

    #[inline]
    pub fn neutral(
        &mut self,
        head: Head,
        of: Option<Neutral>,
        elimination: Option<Elimination>,
    ) -> Value {
        self.0.nodes.neutral(head, of, elimination)
    }

    /// An address or a token of the checker's memory, of a type.
    #[inline]
    pub fn allocated(&mut self, type_: Value) -> Local {
        self.0.nodes.allocated(type_)
    }

    /// A new row of an equality of types. O(1).
    #[inline]
    pub fn row(&mut self, node: RowNode) -> Over {
        self.0.nodes.row(node)
    }

    /// A found level some steps up.
    ///
    /// # Errors
    ///
    /// `Bound` where the steps of a part pass what a count holds.
    #[inline]
    pub fn raised(&mut self, found: Found, steps: u32) -> Result<Found, crate::limits::Wrong> {
        self.0.levels.raised(found, steps)
    }

    #[inline]
    pub fn literal(&mut self, literal: LiteralNode) -> Value {
        self.0.nodes.literal(literal)
    }

    /// The `max` of found levels.
    #[inline]
    pub fn highest(&mut self, founds: &[Found]) -> Found {
        self.0.levels.highest(founds)
    }

    /// Says which binder the writer opened for a local. O(1).
    #[inline]
    pub fn set_level(&mut self, local: Local, level: luminus_terms::BinderLevel) {
        self.0.nodes.set_level(local, level)
    }

    /// A frame over a run of values that are in the region already.
    #[inline]
    pub fn frame_over(&mut self, parent: Environment, values: Arguments) -> Frame {
        self.0.nodes.frame_over(parent, values)
    }

    /// The found level of these parts: one part for each level, the one
    /// that is highest, and no part the others stand above.
    #[inline]
    pub fn found(&mut self, parts: Vec<(Option<Level>, u32)>) -> Found {
        self.0.levels.found(parts)
    }

    /// Forgets what was met: no reading is open, as at the head of a
    /// statement of whoever drives the rules.
    #[inline]
    pub fn forget_met(&mut self) {
        self.0.forget_met()
    }

    /// A new binding: a local of a type that has a value.
    #[inline]
    pub fn binding(&mut self, type_: Value, value: Value) -> Local {
        self.0.nodes.binding(type_, value)
    }

    /// Makes the refinements in force those on the way to `to`: the ones
    /// down to the first the two ways share are ended, and those of the
    /// other come into force again. O(the refinements between the two),
    /// beside what ending one forgets.
    #[inline]
    pub fn restore(&mut self, to: Option<Refinement>, beside: &mut dyn Follows) {
        self.0.restore(to, beside)
    }

    /// Defines a variable for what is checked from here to the `restore`
    /// that ends it. O(1).
    #[inline]
    pub fn refine(&mut self, local: Local, value: Value, beside: &mut dyn Follows) -> Refinement {
        self.0.refine(local, value, beside)
    }

    /// Puts a rule of computation in force for what is computed from here
    /// to the `restore` that ends it. O(1).
    #[inline]
    pub fn put_in_force(&mut self, rule: RuleInForce, beside: &mut dyn Follows) -> Refinement {
        self.0.put_in_force(rule, beside)
    }

    /// Whether a rule of computation is in force; an answer that reads it
    /// lives in the refinement that puts it in force. O(the refinements in
    /// force).
    #[inline]
    pub fn rule_in_force(&mut self, rule: RuleInForce) -> bool {
        self.0.rule_in_force(rule)
    }

    /// Keeps what a rule that compares opened a neutral to, found since
    /// `since`: a cell that rests on the refinements in force wherever it
    /// is read, where nothing read since rests on the position, which a
    /// cell outlives (`keeps`).
    #[inline]
    pub fn unfold_compared(&mut self, neutral: Neutral, value: Value, since: Since) {
        self.0.unfold_compared(neutral, value, since)
    }

    /// Keeps what a rule that compares computed a neutral to, found since
    /// `since`, for as long as what it read holds (`Region::keep_computed`).
    #[inline]
    pub fn keep_computed(&mut self, neutral: Neutral, value: Value, since: Since) {
        self.0.keep_computed(neutral, value, since)
    }

    /// Says that the rules stand at another position of the block: the
    /// answers that read a member of the block in work go, since its
    /// declaration and whether it unfolds may not be the same
    /// (`termination.rs`), and so do the positions conversion skips,
    /// which are read off members by their key alone. O(those answers).
    #[inline]
    pub fn position_moved(&mut self, beside: &mut dyn Follows) {
        self.0.position_moved(beside)
    }

    /// What an elimination gives through a spine, where it is kept and
    /// read nothing that changed since (`answers.rs`); the reading in
    /// work rests on what it rested on. O(1) expected.
    #[inline]
    pub fn kept_through(
        &mut self,
        neutral: Neutral,
        unsolved: impl Fn(Unknown) -> bool,
    ) -> Option<Value> {
        self.0.kept_through(neutral, unsolved)
    }

    /// Keeps of what was met the unknowns `keep` answers for: those that
    /// outlive an attempt given up. O(what was met).
    #[inline]
    pub fn keep_met(&mut self, keep: impl Fn(Unknown) -> bool) {
        self.0.keep_met(keep)
    }

    /// A value of the type `from` seen at the type `to`: the value itself
    /// where the two types are one value of the region.
    #[inline]
    pub fn cast(&mut self, node: CastNode) -> Value {
        self.0.nodes.cast(node)
    }

    /// From here to the matching `rollback` or `commit`, each cell
    /// written is noted. O(the refinements in force and what the
    /// bindings in work lean on). Every field is named: what grows is
    /// kept by its length and the trail, the answers by their marks
    /// (`answers.rs`), a count by its value, and what each term reads of
    /// its environment (`term_reads`), which its key alone says, is left
    /// to grow.
    #[inline]
    pub fn checkpoint(&mut self) -> RegionMark {
        self.0.checkpoint()
    }

    /// Brings the region back to a checkpoint: O(1) for each cell written
    /// and each answer kept since, and the values made since are released.
    /// The refinements in force are those of the checkpoint again, first,
    /// since ending one forgets what was found under it.
    #[inline]
    pub fn rollback(&mut self, mark: RegionMark, beside: &mut dyn Follows) {
        self.0.rollback(mark, beside)
    }

    /// Keeps what was done since a checkpoint.
    #[inline]
    pub fn commit(&mut self, mark: RegionMark) {
        self.0.commit(mark)
    }
}

impl Region {
    /// The member a neutral's head calls, by its mention: a definition,
    /// or a member with no body at its arguments; none for any other
    /// head. O(1).
    #[must_use]
    pub fn member_called(&self, head: Head) -> Option<Mention> {
        match head {
            Head::Definition(mention) => Some(mention),
            Head::Member(rigid) => Some(self[rigid].mention()),
            Head::Local(_)
            | Head::Unknown(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Unopened(_)
            | Head::Join(..) => None,
        }
    }

    #[must_use]
    pub fn new() -> Self {
        Self {
            nodes: Nodes::new(),
            levels: LevelTables::new(),
            answers: KeptAnswers::new(),
            term_reads: TermReadsKept::new(),
            cells: Cells::new(),
            collection: Collection::new(),
            positional: std::sync::atomic::AtomicU64::new(0),
            dependent: 0,
            passed: 0,
            passed_cells: Vec::new(),
            met: Vec::new(),
            refined_reads: Vec::new(),
            latest_reading: 0,
            refinements: Table::new(),
            in_force: Vec::new(),
        }
    }

    /// Drops every value and keeps the memory.
    pub(crate) fn clear(&mut self) {
        self.nodes.clear();
        self.answers.clear();
        self.levels.clear();
        self.term_reads.clear();
        self.cells.clear();
        self.collection.clear();
        self.positional
            .store(0, std::sync::atomic::Ordering::Relaxed);
        self.dependent = 0;
        self.passed = 0;
        self.passed_cells.clear();
        self.met.clear();
        self.refined_reads.clear();
        self.latest_reading = 0;
        self.refinements.truncate(0);
        self.in_force.clear();
    }

    /// From here to the matching `rollback` or `commit`, each cell
    /// written is noted. O(the refinements in force and what the
    /// bindings in work lean on). Every field is named: what grows is
    /// kept by its length and the trail, the answers by their marks
    /// (`answers.rs`), a count by its value, and what each term reads of
    /// its environment (`term_reads`), which its key alone says, is left
    /// to grow.
    fn checkpoint(&mut self) -> RegionMark {
        let Self {
            nodes,
            levels,
            answers,
            term_reads: _,
            cells,
            collection,
            positional: _,
            dependent,
            passed,
            passed_cells,
            met: _,
            refined_reads,
            latest_reading: _,
            refinements,
            in_force: _,
        } = self;
        RegionMark {
            nodes: nodes.mark(),
            levels: levels.mark(),
            answers: answers.mark(),
            refined_reads: refined_reads.len(),
            cells: cells.mark(),
            dependent: *dependent,
            passed: *passed,
            passed_cells: passed_cells.len(),
            refined: self.in_force.last().map(|in_force| in_force.refinement),
            refinements: refinements.len(),
            collection: collection.mark(),
        }
    }

    /// Brings the region back to a checkpoint: O(1) for each cell written
    /// and each answer kept since, and the values made since are released.
    /// The refinements in force are those of the checkpoint again, first,
    /// since ending one forgets what was found under it.
    fn rollback(&mut self, mark: RegionMark, beside: &mut dyn Follows) {
        self.restore(mark.refined, beside);
        for cell in self.cells.taken_back(&mark.cells) {
            self.nodes.empty(cell);
        }
        self.nodes.back(mark.nodes);
        self.levels.back(mark.levels);
        self.answers.back(mark.answers);
        self.dependent = mark.dependent;
        self.passed = mark.passed;
        self.passed_cells.truncate(mark.passed_cells);
        // What was read stays read, as `met` does; a refinement the
        // attempt made is gone, and its number is made again.
        let from = mark.refined_reads.min(self.refined_reads.len());
        for read in &mut self.refined_reads[from..] {
            if let RestedOn::Refinement(refinement) = *read
                && refinement.0.index() >= mark.refinements
            {
                *read = RestedOn::GivenUp;
            }
        }
        self.refinements.truncate(mark.refinements);
        self.collection.back(mark.collection);
        self.cells.end(mark.cells, !self.in_force.is_empty());
    }

    /// Keeps what was done since a checkpoint.
    #[inline]
    fn commit(&mut self, mark: RegionMark) {
        self.cells.end(mark.cells, !self.in_force.is_empty());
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
    pub(crate) fn keep_step(&mut self, neutral: Neutral, value: Value, since: Since) -> bool {
        if self.positional.load(std::sync::atomic::Ordering::Relaxed) != since.positional {
            return false;
        }
        let rests = self.dependent != since.dependent;
        let refined = rests && !self.in_force.is_empty();
        self.write_cell(neutral, value, false);
        if self.passed_since(since) {
            self.nodes.note_passed(neutral);
            self.passed_cells.push(neutral);
        }
        self.nodes.note_step(neutral, rests, refined);
        true
    }

    /// `keep_weak_head` for an opening that is the reading that began at
    /// `start`, which notes a step past a variable among its reads
    /// (`passed_in`).
    #[inline]
    pub(crate) fn keep_read_weak_head(
        &mut self,
        neutral: Neutral,
        value: Value,
        start: ReadingStart,
    ) -> bool {
        let since = Since {
            dependent: start.dependent,
            positional: start.positional,
            passed: self.passed,
        };
        !self.passed_in(start) && self.keep_weak_head(neutral, value, since)
    }

    /// Keeps the weak head of a neutral in place of its one step, found
    /// since `since`: a value that is no neutral, with nothing read
    /// since that rests on a refinement. Whether it was kept. The one
    /// way evaluation writes a weak head into a cell.
    #[inline]
    pub(crate) fn keep_weak_head(&mut self, neutral: Neutral, value: Value, since: Since) -> bool {
        let keeps = crate::nodes::is_whole(value) && self.keeps(since) && !self.passed_since(since);
        if keeps && self[neutral].unfolded != Some(value) {
            self.write_cell(neutral, value, true);
        }
        keeps
    }

    /// Keeps what a rule that compares computed a neutral to, found since
    /// `since`, for as long as what it read holds, as a step is kept
    /// (`keep_step`); nothing is kept where it went past a variable with
    /// no value. O(1).
    #[inline]
    fn keep_computed(&mut self, neutral: Neutral, value: Value, since: Since) {
        if !self.passed_since(since) {
            self.keep_step(neutral, value, since);
        }
    }

    /// Keeps what a rule that compares opened a neutral to, found since
    /// `since`: a cell that rests on the refinements in force wherever it
    /// is read, where nothing read since rests on the position, which a
    /// cell outlives (`keeps`).
    #[inline]
    fn unfold_compared(&mut self, neutral: Neutral, value: Value, since: Since) {
        if self.positional.load(std::sync::atomic::Ordering::Relaxed) == since.positional
            && !self.passed_since(since)
        {
            self.write_cell(neutral, value, false);
            self.nodes.note_step(neutral, true, false);
        }
    }

    /// Gives a cell the weak head another cell on its way already holds,
    /// or gives back the one it held: nothing is read, so nothing rests
    /// on a refinement that the cell it came from did not.
    #[inline]
    pub(crate) fn give_weak_head(&mut self, neutral: Neutral, value: Value) {
        self.write_cell(neutral, value, true);
    }

    fn write_cell(&mut self, neutral: Neutral, value: Value, whole: bool) {
        self.nodes.write_unfolded(neutral, value, whole);
        self.wrote(Cell::Unfolded(neutral));
    }

    /// Keeps the value of a suspension, found since `since`, where
    /// nothing read since rests on a refinement or the position: the
    /// suspension is the one value of its term in its environment
    /// wherever it is read (`suspended`), which may be under no
    /// refinement and at another position. Whether it was kept. The one
    /// way evaluation writes a forced cell.
    #[inline]
    pub(crate) fn keep_forced(&mut self, suspended: Suspended, value: Value, since: Since) -> bool {
        let keeps = self.keeps(since) && !self.passed_since(since);
        if keeps {
            self.nodes.write_forced(suspended, value);
            self.wrote(Cell::Forced(suspended));
        }
        keeps
    }

    #[inline]
    pub(crate) fn solve(&mut self, flexible: Flexible, value: Value) {
        self.nodes.write_solved(flexible, value);
        self.wrote(Cell::Solved(flexible));
    }

    /// Notes a cell that was written, of the node at `index` of its
    /// table: for a checkpoint or a refinement to take it back, and,
    /// where the node is older than the run in work, for a collection
    /// to find what it holds.
    fn wrote(&mut self, cell: Cell) {
        self.cells.wrote(cell, !self.in_force.is_empty());
        self.collection.wrote_cell(cell);
    }

    /// Gives the value at a position of a run reserved (`reserve`).
    ///
    /// # Panics
    ///
    /// Past the end of the run, as an index past the end of a slice.
    #[inline]
    pub(crate) fn give(&mut self, run: Arguments, position: u32, value: Value) {
        assert!(position < run.count, "a value is given inside its run");
        self.write(run.start + position, value);
    }

    /// Gives the value at a position of a frame: the binder opened there.
    #[inline]
    pub(crate) fn give_in_frame(&mut self, frame: Frame, position: u32, value: Value) {
        let start = self[frame].start;
        self.write(start + position, value);
    }

    /// Writes the value at an index of the values: only through a run or
    /// a frame, which say where they start.
    #[inline]
    fn write(&mut self, index: u32, value: Value) {
        self.nodes.write_slot(index, value);
        self.collection.wrote_slot(index);
    }

    /// The value at a position of a run: none past the run's end, or
    /// where it was not given yet. O(1).
    #[inline]
    #[must_use]
    pub fn argument(&self, run: Arguments, position: u32) -> Option<Value> {
        if position >= run.count {
            return None;
        }
        self.nodes.value(run.start + position)
    }

    /// Each value of a run, in order, none where it was not given yet.
    /// O(1) for each.
    #[inline]
    pub(crate) fn arguments(
        &self,
        run: Arguments,
    ) -> impl ExactSizeIterator<Item = Option<Value>> + '_ {
        (run.start..run.start + run.count).map(|index| self.nodes.value(index))
    }

    /// The value at a position of a frame, the binder opened there; none
    /// where it was not given yet. O(1).
    #[inline]
    #[must_use]
    pub fn frame_value(&self, frame: Frame, position: u32) -> Option<Value> {
        self.nodes.value(self[frame].start + position)
    }
    /// The binders whose values an environment holds. O(1).
    #[inline]
    #[must_use]
    pub fn depth(&self, environment: Environment) -> luminus_terms::Depth {
        self.nodes.depth(environment)
    }

    /// The value of an environment at a binder; none past its values.
    /// O(the frames inside the one that holds the binder).
    pub fn at_level(
        &self,
        mut environment: Environment,
        level: luminus_terms::BinderLevel,
    ) -> Option<Value> {
        loop {
            let frame = self[environment.frame?];
            if !frame.outside.sees(level) {
                return level
                    .position_in(frame.outside, environment.visible)
                    .and_then(|position| self.nodes.value(frame.start + position));
            }
            environment = frame.parent;
        }
    }

    /// Where the locals made so far end. O(1).
    #[inline]
    #[must_use]
    pub fn locals_made(&self) -> LocalsMade {
        self.nodes.locals_made()
    }

    /// How many times values were dropped, by a rollback or a clear: a
    /// value kept outside the region since an earlier count may name a
    /// node that is gone. O(1).
    #[inline]
    #[must_use]
    pub fn dropped(&self) -> u64 {
        self.nodes.dropped()
    }

    /// The node of a suspension where the region still holds one at its
    /// place: a suspension kept outside the region since values were
    /// dropped may name none, or another. O(1).
    #[must_use]
    #[inline]
    pub fn still(&self, suspended: Suspended) -> Option<&SuspensionNode> {
        self.nodes.still(suspended)
    }

    /// What an elimination gives through a spine, where it is kept and
    /// read nothing that changed since (`answers.rs`); the reading in
    /// work rests on what it rested on. O(1) expected.
    #[inline]
    fn kept_through(
        &mut self,
        neutral: Neutral,
        unsolved: impl Fn(Unknown) -> bool,
    ) -> Option<Value> {
        let kept = self.answers.through(neutral, unsolved)?;
        Some(self.answer(kept))
    }

    /// The first `count` values of a frame, as a run. O(1).
    #[must_use]
    #[inline]
    pub fn frame_values(&self, frame: Frame, count: u32) -> Arguments {
        Arguments {
            start: self[frame].start,
            count,
        }
    }
    /// The words of a magnitude. O(1).
    #[must_use]
    pub fn words(&self, magnitude: Magnitude) -> Words<'_> {
        self.nodes.words(magnitude)
    }

    /// The variable a value is a piece of: a projection or an
    /// application of it, alone or under further ones (`language/
    /// syntax.md`, When a definition unfolds). A call whose list holds a
    /// parameter does not unfold at one, and termination reads one as
    /// that parameter or a piece of it. O(1), by the bit each neutral
    /// keeps (`NeutralNode::plain`).
    #[inline]
    // tidy(decides plain): the one answer: a projection or an application of a variable
    pub fn piece_of(&self, value: Value) -> Option<Local> {
        let Value::Neutral(neutral) = value else {
            return None;
        };
        let node = self[neutral];
        match node.head {
            Head::Local(local) if node.plain && node.elimination.is_some() => Some(local),
            Head::Local(_)
            | Head::Unknown(_)
            | Head::Definition(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Member(_)
            | Head::Unopened(_)
            | Head::Join(..) => None,
        }
    }

    /// The variable a value is a path of, and the fields read of it, the
    /// first read first: the variable itself, or projections of it alone,
    /// a field of a field (`language/syntax.md`, A `match` on an address).
    /// O(the projections).
    // tidy(decides spine_step): the one answer: a variable under projections alone, the value a
    // match on an address refines
    pub fn path_of(&self, value: Value) -> Option<(Local, Vec<u32>)> {
        let mut fields = Vec::new();
        let mut at = match value {
            Value::Local(local) => return Some((local, fields)),
            Value::Neutral(neutral) => neutral,
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return None,
        };
        loop {
            let node = self[at];
            let Some(Elimination::Project(field)) = node.elimination else {
                return None;
            };
            fields.push(field);
            match (node.of, node.head) {
                (Some(of), _) => at = of,
                (None, Head::Local(local)) => {
                    fields.reverse();
                    return Some((local, fields));
                }
                (None, _) => return None,
            }
        }
    }
}

impl Default for Region {
    fn default() -> Self {
        Self::new()
    }
}
