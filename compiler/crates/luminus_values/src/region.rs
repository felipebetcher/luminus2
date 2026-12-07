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

use crate::answers::{Answers, AnswersMark, Kept, Stable, Waiting};
use crate::collect::{Collecting, Written, Young};
use crate::environment::{Arguments, Environment, Mention};
use crate::levels::{Found, Level, LevelNode};
use crate::nodes::{
    Ap, ApNode, Cast, CastNode, Closure, ClosureNode, Constructed, ConstructedNode, Elimination,
    Flexible, FlexibleNode, Frame, FrameNode, Head, Instance, InstanceNode, Literal, LiteralNode,
    Local, LocalNode, LocalsMade, Magnitude, Neutral, NeutralNode, Origin, Over, Refinement, Rigid,
    RigidNode, RowNode, Suspended, SuspensionNode, Tuple, TupleNode, Words,
};
use crate::readings::{
    FinalityMark, Follows, InForce, MetMark, ReadingStart, RefinementNode, RestedOn, RuleInForce,
    Since,
};
use crate::value::Value;
use luminus_structures::Map;
use luminus_structures::{Memo, Table};
use luminus_terms::Unknown;
use luminus_terms::{Member, Site, Term};

/// A cell of the region that was written after a checkpoint.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Cell {
    Unfolded(Neutral),
    Forced(Suspended),
    Solved(Flexible),
}

/// A term whose reads are kept: its block, the term, and the cursor of
/// the case of a sequence the reads are from, or none for the whole term.
type ReadsOf = (u32, Term, Option<u32>);

/// The storage of the values of one check. It is handed from one check to
/// the next, cleared, so that its memory is asked for once.
pub struct Region {
    pub(crate) closures: Table<ClosureNode>,
    pub(crate) rigids: Table<RigidNode>,
    pub(crate) tuples: Table<TupleNode>,
    pub(crate) constructeds: Table<ConstructedNode>,
    pub(crate) literals: Table<LiteralNode>,
    /// The words of the magnitudes too long for their node.
    pub(crate) words: Vec<u32>,
    pub(crate) locals: Table<LocalNode>,
    pub(crate) neutrals: Table<NeutralNode>,
    pub(crate) suspensions: Table<SuspensionNode>,
    pub(crate) flexibles: Table<FlexibleNode>,
    pub(crate) casts: Table<CastNode>,
    pub(crate) aps: Table<ApNode>,
    pub(crate) rows: Table<RowNode>,
    pub(crate) frames: Table<FrameNode>,
    pub(crate) instances: Table<InstanceNode>,
    /// The instance of each path: the instance it stands under, the word
    /// of the site of the mention, and, for a mention with no site, one
    /// more than its block.
    pub(crate) instance_keys: Memo<(Instance, u32, u32), Instance>,
    pub(crate) levels: Table<LevelNode>,
    pub(crate) level_keys: Memo<(Instance, Site), Level>,
    /// The levels that are a `max`: a range of `atoms` each.
    pub(crate) maxes: Vec<(u32, u32)>,
    /// The parts of the levels that are a `max`: a level, or the lowest
    /// one, and how far above it.
    pub(crate) atoms: Vec<(Option<Level>, u32)>,
    /// The arguments of calls and the values of frames; none where a
    /// telescope has not given the value yet.
    pub(crate) values: Vec<Option<Value>>,
    /// For a neutral that eliminates an elimination, its elimination on
    /// the weak head of what it eliminates (`machine.rs`, `Weak`), where
    /// no cell keeps it: it read what a refinement gave, or is a neutral.
    pub(crate) through: Answers<Neutral, Value, Stable>,
    /// The value of each member mentioned, by its mention: a member
    /// mentioned twice under one reading, at two sites or by a rule, is
    /// one value, a neutral for a definition, whose body is then opened
    /// once and held once, and a rigid for any other member, which every
    /// answer kept of it serves (`eliminate.rs`, `member`). No answer: a
    /// cell is taken back by the trail, and whether the member unfolds is
    /// read at each mention.
    pub(crate) mentions: Memo<(Instance, u32, Member), Value>,
    /// The one value of a term in an environment, by the instance, the
    /// term and the environment: a suspension, forced once. A term
    /// written twice in one environment, as `self(w1) + self(w1)`, is one
    /// suspension (`machine.rs`, `argument`), and so is a term a rule
    /// asks twice (`State::evaluate`). What a run made is forgotten at
    /// each collection, which moves it; no answer, so forgetting changes
    /// nothing but the work.
    pub(crate) suspended: Memo<(Instance, Term, Environment), Suspended>,
    /// The neutrals found to open no further by a reading that read a
    /// refinement, an unknown or a member of the block in work, so that a
    /// spine that waits is told to wait in O(1) while nothing it read
    /// changed; one whose answer lasts the check is the neutral's own
    /// (`waits_kept`). The answer says that
    /// no rule that compares opens it either, a cast, a `match` on a
    /// proof or a rule of computation (`luminus_conversion`,
    /// `opened.rs`); a neutral kept with no says only that evaluation
    /// does not open it (`opening.rs`, `towards_weak_head`).
    pub(crate) stuck: Answers<Neutral, bool, Waiting>,
    /// How many times values were dropped, by a rollback or a clear: a
    /// value kept outside the region since an earlier count may name a
    /// node that is gone (`typed.rs`, `Typed`).
    dropped: u64,
    /// What each term asked reads of its environment: a range of
    /// `read_entries`, or none where it may read all it sees
    /// (`reads.rs`). By the block of the term, the term, and whether the
    /// scrutinee of a `match` is passed over.
    pub(crate) reads: Map<ReadsOf, Option<(u32, u32)>>,
    /// The variables those terms read, each with a field or `WHOLE`.
    pub(crate) read_entries: Vec<(luminus_terms::Index, u32)>,
    pub(crate) trail: Vec<Cell>,
    pub(crate) checkpoints: u32,
    /// Where the region stood when the run of the machine in work
    /// began; none between two runs (`collect.rs`).
    pub(crate) young: Option<Young>,
    /// The cells and the slots of values older than the run in work
    /// that the run wrote: what is older reaches what the run made only
    /// through these.
    pub(crate) written: Vec<Written>,
    /// The memory of the last collection, for the next; none while one
    /// is in work, or before the first.
    pub(crate) collecting: Option<Collecting>,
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
    /// How many times a refinement came into force in this check
    /// (`InForce::entered`).
    pub(crate) enterings: u32,
}

macro_rules! read_by_handle {
    ($($handle:ident => $node:ident in $table:ident),* $(,)?) => {
        $(
            /// A node of the region, read by its handle. O(1).
            impl std::ops::Index<$handle> for Region {
                type Output = $node;

                #[inline]
                fn index(&self, handle: $handle) -> &$node {
                    &self.$table[handle.0]
                }
            }
        )*
    };
}

read_by_handle!(
    Closure => ClosureNode in closures,
    Rigid => RigidNode in rigids,
    Tuple => TupleNode in tuples,
    Constructed => ConstructedNode in constructeds,
    Local => LocalNode in locals,
    Neutral => NeutralNode in neutrals,
    Suspended => SuspensionNode in suspensions,
    Flexible => FlexibleNode in flexibles,
    Cast => CastNode in casts,
    Over => RowNode in rows,
    Ap => ApNode in aps,
    Literal => LiteralNode in literals,
    Frame => FrameNode in frames,
    Instance => InstanceNode in instances,
    Refinement => RefinementNode in refinements,
);

/// The state of a region to come back to (`Typing::mark_whole`), moved
/// into the one `rollback` or `commit` that ends it.
#[must_use]
pub struct RegionMark {
    lengths: [usize; 21],
    answers: [AnswersMark; 2],
    refined_reads: usize,
    trail: usize,
    dependent: u64,
    passed: u64,
    passed_cells: usize,
    refined: Option<Refinement>,
    refinements: usize,
    written: usize,
    young: Option<crate::collect::Young>,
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
        self.0.frame(parent, count)
    }

    /// A closure: a term with the environment it is read in.
    #[inline]
    pub fn closure(&mut self, closure: ClosureNode) -> Closure {
        self.0.closure(closure)
    }

    /// A new variable of a type.
    #[inline]
    pub fn local(&mut self, type_: Value) -> Local {
        self.0.local(type_)
    }

    /// A run of `count` values, each to be given once. The values are a
    /// table indexed by 32 bits, as every table of the region is
    /// (`luminus_structures::Id`), and stop as they do past it.
    #[inline]
    pub fn reserve(&mut self, count: usize) -> Arguments {
        self.0.reserve(count)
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
        self.0.tuple(fields)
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
        self.0.set_value(local, value)
    }

    /// Says where a local comes from, which says how it is held. O(1).
    #[inline]
    pub fn set_origin(&mut self, local: Local, origin: Origin) {
        self.0.set_origin(local, origin)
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
        self.0.neutral(head, of, elimination)
    }

    /// An address or a token of the checker's memory, of a type.
    #[inline]
    pub fn allocated(&mut self, type_: Value) -> Local {
        self.0.allocated(type_)
    }

    /// A new row of an equality of types. O(1).
    #[inline]
    pub fn row(&mut self, node: RowNode) -> Over {
        self.0.row(node)
    }

    /// A found level some steps up.
    ///
    /// # Errors
    ///
    /// `Bound` where the steps of a part pass what a count holds.
    #[inline]
    pub fn raised(&mut self, found: Found, steps: u32) -> Result<Found, crate::limits::Wrong> {
        self.0.raised(found, steps)
    }

    #[inline]
    pub fn literal(&mut self, literal: LiteralNode) -> Value {
        self.0.literal(literal)
    }

    /// The `max` of found levels.
    #[inline]
    pub fn highest(&mut self, founds: &[Found]) -> Found {
        self.0.highest(founds)
    }

    /// Says which binder the writer opened for a local. O(1).
    #[inline]
    pub fn set_level(&mut self, local: Local, level: luminus_terms::BinderLevel) {
        self.0.set_level(local, level)
    }

    /// A frame over a run of values that are in the region already.
    #[inline]
    pub fn frame_over(&mut self, parent: Environment, values: Arguments) -> Frame {
        self.0.frame_over(parent, values)
    }

    /// The found level of these parts: one part for each level, the one
    /// that is highest, and no part the others stand above.
    #[inline]
    pub fn found(&mut self, parts: Vec<(Option<Level>, u32)>) -> Found {
        self.0.found(parts)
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
        self.0.binding(type_, value)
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
        self.0.cast(node)
    }

    /// From here to the matching `rollback` or `commit`, each cell
    /// written is noted. O(the refinements in force and what the
    /// bindings in work lean on). Every field is named: what grows is
    /// kept by its length and the trail, the answers by their marks
    /// (`answers.rs`), a count by its value, and what each term reads of
    /// its environment (`reads`, and `read_entries` its answers point
    /// into), which its key alone says, is left to grow.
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
            Head::Member(rigid) => Some(self.rigids[rigid.0].mention()),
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
            closures: Table::new(),
            rigids: Table::new(),
            tuples: Table::new(),
            constructeds: Table::new(),
            literals: Table::new(),
            words: Vec::new(),
            locals: Table::new(),
            neutrals: Table::new(),
            suspensions: Table::new(),
            flexibles: Table::new(),
            casts: Table::new(),
            aps: Table::new(),
            rows: Table::new(),
            frames: Table::new(),
            instances: Table::new(),
            instance_keys: Memo::new(),
            levels: Table::new(),
            level_keys: Memo::new(),
            maxes: Vec::new(),
            atoms: Vec::new(),
            values: Vec::new(),
            through: Answers::new(),
            stuck: Answers::new(),
            mentions: Memo::new(),
            suspended: Memo::new(),
            dropped: 0,
            reads: Map::default(),
            read_entries: Vec::new(),
            trail: Vec::new(),
            checkpoints: 0,
            young: None,
            written: Vec::new(),
            collecting: None,
            positional: std::sync::atomic::AtomicU64::new(0),
            dependent: 0,
            passed: 0,
            passed_cells: Vec::new(),
            met: Vec::new(),
            refined_reads: Vec::new(),
            latest_reading: 0,
            refinements: Table::new(),
            in_force: Vec::new(),
            enterings: 0,
        }
    }

    /// Drops every value and keeps the memory.
    pub(crate) fn clear(&mut self) {
        self.dropped += 1;
        self.release(&[0; 21]);
        self.through.clear();
        self.stuck.clear();
        self.enterings = 0;
        self.maxes.clear();
        self.atoms.clear();
        self.reads.clear();
        self.read_entries.clear();
        self.trail.clear();
        self.checkpoints = 0;
        self.young = None;
        self.written.clear();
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

    fn lengths(&self) -> [usize; 21] {
        [
            self.closures.len(),
            self.rigids.len(),
            self.locals.len(),
            self.neutrals.len(),
            self.suspensions.len(),
            self.frames.len(),
            self.instances.len(),
            self.values.len(),
            self.flexibles.len(),
            self.tuples.len(),
            self.instance_keys.len(),
            self.levels.len(),
            self.level_keys.len(),
            self.casts.len(),
            self.aps.len(),
            self.rows.len(),
            self.mentions.len(),
            self.literals.len(),
            self.words.len(),
            self.suspended.len(),
            self.constructeds.len(),
        ]
    }

    fn release(&mut self, lengths: &[usize; 21]) {
        self.closures.truncate(lengths[0]);
        self.rigids.truncate(lengths[1]);
        self.locals.truncate(lengths[2]);
        self.neutrals.truncate(lengths[3]);
        self.suspensions.truncate(lengths[4]);
        self.frames.truncate(lengths[5]);
        self.instances.truncate(lengths[6]);
        self.values.truncate(lengths[7]);
        self.flexibles.truncate(lengths[8]);
        self.tuples.truncate(lengths[9]);
        self.instance_keys.truncate(lengths[10]);
        self.levels.truncate(lengths[11]);
        self.level_keys.truncate(lengths[12]);
        self.casts.truncate(lengths[13]);
        self.aps.truncate(lengths[14]);
        self.rows.truncate(lengths[15]);
        self.mentions.truncate(lengths[16]);
        self.literals.truncate(lengths[17]);
        self.words.truncate(lengths[18]);
        self.suspended.truncate(lengths[19]);
        self.constructeds.truncate(lengths[20]);
    }

    fn answers_marks(&self) -> [AnswersMark; 2] {
        [self.through.mark(), self.stuck.mark()]
    }

    fn answers_back(&mut self, marks: [AnswersMark; 2]) {
        let [through, stuck] = marks;
        self.through.truncate(through);
        self.stuck.truncate(stuck);
    }

    /// From here to the matching `rollback` or `commit`, each cell
    /// written is noted. O(the refinements in force and what the
    /// bindings in work lean on). Every field is named: what grows is
    /// kept by its length and the trail, the answers by their marks
    /// (`answers.rs`), a count by its value, and what each term reads of
    /// its environment (`reads`, and `read_entries` its answers point
    /// into), which its key alone says, is left to grow.
    fn checkpoint(&mut self) -> RegionMark {
        self.checkpoints += 1;
        let lengths = self.lengths();
        let answers = self.answers_marks();
        let Self {
            closures: _,
            rigids: _,
            tuples: _,
            constructeds: _,
            literals: _,
            words: _,
            locals: _,
            neutrals: _,
            suspensions: _,
            flexibles: _,
            casts: _,
            aps: _,
            rows: _,
            frames: _,
            instances: _,
            instance_keys: _,
            levels: _,
            level_keys: _,
            maxes: _,
            atoms: _,
            values: _,
            through: _,
            mentions: _,
            suspended: _,
            stuck: _,
            dropped: _,
            reads: _,
            read_entries: _,
            trail,
            checkpoints: _,
            young,
            written,
            collecting: _,
            positional: _,
            dependent,
            passed,
            passed_cells,
            met: _,
            refined_reads,
            latest_reading: _,
            refinements,
            in_force: _,
            enterings: _,
        } = self;
        RegionMark {
            lengths,
            answers,
            refined_reads: refined_reads.len(),
            trail: trail.len(),
            dependent: *dependent,
            passed: *passed,
            passed_cells: passed_cells.len(),
            refined: self.in_force.last().map(|in_force| in_force.refinement),
            refinements: refinements.len(),
            written: written.len(),
            young: *young,
        }
    }

    /// Brings the region back to a checkpoint: O(1) for each cell written
    /// and each answer kept since, and the values made since are released.
    /// The refinements in force are those of the checkpoint again, first,
    /// since ending one forgets what was found under it.
    fn rollback(&mut self, mark: RegionMark, beside: &mut dyn Follows) {
        self.dropped += 1;
        self.restore(mark.refined, beside);
        for cell in self.trail.drain(mark.trail..) {
            match cell {
                Cell::Unfolded(neutral) => {
                    if let Some(node) = self.neutrals.get_mut(neutral.0) {
                        node.unfolded = None;
                        node.whole = false;
                        node.passed = false;
                        node.while_refined = false;
                        node.waits_since = 0;
                        node.waits_by_every_rule = false;
                        node.waits_passed = false;
                    }
                }
                Cell::Forced(suspended) => {
                    if let Some(node) = self.suspensions.get_mut(suspended.0) {
                        node.forced = None;
                    }
                }
                Cell::Solved(flexible) => {
                    if let Some(node) = self.flexibles.get_mut(flexible.0) {
                        node.solved = None;
                    }
                }
            }
        }
        self.release(&mark.lengths);
        self.answers_back(mark.answers);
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
        self.written.truncate(mark.written);
        self.young = mark.young;
        self.close();
    }

    /// Keeps what was done since a checkpoint.
    #[inline]
    fn commit(&mut self, _: RegionMark) {
        self.close();
    }

    fn close(&mut self) {
        self.checkpoints -= 1;
        if !self.noting() {
            self.trail.clear();
        }
    }

    /// Whether each cell written is noted: for a checkpoint to come back
    /// to, or for a refinement to end.
    fn noting(&self) -> bool {
        self.checkpoints > 0 || !self.in_force.is_empty()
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
            self.neutrals[neutral.0].passed = true;
            self.passed_cells.push(neutral);
        }
        let node = &mut self.neutrals[neutral.0];
        node.compared = rests;
        node.while_refined = refined;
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
        if keeps && self.neutrals[neutral.0].unfolded != Some(value) {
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
            self.neutrals[neutral.0].compared = true;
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
        let node = &mut self.neutrals[neutral.0];
        node.unfolded = Some(value);
        node.whole = whole;
        node.passed = false;
        node.while_refined = false;
        node.waits_since = 0;
        node.waits_by_every_rule = false;
        node.waits_passed = false;
        self.wrote(Cell::Unfolded(neutral), neutral.0.index());
    }

    /// Keeps on a neutral that nothing opens it, by evaluation or, where
    /// `by_every_rule`, by every rule that compares too, found by a
    /// reading whose answer lasts the check (`Reads::lasts_the_check`),
    /// and whether that reading went past a variable with no value. It
    /// holds while no refinement entered since is in force: one may give
    /// a variable it waits on a value, and no read of a variable with no
    /// value is noted (`answers.rs`). A rollback takes it back with the
    /// cell, by the trail. O(1).
    pub(crate) fn keep_waits(&mut self, neutral: Neutral, by_every_rule: bool, passed: bool) {
        let Some(since) = self.enterings.checked_add(1) else {
            return;
        };
        let by_every_rule = by_every_rule || self.waits_kept(neutral, true).is_some();
        let node = &mut self.neutrals[neutral.0];
        node.waits_since = since;
        node.waits_by_every_rule = by_every_rule;
        node.waits_passed = passed;
        self.wrote(Cell::Unfolded(neutral), neutral.0.index());
    }

    /// Whether a neutral is kept as opening by nothing (`keep_waits`), by
    /// every rule that compares where `by_every_rule`, and that holds
    /// here: where it does, whether its reading went past a variable with
    /// no value. O(1).
    pub(crate) fn waits_kept(&self, neutral: Neutral, by_every_rule: bool) -> Option<bool> {
        let node = &self.neutrals[neutral.0];
        let holds = node.waits_since != 0
            && (node.waits_by_every_rule || !by_every_rule)
            && self
                .in_force
                .last()
                .is_none_or(|in_force| in_force.entered < node.waits_since);
        holds.then_some(node.waits_passed)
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
            self.suspensions[suspended.0].forced = Some(value);
            self.wrote(Cell::Forced(suspended), suspended.0.index());
        }
        keeps
    }

    #[inline]
    pub(crate) fn solve(&mut self, flexible: Flexible, value: Value) {
        self.flexibles[flexible.0].solved = Some(value);
        self.wrote(Cell::Solved(flexible), flexible.0.index());
    }

    /// Notes a cell that was written, of the node at `index` of its
    /// table: for a checkpoint or a refinement to take it back, and,
    /// where the node is older than the run in work, for a collection
    /// to find what it holds.
    fn wrote(&mut self, cell: Cell, index: usize) {
        if self.noting() {
            self.trail.push(cell);
        }
        if let Some(young) = &self.young
            && index < young.of(&cell)
        {
            self.written.push(Written::Cell(cell));
        }
    }

    /// A run of `count` values, each to be given once. The values are a
    /// table indexed by 32 bits, as every table of the region is
    /// (`luminus_structures::Id`), and stop as they do past it.
    pub(crate) fn reserve(&mut self, count: usize) -> Arguments {
        let start = self.values.len();
        let end = start + count;
        let fits =
            |index: usize| u32::try_from(index).expect("a table holds fewer than 2^32 values");
        fits(end);
        self.values.resize(end, None);
        Arguments {
            start: fits(start),
            count: fits(count),
        }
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
        let start = self.frames[frame.0].start;
        self.write(start + position, value);
    }

    /// Writes the value at an index of the values: only through a run or
    /// a frame, which say where they start.
    #[inline]
    fn write(&mut self, index: u32, value: Value) {
        self.values[index as usize] = Some(value);
        if let Some(young) = &self.young
            && (index as usize) < young.values
        {
            self.written.push(Written::Slot(index));
        }
    }

    /// The value at an index of the values of the region, if it was
    /// given: only through a run or a frame.
    #[inline]
    fn value(&self, index: u32) -> Option<Value> {
        self.values.get(index as usize).copied().flatten()
    }

    /// The value at a position of a run: none past the run's end, or
    /// where it was not given yet. O(1).
    #[inline]
    #[must_use]
    pub fn argument(&self, run: Arguments, position: u32) -> Option<Value> {
        if position >= run.count {
            return None;
        }
        self.value(run.start + position)
    }

    /// Each value of a run, in order, none where it was not given yet.
    /// O(1) for each.
    #[inline]
    pub(crate) fn arguments(
        &self,
        run: Arguments,
    ) -> impl ExactSizeIterator<Item = Option<Value>> + '_ {
        (run.start..run.start + run.count).map(|index| self.value(index))
    }

    /// The value at a position of a frame, the binder opened there; none
    /// where it was not given yet. O(1).
    #[inline]
    #[must_use]
    pub fn frame_value(&self, frame: Frame, position: u32) -> Option<Value> {
        self.value(self.frames[frame.0].start + position)
    }

    /// A frame of `count` values to give, inside an environment.
    #[inline]
    pub(crate) fn frame(&mut self, parent: Environment, count: usize) -> Frame {
        let values = self.reserve(count);
        self.frame_over(parent, values)
    }

    /// A frame over a run of values that are in the region already.
    #[inline]
    pub(crate) fn frame_over(&mut self, parent: Environment, values: Arguments) -> Frame {
        let outside = self.depth(parent);
        Frame(self.frames.push(FrameNode {
            parent,
            start: values.start,
            outside,
        }))
    }

    /// The binders whose values an environment holds. O(1).
    #[inline]
    pub fn depth(&self, environment: Environment) -> luminus_terms::Depth {
        environment
            .frame
            .map_or(luminus_terms::Depth::OUTERMOST, |frame| {
                self.frames[frame.0].outside.deeper(environment.visible)
            })
    }

    /// The value of an environment at a binder; none past its values.
    /// O(the frames inside the one that holds the binder).
    pub fn at_level(
        &self,
        mut environment: Environment,
        level: luminus_terms::BinderLevel,
    ) -> Option<Value> {
        loop {
            let frame = self.frames[environment.frame?.0];
            if !frame.outside.sees(level) {
                return level
                    .position_in(frame.outside, environment.visible)
                    .and_then(|position| self.value(frame.start + position));
            }
            environment = frame.parent;
        }
    }

    /// Where the locals made so far end. O(1).
    #[inline]
    #[must_use]
    pub fn locals_made(&self) -> LocalsMade {
        LocalsMade(self.locals.len() as u32)
    }

    /// How many times values were dropped, by a rollback or a clear: a
    /// value kept outside the region since an earlier count may name a
    /// node that is gone. O(1).
    #[inline]
    #[must_use]
    pub fn dropped(&self) -> u64 {
        self.dropped
    }

    /// The node of a suspension where the region still holds one at its
    /// place: a suspension kept outside the region since values were
    /// dropped may name none, or another. O(1).
    #[must_use]
    #[inline]
    pub fn still(&self, suspended: Suspended) -> Option<&SuspensionNode> {
        self.suspensions.get(suspended.0)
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
        let kept = self.through.get(neutral, unsolved)?;
        Some(self.answer(kept))
    }

    /// The first `count` values of a frame, as a run. O(1).
    #[must_use]
    #[inline]
    pub fn frame_values(&self, frame: Frame, count: u32) -> Arguments {
        Arguments {
            start: self.frames[frame.0].start,
            count,
        }
    }

    /// A new row of an equality of types. O(1).
    #[inline]
    fn row(&mut self, node: RowNode) -> Over {
        Over(self.rows.push(node))
    }

    /// Gives a local the value it is bound to, or none. O(1).
    #[inline]
    fn set_value(&mut self, local: Local, value: Option<Value>) {
        self.locals[local.0].value = value;
    }

    /// Says where a local comes from, which says how it is held. O(1).
    #[inline]
    fn set_origin(&mut self, local: Local, origin: Origin) {
        self.locals[local.0].origin = origin;
    }

    /// Says which binder the writer opened for a local. O(1).
    #[inline]
    fn set_level(&mut self, local: Local, level: luminus_terms::BinderLevel) {
        self.locals[local.0].level = Some(level);
    }

    /// A new variable of a type.
    #[inline]
    pub(crate) fn local(&mut self, type_: Value) -> Local {
        self.new_local(type_, None)
    }

    fn new_local(&mut self, type_: Value, value: Option<Value>) -> Local {
        Local(self.locals.push(LocalNode {
            type_,
            value,
            origin: Origin::Made,
            refined: false,
            level: None,
        }))
    }

    /// An address or a token of the checker's memory, of a type.
    fn allocated(&mut self, type_: Value) -> Local {
        Local(self.locals.push(LocalNode {
            type_,
            value: None,
            origin: Origin::Allocated,
            refined: false,
            level: None,
        }))
    }

    /// A new binding: a local of a type that has a value.
    #[inline]
    fn binding(&mut self, type_: Value, value: Value) -> Local {
        self.new_local(type_, Some(value))
    }

    /// A value of the type `from` seen at the type `to`: the value itself
    /// where the two types are one value of the region.
    #[inline]
    pub(crate) fn cast(&mut self, node: CastNode) -> Value {
        // A list seen as an array keeps its node, of another type than
        // its value, until a rule that compares opens it.
        if node.from == node.to && node.seen.is_none() {
            return node.value;
        }
        let cast = Cast(self.casts.push(node));
        self.neutral(Head::Cast(cast), None, None)
    }

    #[inline]
    pub(crate) fn ap(&mut self, node: ApNode) -> Value {
        let ap = Ap(self.aps.push(node));
        self.neutral(Head::Ap(ap), None, None)
    }

    /// A tuple over a run of values.
    #[inline]
    pub(crate) fn tuple(&mut self, fields: Arguments) -> Value {
        Value::Tuple(Tuple(self.tuples.push(TupleNode { fields })))
    }

    #[inline]
    pub(crate) fn literal(&mut self, literal: LiteralNode) -> Value {
        Value::Literal(Literal(self.literals.push(literal)))
    }

    /// The magnitude of a number written as words; none where the table
    /// of words cannot hold them, since a magnitude names its words by a
    /// start and a length of 32 bits each, and its end fits too. O(the
    /// words).
    pub(crate) fn magnitude(&mut self, words: &[u32]) -> Option<Magnitude> {
        match luminus_structures::natural::to_word(words) {
            Some(small) => Some(Magnitude::Small(small)),
            None => {
                let start = u32::try_from(self.words.len()).ok()?;
                let length = u32::try_from(words.len()).ok()?;
                start.checked_add(length)?;
                self.words.extend_from_slice(words);
                Some(Magnitude::Large { start, length })
            }
        }
    }

    /// The words of a magnitude. O(1).
    pub fn words(&self, magnitude: Magnitude) -> Words<'_> {
        match magnitude {
            Magnitude::Small(value) => {
                #[allow(clippy::cast_possible_truncation)]
                let words = [value as u32, (value >> 32) as u32];
                Words::Small(
                    words,
                    2 - words.iter().rev().take_while(|&&w| w == 0).count(),
                )
            }
            // Its end fits a word: `magnitude` makes none whose end does
            // not, and the collection slides a magnitude only down.
            Magnitude::Large { start, length } => {
                let start = start as usize;
                Words::Large(&self.words[start..start + length as usize])
            }
        }
    }

    #[inline]
    pub(crate) fn closure(&mut self, closure: ClosureNode) -> Closure {
        Closure(self.closures.push(closure))
    }

    /// Whether what a neutral of this head opens to may differ under
    /// another refinement, or once an unknown is solved or a solution
    /// rolled back: a variable a refinement defined, an unknown, and a
    /// cast, an `ap` and what a declared member gives, which rules that
    /// compare open. A cell that read one is not kept as the weak head
    /// of the neutral, by evaluation or by a collection. O(1).
    pub(crate) fn rests(&self, head: Head) -> bool {
        match head {
            Head::Local(local) => self.locals[local.0].refined,
            // A join point opens to its function in its scope, whose
            // variables a refinement may define.
            Head::Unknown(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Unopened(_)
            | Head::Member(_)
            | Head::Join(..) => true,
            Head::Definition { .. } => false,
        }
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
        let node = self.neutrals[neutral.0];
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
            let node = self.neutrals[at.0];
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

    /// A constructor at its arguments, which `State::member_at` and
    /// `State::constructed` alone make.
    #[inline]
    pub(crate) fn constructed(&mut self, node: ConstructedNode) -> Value {
        Value::Constructed(Constructed(self.constructeds.push(node)))
    }

    #[inline]
    pub(crate) fn rigid(&mut self, rigid: RigidNode) -> Value {
        Value::Rigid(Rigid(self.rigids.push(rigid)))
    }

    // tidy(decides plain): where the bit is made
    pub(crate) fn neutral(
        &mut self,
        head: Head,
        of: Option<Neutral>,
        elimination: Option<Elimination>,
    ) -> Value {
        let plain = of.is_none_or(|of| self.neutrals[of.0].plain)
            && matches!(
                elimination,
                None | Some(Elimination::Apply(_) | Elimination::Project(_))
            );
        Value::Neutral(Neutral(self.neutrals.push(NeutralNode {
            head,
            of,
            elimination,
            unfolded: None,
            whole: false,
            compared: false,
            plain,
            passed: false,
            while_refined: false,
            waits_since: 0,
            waits_by_every_rule: false,
            waits_passed: false,
        })))
    }
}

impl Default for Region {
    fn default() -> Self {
        Self::new()
    }
}
