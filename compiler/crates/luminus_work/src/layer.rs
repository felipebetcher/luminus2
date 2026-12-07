//! The check at the layer of work: the block in work and what every rule
//! shares, which each layer above holds beneath its own state
//! (`Converting`, `Counting`, `Typing`, `Writing`, `Check`). A layer
//! reaches the one below by dereference, so a rule of a layer calls the
//! rules beneath it as its own, and reads no field of a layer above.
//!
//! What a checkpoint takes back of this layer: the attempts, the limits,
//! the machine's own marks and the open entries, and where the writer
//! stood (`Work::mark`, `Work::back`).
//!
//! Time: a mark costs the depth of the machine's walk; a rollback O(1)
//! for each entry made or given since. Space: the state of the machine
//! and the region (`luminus_values`).

use luminus_structures::{Part, Set, deeper};
use luminus_terms::{Depth, Site, Term, TermBuilder};

use crate::builder::Writer;
use crate::entries::{Entries, EntriesMark};
use crate::evaluate::{State, StateMark};
use crate::run::{Limits, Spot, Wrong};
use crate::stated::{RowsInForce, StatedRow};
use crate::value::{Environment, Region, Value};

/// The check at the layer of work.
// tidy(layer): the lowest layer of the rules, the block in work
pub struct Work<'s> {
    /// The block in work: the writer of a block with unknowns.
    pub(crate) work: Writer<'s>,
    pub(crate) state: State<'s>,
    /// The limits of the definition in work (`within`): its budgets,
    /// which only refuse, and the tuning. Evaluation spends what they
    /// give it (`Limits::bounds`).
    limits: Limits,
    /// The open entries of the block in work (`entries.rs`).
    pub(crate) entries: Entries,
    /// The attempts made and given up, by their serials (`Attempts`):
    /// what a rule handed out inside one given up is refused where it is
    /// taken.
    serials: Attempts,
    /// The spot the driver stands at (`Check::at`): where a walk taken
    /// up stands, which is not the spot its count blames.
    standing: Spot,
    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at, in the order made (`new_site`).
    sites_made: Vec<(Site, Spot)>,
    /// What is in force for the block in work, the rules of computation
    /// and the rows the library answers (`InForceForBlock`): made with
    /// the check.
    in_force: crate::rules_in_force::InForceForBlock<'s>,
    /// Each row a rule asked since the driver last took them, once, in
    /// the order asked (`take_rows_asked`).
    // tidy(table): no answer: each row a rule asked since the driver last took them
    rows_asked: Set<StatedRow>,
    /// The identity of the check, one for each made in the run
    /// (`Identity`): what a bracket lends and a part was made in is this
    /// check, and no other put in its place.
    identity: Identity,
}

/// The identity of a check. A bracket lends the check to code that is
/// given it whole (`typing/brackets.rs`, `Driver`), which could put
/// another check in its place; a bracket that closes on a check other
/// than the one it opened on leaves that one unable to end a statement
/// or to be admitted, and the one it opened on keeps its bracket open, so
/// neither stands (`bracket_closes`). A part is taken only by the check
/// it was made in (`Check::take`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Identity(u64);

impl Identity {
    fn next() -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        Self(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

/// The attempts of a check, each a checkpoint, by a serial that is never
/// made again: those open, innermost last, and the serials given up, as
/// ranges. Checkpoints nest, so one given up takes every serial made
/// since with it, and the serials given up are disjoint ranges in order.
/// What a rule hands its driver (`Typed`, `Expected`, `Later`, `Began`,
/// `Subject`, `WalkGave`, `Comparison`, `Owed`, `Raised`) holds the
/// serial of the innermost attempt open where it was made, and so does
/// every step of a rule and every sequence open, by the one wrapper that
/// holds a rule handed out (`luminus_typing`, `InAttempt`); a rule
/// refuses it where that attempt was given up (`Work::outlived`): what it
/// names, terms, values, refinements, positions and records of the log,
/// were taken back, and their numbers may name others since. No type can
/// say whether the attempt lives: an attempt is a run of the driver's
/// code, and what it answers is the driver's. O(1) to open or
/// keep an attempt, O(the ranges it covers) to give one up, and O(log of
/// the ranges) to ask of a serial. Space: one range for each attempt
/// given up that no later one covers.
///
/// An attempt may walk a part whose failure is said (`innermost_attempt_is_a_part`):
/// its driver gives it up only where the walk said an error, which
/// refuses the block. Those open are kept with the members the block had
/// where each opened, innermost last.
#[derive(Clone, Debug, Default)]
struct Attempts {
    made: u32,
    open: Vec<u32>,
    given_up: Vec<(u32, u32)>,
    parts: Vec<(u32, usize)>,
}

impl Attempts {
    /// The innermost attempt open; none is 0.
    fn now(&self) -> u32 {
        self.open.last().copied().unwrap_or(0)
    }

    fn opens(&mut self) -> u32 {
        self.made += 1;
        self.open.push(self.made);
        self.made
    }

    fn kept(&mut self, serial: u32) {
        if let Some(at) = self.open.iter().rposition(|open| *open == serial) {
            self.open.truncate(at);
        }
        while self.parts.last().is_some_and(|(part, _)| *part >= serial) {
            self.parts.pop();
        }
    }

    fn given_up(&mut self, serial: u32) {
        self.kept(serial);
        while self
            .given_up
            .last()
            .is_some_and(|(start, _)| *start >= serial)
        {
            self.given_up.pop();
        }
        self.given_up.push((serial, self.made));
    }

    /// Whether the attempt of this serial, or one around it where it was
    /// made, was given up.
    fn outlived(&self, serial: u32) -> bool {
        let after = self.given_up.partition_point(|(start, _)| *start <= serial);
        after > 0 && self.given_up[after - 1].1 >= serial
    }
}

/// An attempt opens with a mark, by its serial, and is kept or given up
/// with it.
impl Part for Attempts {
    type Mark = u32;

    fn mark(&mut self) -> u32 {
        self.opens()
    }

    fn keep(&mut self, serial: u32) {
        self.kept(serial);
    }

    fn back(&mut self, serial: u32) {
        self.given_up(serial);
    }
}

/// The block in work with its open entries, one part: giving back an
/// entry takes its value back through the writer (`Entries::back`), and
/// only then does the writer stand where it stood and forget the members
/// reserved since that no rule declared. O(1) to mark and to keep; going
/// back O(the entries made or given since).
struct Block<'a, 's> {
    writer: &'a mut Writer<'s>,
    entries: &'a mut Entries,
}

/// Where the block in work stood at a mark.
struct BlockMark {
    stood: (Depth, Environment),
    /// The members of the block in work, declared or reserved.
    members: usize,
    entries: EntriesMark,
}

impl Part for Block<'_, '_> {
    type Mark = BlockMark;

    fn mark(&mut self) -> BlockMark {
        BlockMark {
            stood: (self.writer.depth(), self.writer.environment_now()),
            members: self.writer.builder.members_made(),
            entries: self.entries.mark(),
        }
    }

    fn keep(&mut self, mark: BlockMark) {
        self.entries.keep(mark.entries);
    }

    fn back(&mut self, mark: BlockMark) {
        let BlockMark {
            stood,
            members,
            entries,
        } = mark;
        self.writer.builder.forget_reserved_since(members);
        self.entries.back(entries, self.writer);
        self.writer.stand_back(stood.0, stood.1);
    }
}

/// What is taken back of the facts about levels where an attempt is
/// given up (`Typing::rollback`): every fact kept since, or none, for a
/// term read aside that stands in the block, whose levels are those its
/// reading asked (`Check::shown`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Levels {
    Back,
    Kept,
}

/// What a checkpoint holds of the layer of work (`Work::mark`).
pub struct WorkMark<'s> {
    serial: u32,
    block: BlockMark,
    limits: Limits,
    state: StateMark<'s>,
}

impl<'s> Work<'s> {
    /// The layer of work of a new block, that uses the memory of a
    /// region, emptied first.
    pub(crate) fn new(
        region: Region,
        limits: Limits,
        in_force: crate::rules_in_force::InForceForBlock<'s>,
    ) -> Self {
        Self::over(TermBuilder::new(), region, limits, in_force)
    }

    /// The layer of work over a block written by hand, as the rules'
    /// tests write one.
    pub(crate) fn over(
        builder: TermBuilder<'s>,
        region: Region,
        limits: Limits,
        in_force: crate::rules_in_force::InForceForBlock<'s>,
    ) -> Self {
        Self {
            work: Writer::over(builder),
            state: State::new(region, limits.bounds()),
            limits,
            entries: Entries::new(),
            serials: Attempts::default(),
            standing: Spot::default(),
            sites_made: Vec::new(),
            in_force,
            rows_asked: Set::new(),
            identity: Identity::next(),
        }
    }

    /// How many checkpoints are open, the attempts open: the engine of
    /// the replay runs only where none is (`count_finished`), so none has
    /// to take it back. O(1).
    pub(crate) fn attempts(&self) -> u32 {
        self.serials.open.len() as u32
    }

    /// The innermost attempt open; none is 0. O(1).
    pub(crate) fn attempt_now(&self) -> u32 {
        self.serials.now()
    }

    /// The innermost attempt open walks a part whose failure is said: its
    /// driver gives it up only where the walk said an error, which
    /// refuses the block (`luminus_checker_state`, `failing`). O(1).
    pub(crate) fn innermost_attempt_is_a_part(&mut self) {
        let now = self.serials.now();
        if now == 0
            || self
                .serials
                .parts
                .last()
                .is_some_and(|(part, _)| *part == now)
        {
            return;
        }
        let members = self.work.builder.members_made();
        self.serials.parts.push((now, members));
    }

    /// Whether an attempt open may take back what is done now of a
    /// member: one that is no part whose failure is said is open, or the
    /// member was reserved before the innermost attempt opened. A part
    /// given up takes back a member reserved inside it with all it made,
    /// and refuses the block, so what is done of that member then is read
    /// by no block admitted. O(1).
    pub(crate) fn may_take_back(&self, member: luminus_terms::Member) -> bool {
        let serials = &self.serials;
        serials.open.len() != serials.parts.len()
            || serials
                .parts
                .last()
                .is_some_and(|(_, members)| member.index() < *members)
    }

    /// The identity of the check. O(1).
    pub(crate) fn identity(&self) -> Identity {
        self.identity
    }

    /// The value of a term of the block in work.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn evaluate(&mut self, term: Term, environment: Environment) -> Result<Value, Wrong> {
        let root = self.state.root();
        Ok(self.state.evaluate(&self.work, root, term, environment)?)
    }

    /// Whether what was made in the attempt of this serial outlived it:
    /// that attempt, or one around it, was given up (`Attempts`). O(log
    /// of the attempts given up).
    fn outlived(&self, serial: u32) -> bool {
        serial != 0 && self.serials.outlived(serial)
    }

    /// Refuses what was made in an attempt given up.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was.
    pub(crate) fn alive(&self, serial: u32) -> Result<(), Wrong> {
        match self.outlived(serial) {
            true => Err(Wrong::Misplaced),
            false => Ok(()),
        }
    }

    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at when it was made, in the order made.
    #[must_use]
    pub fn sites_made(&self) -> &[(Site, Spot)] {
        &self.sites_made
    }

    /// The member that answers a row, told to the driver
    /// (`take_rows_asked`). O(1) expected.
    ///
    /// # Errors
    ///
    /// As `RowsInForce::member`.
    pub(crate) fn stated_row(
        &mut self,
        row: StatedRow,
    ) -> Result<
        Option<(
            &'s std::sync::Arc<luminus_terms::Block>,
            luminus_terms::Member,
        )>,
        crate::run::Wrong,
    > {
        self.rows_asked.insert(row);
        Ok(self.in_force.rows.member(row)?)
    }

    /// The rows the rules asked since this was last asked, each once, in
    /// the order first asked.
    pub(crate) fn rows_asked_since(&mut self) -> Vec<StatedRow> {
        self.rows_asked.drain().collect()
    }

    /// The members the library answers rows with.
    pub(crate) fn rows_stated(&self) -> &RowsInForce<'s> {
        &self.in_force.rows
    }

    /// The rules of computation in force for the block in work.
    pub(crate) fn rules_of_computation(&self) -> crate::rules_in_force::InForce<'s> {
        self.in_force.rules
    }

    /// The limits of the definition in work: each budget of the run, or
    /// `n` times each under `budget(n)`.
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// From here on, the check spends within `limits`, each budget whole
    /// again: whoever drives it calls this as each definition begins.
    pub fn within(&mut self, limits: Limits) {
        self.limits = Limits {
            tuning: self.limits.tuning,
            ..limits
        };
        self.state.within(limits.bounds());
    }

    /// Asks the machine of evaluation with the block in work it reads: a
    /// rule of any layer reaches both through this, since a layer above
    /// borrows this one whole. O(1) beside what `ask` costs.
    pub(crate) fn evaluating<T>(
        &mut self,
        ask: impl FnOnce(&mut State<'s>, &Writer<'s>) -> T,
    ) -> T {
        ask(&mut self.state, &self.work)
    }

    /// The spot the driver stands at. O(1).
    pub(crate) fn driver_spot(&self) -> Spot {
        self.standing
    }

    /// The driver stands at `spot` from here (`Check::at`). O(1).
    pub(crate) fn stand_at(&mut self, spot: Spot) {
        self.standing = spot;
    }

    /// Notes a site of the block in work a rule made, with the spot the
    /// driver stands at. O(1).
    pub(crate) fn site_made(&mut self, site: Site) {
        self.sites_made.push((site, self.standing));
    }
}

/// A check at some layer: it holds the layer of work beneath its own
/// state (`Converting`, `Counting`, `Typing`, `Writing`, `Check`).
pub trait Layer<'s>: Sized {
    /// The layer of work beneath.
    fn work_layer(&mut self) -> &mut Work<'s>;

    /// The stack the walks of the check grow (`Limits::stack`). Whoever
    /// drives the rules runs a level of its own walk on it
    /// (`luminus_structures::deeper`), so one bound holds over both. O(1).
    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack;
}

impl<'s> Layer<'s> for Work<'s> {
    fn work_layer(&mut self) -> &mut Work<'s> {
        self
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.state.stack()
    }
}

/// The mark a layer of the check holds: its own parts with the mark of
/// the layer beneath, made as an attempt opens and taken back or kept as
/// it ends (`Typing::mark_whole`, which marks `Work`, `Converting` and
/// `Counting`). Each layer says its mark through this one trait, so no
/// method of a layer is taken for another's of the same name. It is not
/// `Part`, which a driver can name: `luminus_rules` does not re-export
/// it, so whoever drives the rules marks the check only through the
/// rules' brackets. O(the fields of the layers) to mark, and O(what
/// changed) to take back or keep.
pub trait CheckpointPart<'s> {
    /// Where the layer and those beneath stood as the checkpoint was made.
    type Mark;

    fn checkpoint_mark(&mut self) -> Self::Mark;

    /// Takes back what changed since the mark; the facts about levels
    /// kept since stay where `levels` says.
    fn checkpoint_back(&mut self, mark: Self::Mark, levels: Levels);

    /// Keeps what changed since the mark.
    fn checkpoint_kept(&mut self, mark: Self::Mark);
}

/// A layer of the check once its check ended: it gives back what is
/// beneath it, the layer below, and at the bottom the writer of the
/// block and its region (`Check::finish`). Not re-exported by the
/// rules, as `CheckpointPart`. O(1).
pub trait Ends<'s> {
    type Beneath;

    fn into_beneath(self) -> Self::Beneath;
}

/// What any layer runs on the layer of work beneath it, with code of its
/// own layer.
pub trait Nesting<'s>: Layer<'s> {
    /// One level of a walk of the rules that nests once for each level
    /// of what it reads. It runs on a stack that grows, so its depth is
    /// bounded by `Limits::stack`.
    ///
    /// # Errors
    ///
    /// `Bound` where the stack may grow no more, and what `inside`
    /// refuses.
    fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        deeper(self, |check| check.walk_stack(), inside)
            .unwrap_or_else(|| Err(Wrong::Bound(crate::run::Budget::Stack).into()))
    }

    /// Runs `aside` with a budget of steps of its own, whole, and gives
    /// the check back the steps it had left: what `aside` spends is
    /// spent by no answer. For what is made of an answer and read by no
    /// rule, the term of a message (`quote_settled`), so that the text
    /// does not hang on what was spent before it, and the work after it
    /// on what it spent.
    fn steps_aside<T>(&mut self, aside: impl FnOnce(&mut Self) -> T) -> T {
        luminus_structures::setting::with(self, StepsWhole, aside)
    }
}

/// A budget of steps whole for the extent of a walk (`luminus_structures`,
/// `setting.rs`): the steps the check had left are put back after.
struct StepsWhole;

impl<'s, L: Layer<'s>> luminus_structures::setting::Setting<L> for StepsWhole {
    /// The steps left before.
    type Before = u64;

    fn put(self, check: &mut L, _: luminus_structures::setting::Bracket) -> u64 {
        check.work_layer().state.steps_whole()
    }

    fn put_back(left: u64, check: &mut L, _: luminus_structures::setting::Bracket) {
        check.work_layer().state.steps_back(left);
    }
}

impl<'s, L: Layer<'s>> Nesting<'s> for L {}

impl<'s> Work<'s> {
    /// The block in work with its open entries, as one part.
    fn block(&mut self) -> Block<'_, 's> {
        Block {
            writer: &mut self.work,
            entries: &mut self.entries,
        }
    }
}

impl<'s> crate::layer::CheckpointPart<'s> for Work<'s> {
    type Mark = WorkMark<'s>;

    /// Marks this layer, to come back to with `back`. Every field is
    /// named here, so one added does not compile until it says how it
    /// comes back. O(the depth of the machine's walk).
    fn checkpoint_mark(&mut self) -> WorkMark<'s> {
        let block = self.block().mark();
        let Self {
            // Marked as one part (`Block`).
            work: _,
            entries: _,
            state: machine,
            limits,
            serials,
            // The driver says where it stands, and a site made stays in
            // the builder, given up or not.
            standing: _,
            sites_made: _,
            // Made with the check.
            in_force: _,
            // Told whatever came of the attempt, as what was read.
            rows_asked: _,
            // A check is the one it is.
            identity: _,
        } = self;
        WorkMark {
            serial: serials.mark(),
            block,
            limits: *limits,
            state: machine.mark(),
        }
    }

    /// Gives up what this layer did since a mark: the attempt, the
    /// limits, the machine, the entries made or given since, the members
    /// reserved since that no rule declared, and where the writer stood.
    fn checkpoint_back(&mut self, mark: WorkMark<'s>, _: Levels) {
        let WorkMark {
            serial,
            block,
            limits,
            state,
        } = mark;
        self.serials.back(serial);
        self.limits = limits;
        self.state.back(state);
        self.block().back(block);
    }

    /// Keeps what this layer did since a mark. The region's own mark is
    /// the layer of conversion's, which keeps it.
    fn checkpoint_kept(&mut self, mark: WorkMark<'s>) {
        let WorkMark {
            serial,
            block,
            // The limits and the machine are as the attempt left them.
            limits: _,
            state,
        } = mark;
        self.serials.keep(serial);
        self.state.keep(state);
        self.block().keep(block);
    }
}

impl<'s> crate::layer::Ends<'s> for Work<'s> {
    type Beneath = (Writer<'s>, Region);

    /// Ends the check and gives back the block in work and the region,
    /// for the next check.
    fn into_beneath(self) -> (Writer<'s>, Region) {
        (self.work, self.state.into_region())
    }
}
