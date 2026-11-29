//! One check: the block in work, and the state the rules work in.
//!
//! Time: a check is made in O(1); a checkpoint costs the depth of the
//! walk and the region's checkpoint, a rollback O(1) for each cell,
//! answer and value made since, and a commit O(1). Space: the state of
//! the walk and the region (`value.rs`).

use luminus_structures::deeper;
use luminus_terms::Term;

use crate::count::log::{Count, CountMark};
use crate::evaluate::{State, StateMark};
use crate::typing::termination::{Recursion, RecursionMark};
use crate::value::{Environment, Region, RegionMark, Value};
use crate::work::builder::Writer;
use crate::work::run::Spot;
use crate::work::run::{Limits, Wrong};
use luminus_levels::{Keeping, LevelsKept, Ranks};

/// The rules, run over a block in work. A checker makes one for the
/// block it writes, and holds its own state beside it: the check runs
/// code of whoever drives it only inside a bracket (`log.rs`,
/// `Driver`).
pub struct Check<'s> {
    /// The block in work: the writer of a block with unknowns.
    pub(crate) work: Writer<'s>,
    pub(crate) state: State<'s>,
    /// The limits of the definition in work (`within`): its budgets,
    /// which only refuse, and the tuning. Evaluation spends what they
    /// give it (`Limits::bounds`).
    pub(crate) limits: Limits,
    /// The answers conversion and the walk keep beside the values
    /// (`conversion/memos.rs`).
    pub(crate) conversion_memos: crate::conversion::memos::ConversionMemos,
    /// What the count keeps of the bodies it read (`count/memos.rs`).
    pub(crate) count_memos: crate::count::memos::CountMemos,
    /// What the rules of typing keep beside the values (`typing/memos.rs`).
    pub(crate) typing_memos: crate::typing::memos::TypingMemos,
    /// What the comparisons in work stand inside of (`convert.rs`).
    pub(crate) comparisons: crate::conversion::convert::Comparisons,
    /// Whether the rules run what the checker computes, with its memory:
    /// there an allocation never fails (`equation.rs`, `allocated_call`).
    pub(crate) checker: bool,
    /// The open entries of the block in work (`entries.rs`).
    pub(crate) entries: crate::work::entries::Entries,
    /// The log of the count of uses of the member in work.
    pub(crate) count: Count,
    /// Whether a `type` that lacks constructors is read at the least
    /// class, for a kind found from below (`log.rs`, `kind_of`).
    pub(crate) class_least: bool,
    /// What the walks of a type are reading (`walk.rs`).
    pub(crate) walking: crate::conversion::walk::Walking,
    /// Whether a fact about levels was refused since this was last
    /// lowered (`level.rs`).
    pub(crate) level_refused: bool,
    /// The mentions, in the bodies in work, of definitions whose cycle
    /// of calls is not whole (`termination.rs`).
    pub(crate) recursion: Recursion,
    /// The reading of the turn of conversion in work, which a difference
    /// found in it rests on (`convert.rs`, `different`).
    pub(crate) comparing: Option<crate::conversion::convert::Comparing>,
    /// Whether the rule that takes a part now is one that takes a frame
    /// mark: `end_cell` at its mark, a statement that opens a value.
    pub(crate) frame_taken: bool,
    /// While a layout is asked by `has_layout`, what it stopped at
    /// (`layout.rs`, `stuck_on`).
    pub(crate) layout_stuck: Option<crate::conversion::layout::Stuck>,
    /// How many checkpoints are open: the engine of the replay runs only
    /// where none is (`count_finished`), so none has to take it back.
    pub(crate) attempts: u32,
    /// The attempts made and given up, by their serials (`Attempts`):
    /// what a rule handed out inside one given up is refused where it is
    /// taken.
    pub(crate) serials: Attempts,
    /// The rules of computation in force for the block in work.
    pub(crate) in_force: crate::work::rules_in_force::InForce<'s>,
    /// Where what stands is refused where a member not decided yet, or a
    /// statement reserved in front, turns out an action: a call of it
    /// where nothing runs, in the order the rules told it (`lean`).
    pub(crate) leans_at: Vec<(crate::work::entries::Leaned, Spot)>,
    /// The spot the driver stands at (`Check::at`): where a walk taken
    /// up stands, which is not the spot its count blames.
    pub(crate) standing: Spot,
    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at, in the order made (`new_site`).
    pub(crate) sites_made: Vec<(luminus_terms::Site, Spot)>,
    /// The members the library answers rows with (`stated.rs`): given by
    /// the driver.
    pub(crate) stated: crate::work::stated::RowsInForce<'s>,
    /// Each row a rule asked since the driver last took them, once, in
    /// the order asked (`take_rows_asked`).
    pub(crate) rows_asked: luminus_structures::Set<crate::work::stated::StatedRow>,
    /// The level of the sort of each binder of each type of a constructor
    /// a rule typed for a block being written, by its term: the rule of
    /// the constructor reads it where the constructor is declared
    /// (`declare_constructor`).
    pub(crate) field_levels: luminus_structures::Map<Term, Vec<crate::conversion::level::Found>>,
    /// What the statements that ended logged, held against what the
    /// block states where it ends (`ends.rs`).
    pub(crate) ended: crate::statements::ends::Ended,
    /// Whether the driver of a finished term reads a term written back from values
    /// (`written_typed`), whose parts the rules that made the values
    /// compared already: a comparison it leaves blocked is owed, and
    /// told to whoever runs the rules (`Waiting::handed_back`).
    pub(crate) reading_back: bool,
    /// The comparisons the walk went on past while conversion left them
    /// blocked (`owed.rs`).
    pub(crate) owing: crate::typing::owed::Owing,
    /// The facts about levels the rules ask, which a check that writes a
    /// block keeps (`new`, `luminus_levels`); none for a check that asks
    /// (`asking`).
    keeping: Option<Box<Keeping<'s>>>,
    /// The identity of the check, one for each made in the run
    /// (`Identity`): what a bracket lends and a part was made in is this
    /// check, and no other put in its place.
    pub(crate) identity: Identity,
    /// Whether a bracket closed on this check that opened on another
    /// (`bracket_closes`), or a statement was started inside a bracket
    /// (`statement_starts`): it ends no statement and is admitted nowhere.
    pub(crate) replaced: bool,
}

/// The identity of a check. A bracket lends the check to code that is
/// given it whole (`log.rs`, `Driver`), which could put another check
/// in its place; a bracket that closes on a check other than the one it
/// opened on leaves that one unable to end a statement or to be
/// admitted, and the one it opened on keeps its bracket open, so neither
/// stands (`bracket_closes`). A part is taken only by the check it was
/// made in (`Check::take`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Identity(u64);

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
/// serial of the innermost attempt open where it was made, and so does a
/// step that asks a part, through the `Expected` it asks at
/// (`Check::asked_at`) or, for a rule whose premises are parts, its own
/// (`PartAsking`); a rule refuses it where that attempt was given up
/// (`Check::outlived`): what it names, terms,
/// values, refinements and records of the log, were taken back, and
/// their numbers may name others since. No type can carry this: an
/// attempt is a run of the driver's code, and what it answers is the
/// driver's. O(1) to open or keep an attempt, O(the ranges it covers)
/// to give one up, and O(log of the ranges) to ask of a serial. Space:
/// one range for each attempt given up that no later one covers.
#[derive(Clone, Debug, Default)]
pub(crate) struct Attempts {
    made: u32,
    open: Vec<u32>,
    given_up: Vec<(u32, u32)>,
}

impl Attempts {
    /// The innermost attempt open; none is 0.
    pub(crate) fn now(&self) -> u32 {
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

/// The state of a check to come back to (`Check::checkpoint`), with
/// where the writer stood there.
pub struct Checkpoint<'s> {
    serial: u32,
    stood: (luminus_terms::Depth, Environment),
    region: RegionMark,
    limits: Limits,
    conversion_memos: crate::conversion::memos::ConversionMemosMark,
    count_memos: crate::count::memos::CountMemosMark,
    typing_memos: crate::typing::memos::TypingMemosMark,
    comparisons: crate::conversion::convert::Comparisons,
    checker: bool,
    state: StateMark<'s>,
    count: CountMark,
    entries: crate::work::entries::EntriesMark,
    class_least: bool,
    walking: crate::conversion::walk::Walking,
    level_refused: bool,
    recursion: RecursionMark,
    comparing: Option<crate::conversion::convert::Comparing>,
    frame_taken: bool,
    layout_stuck: Option<crate::conversion::layout::Stuck>,
    leans_at: usize,
    owing: crate::typing::owed::OwingMark,
    facts: Option<luminus_levels::Mark>,
}

impl<'s> Check<'s> {
    /// A check of the block in work `work`, that uses the memory of a
    /// region, emptied first. It keeps each fact about levels the rules
    /// ask, with whoever finds the ranks, and the block states the
    /// levels it kept where it is admitted (`ends.rs`, `Judged::admit`).
    pub fn new(
        work: Writer<'s>,
        region: Region,
        limits: Limits,
        ranks: impl Ranks + 'static,
    ) -> Self {
        let mut check = Self::asking(work, region, limits);
        let stack = luminus_structures::GrowingStack::new(limits.stack, limits.tuning.stacks);
        check.keeping = Some(Box::new(Keeping::new(limits.steps, stack, Box::new(ranks))));
        check
    }

    /// A check that keeps no fact about levels: each it is asked holds.
    /// It writes no block that is admitted, and asks of blocks that
    /// stood (`rule_stands.rs`).
    pub(crate) fn asking(work: Writer<'s>, region: Region, limits: Limits) -> Self {
        Self {
            work,
            state: State::new(region, limits.bounds()),
            limits,
            conversion_memos: crate::conversion::memos::ConversionMemos::new(),
            count_memos: crate::count::memos::CountMemos::new(),
            typing_memos: crate::typing::memos::TypingMemos::new(),
            comparisons: crate::conversion::convert::Comparisons::default(),
            checker: false,
            entries: crate::work::entries::Entries::new(),
            count: Count::new(),
            frame_taken: false,
            layout_stuck: None,
            attempts: 0,
            serials: Attempts::default(),
            class_least: false,
            walking: crate::conversion::walk::Walking::new(),
            level_refused: false,
            recursion: Recursion::new(),
            comparing: None,
            in_force: crate::work::rules_in_force::InForce::default(),
            leans_at: Vec::new(),
            standing: Spot::default(),
            sites_made: Vec::new(),
            stated: crate::work::stated::RowsInForce::default(),
            rows_asked: luminus_structures::Set::new(),
            field_levels: luminus_structures::Map::default(),
            ended: crate::statements::ends::Ended::default(),
            identity: Identity::next(),
            replaced: false,
            reading_back: false,
            owing: crate::typing::owed::Owing::default(),
            keeping: None,
        }
    }

    /// What was kept of the levels, once the walk ended; none where the
    /// check kept none (`asking`).
    pub(crate) fn take_levels(&mut self) -> Option<LevelsKept> {
        Some(self.keeping.take()?.end())
    }

    /// What the facts kept so far state of the levels, for members of the
    /// block in work set apart in a block of their own (`Writer::freeze_group`),
    /// read by the sites of that block (`Admissions::admit_shape`); none
    /// where the check keeps no facts. The facts stay as they are.
    /// O(the facts kept, and the ranks found).
    pub(crate) fn levels_set_apart(&mut self) -> Option<LevelsKept> {
        Some(self.keeping.as_deref_mut()?.so_far())
    }

    /// Closes the sort of each `type` set apart in a block of their own,
    /// `sites` giving for each site of the block in work the site of
    /// that block: the block states what the sort is the `max` of, so
    /// from here on the facts read the sort as that `max`, and nothing
    /// the block in work asks of it makes it greater (`Keeping::close`).
    /// O(the sorts of the block in work).
    pub(crate) fn close_sorts(&mut self, sites: &[Option<luminus_terms::Site>]) {
        if let Some(keeping) = self.keeping.as_deref_mut() {
            keeping.close(sites);
        }
    }

    /// The site of the block in work that the last fact about levels
    /// refused names, where one was: where a cycle of levels is said.
    #[must_use]
    pub fn level_blamed(&self) -> Option<luminus_terms::Site> {
        self.keeping.as_deref().and_then(Keeping::blamed)
    }

    /// The facts kept, where the check keeps them.
    pub(crate) fn kept(&mut self) -> Option<&mut Keeping<'s>> {
        self.keeping.as_deref_mut()
    }

    /// Whether the check keeps the facts about levels it is asked.
    pub(crate) fn keeps_facts(&self) -> bool {
        self.keeping.is_some()
    }

    /// Ends the check and gives back the block in work and the region,
    /// for the next check. The rules' own: the writer leaves a check
    /// only frozen (`Check::freeze`).
    pub(crate) fn finish(self) -> (Writer<'s>, Region) {
        (self.work, self.state.into_region())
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

    /// Marks the state of the check, to come back to with `rollback`.
    /// Checkpoints nest: the last one made is the first one closed. Every
    /// field of the check is named here, so one added does not compile
    /// until it says how it comes back. O(the depth of the walk), and
    /// what the region's checkpoint costs.
    pub fn checkpoint(&mut self) -> Checkpoint<'s> {
        let Self {
            // The block in work: what a checkpoint gives up of it is the
            // entries' (`Entries::back`) and the binders the writer opened
            // since (`Work::stand_back`).
            work,
            state,
            limits,
            conversion_memos,
            count_memos,
            typing_memos,
            comparisons,
            checker,
            entries,
            count,
            class_least,
            walking,
            level_refused,
            recursion,
            comparing,
            frame_taken,
            layout_stuck,
            attempts,
            serials,
            // The driver gives it, between its attempts.
            in_force: _,
            leans_at,
            // The driver says where it stands, and a site made stays in
            // the builder, given up or not.
            standing: _,
            sites_made: _,
            // The driver gives them, between its attempts.
            stated: _,
            // Told whatever came of the attempt, as what was read.
            rows_asked: _,
            // Read by the term of a type a rule typed: a term of an
            // attempt given up is declared nowhere.
            field_levels: _,
            // Kept where a statement ends, which no attempt cuts.
            ended: _,
            // Set and cleared around one reading, which no attempt cuts.
            reading_back: _,
            owing,
            keeping,
            // A check is the one it is.
            identity: _,
            // What no attempt takes back.
            replaced: _,
        } = self;
        *attempts += 1;
        Checkpoint {
            serial: serials.opens(),
            stood: (work.depth(), work.environment_now()),
            region: state.region_mut().checkpoint(),
            limits: *limits,
            conversion_memos: conversion_memos.mark(),
            count_memos: count_memos.mark(),
            typing_memos: typing_memos.mark(),
            comparisons: comparisons.clone(),
            checker: *checker,
            state: state.mark(),
            count: count.mark(),
            entries: entries.mark(),
            class_least: *class_least,
            walking: walking.clone(),
            level_refused: *level_refused,
            recursion: recursion.mark(),
            comparing: *comparing,
            frame_taken: *frame_taken,
            layout_stuck: layout_stuck.clone(),
            leans_at: leans_at.len(),
            owing: owing.mark(),
            facts: keeping.as_deref().map(Keeping::mark),
        }
    }

    /// Gives up what was done since a checkpoint, whatever ended it, a
    /// refusal included: the cells forced and the answers kept since are
    /// emptied, in O(1) each, every value made since is released and must
    /// not be used again, the facts about levels kept since are
    /// forgotten, the open entries made since are given up and those
    /// given a value since are open again, the binders the writer opened
    /// since are closed with no term and it stands where it stood, and
    /// the rest of the check is as it was. The steps spent stay spent.
    pub fn rollback(&mut self, checkpoint: Checkpoint<'s>) {
        let Checkpoint {
            serial,
            stood,
            region,
            limits,
            conversion_memos,
            count_memos,
            typing_memos,
            comparisons,
            checker,
            state,
            count,
            entries,
            class_least,
            walking,
            level_refused,
            recursion,
            comparing,
            frame_taken,
            layout_stuck,
            leans_at,
            owing,
            facts,
        } = checkpoint;
        self.serials.given_up(serial);
        self.state
            .region_mut()
            .rollback(region, &mut self.conversion_memos);
        self.conversion_memos.back(conversion_memos);
        self.count_memos.back(count_memos);
        self.typing_memos.back(typing_memos);
        self.limits = limits;
        self.comparisons = comparisons;
        self.checker = checker;
        self.state.back(state);
        self.count.back(count);
        self.entries.back(entries, &mut self.work);
        self.class_least = class_least;
        self.walking = walking;
        self.level_refused = level_refused;
        self.recursion.back(recursion);
        self.comparing = comparing;
        self.frame_taken = frame_taken;
        self.layout_stuck = layout_stuck;
        self.leans_at.truncate(leans_at);
        self.owing.back(owing);
        if let (Some(keeping), Some(facts)) = (self.keeping.as_deref_mut(), facts) {
            keeping.back(facts);
        }
        self.work.stand_back(stood.0, stood.1);
        self.attempts -= 1;
        if self.attempts == 0 {
            self.entries.settled();
            self.owing.settled();
        }
    }

    /// Gives up what was done since a checkpoint as `rollback` does, but
    /// for the facts about levels kept since, which stay: for a term read
    /// aside that stands in the block, whose levels are those its reading
    /// asked (`Check::shown`).
    pub(crate) fn rollback_keeping_levels(&mut self, mut checkpoint: Checkpoint<'s>) {
        checkpoint.facts = None;
        self.rollback(checkpoint);
    }

    /// Keeps what was done since a checkpoint.
    pub fn commit(&mut self, checkpoint: Checkpoint<'s>) {
        self.serials.kept(checkpoint.serial);
        self.attempts -= 1;
        if self.attempts == 0 {
            self.entries.settled();
            self.owing.settled();
        }
        self.state.region_mut().commit();
        self.count_memos.commit();
        self.typing_memos.commit();
    }

    /// Whether what was made in the attempt of this serial outlived it:
    /// that attempt, or one around it, was given up (`Attempts`). O(log
    /// of the attempts given up).
    pub(crate) fn outlived(&self, serial: u32) -> bool {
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

    /// Notes that what stands at a spot is refused where what it leaned
    /// on turns out an action: a call of it where nothing runs.
    pub fn lean(&mut self, leaned: crate::work::entries::Leaned, spot: Spot) {
        self.leans_at.push((leaned, spot));
    }

    /// The spots noted since this was last asked, each with what it
    /// leaned on, in the order they were noted (`lean`).
    pub fn take_leans(&mut self) -> Vec<(crate::work::entries::Leaned, Spot)> {
        std::mem::take(&mut self.leans_at)
    }

    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at when it was made, in the order made.
    #[must_use]
    pub fn sites_made(&self) -> &[(luminus_terms::Site, Spot)] {
        &self.sites_made
    }

    /// Gives the rules of computation in force for the block in work,
    /// which a check reads from then on. A check has none until given.
    pub fn rules_in_force(&mut self, in_force: crate::work::rules_in_force::InForce<'s>) {
        self.in_force = in_force;
    }

    /// Gives the members the library answers rows with, which a check
    /// reads from then on. A check has none until given.
    pub fn rows_in_force(&mut self, stated: crate::work::stated::RowsInForce<'s>) {
        self.stated = stated;
    }

    /// The member that answers a row, told to the driver
    /// (`take_rows_asked`). O(1) expected.
    pub(crate) fn stated_row(
        &mut self,
        row: crate::work::stated::StatedRow,
    ) -> Option<(
        &'s std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
    )> {
        self.rows_asked.insert(row);
        self.stated.member(row)
    }

    /// The rows the rules asked since this was last asked, each once, in
    /// the order first asked: whoever drives says what they rest on. The
    /// check keeps them all for the admission of the block (`ends.rs`).
    pub fn take_rows_asked(&mut self) -> Vec<crate::work::stated::StatedRow> {
        let asked: Vec<_> = self.rows_asked.drain().collect();
        self.ended.rows_asked.extend(asked.iter().copied());
        asked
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

    /// Runs `aside` with a budget of steps of its own, whole, and gives
    /// the check back the steps it had left: what `aside` spends is
    /// spent by no answer. For what is made of an answer and read by no
    /// rule, the term of a message (`quote_settled`), so that the text
    /// does not hang on what was spent before it, and the work after it
    /// on what it spent.
    pub(crate) fn steps_aside<T>(&mut self, aside: impl FnOnce(&mut Self) -> T) -> T {
        let left = self.state.steps_whole();
        let made = aside(self);
        self.state.steps_back(left);
        made
    }

    /// The stack the walks of the check grow (`Limits::stack`). Whoever
    /// drives the rules runs a level of its own walk on it
    /// (`luminus_structures::deeper`), so one bound holds over both. O(1).
    pub fn stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.state.stack()
    }

    /// One level of a walk of the rules that nests once for each level
    /// of what it reads. It runs on a stack that grows, so its depth is
    /// bounded by `Limits::stack`.
    ///
    /// # Errors
    ///
    /// `Bound` where the stack may grow no more, and what `inside`
    /// refuses.
    pub(crate) fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        deeper(self, |check| check.state.stack(), inside)
            .unwrap_or_else(|| Err(Wrong::Bound(crate::Budget::Stack).into()))
    }
}
