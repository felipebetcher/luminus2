//! One check: the block in work, and the state the rules work in.
//!
//! Time: a check is made in O(1); a checkpoint costs the depth of the
//! walk and the region's checkpoint, a rollback O(1) for each cell,
//! answer and value made since, and a commit O(1). Space: the state of
//! the walk and the region (`value.rs`).

use luminus_structures::deeper;
use luminus_terms::Term;

use crate::rules::count::{Count, CountMark, Spot};
use crate::rules::evaluate::{State, StateMark};
use crate::rules::facts::{FactsMark, Keeping};
use crate::rules::run::{Limits, Wrong};
use crate::rules::termination::{Recursion, RecursionMark};
use crate::rules::typed::Work;
use crate::rules::value::{Environment, Region, RegionMark, Value};

/// The rules, run over a block in work. The kernel makes one to admit a
/// frozen block; an elaborator makes one for the block it writes, and
/// holds its own state beside it: the check calls no code of whoever
/// drives it, which opens brackets around its own (`count.rs`,
/// `Bracket`).
pub struct Check<'s> {
    /// The block in work: the frozen block the kernel reads, or the
    /// writer of a block with unknowns (`typed.rs`, `Work`).
    pub(crate) work: Work<'s>,
    pub(crate) state: State<'s>,
    /// The open entries of the block in work (`entries.rs`): none for a
    /// run that reads a frozen block.
    pub(crate) entries: crate::rules::entries::Entries,
    /// The log of the count of uses of the member in work.
    pub(crate) count: Count,
    /// Whether a `type` that lacks constructors is read at the least
    /// class, for a kind found from below (`count.rs`, `kind_of`).
    pub(crate) class_least: bool,
    /// What the walks of a type are reading (`walk.rs`).
    pub(crate) walking: crate::rules::walk::Walking,
    /// Whether a fact about levels was refused since this was last
    /// lowered (`level.rs`).
    pub(crate) level_refused: bool,
    /// The mentions, in the bodies in work, of definitions whose cycle
    /// of calls is not whole (`termination.rs`).
    pub(crate) recursion: Recursion,
    /// The reading of the turn of conversion in work, which a difference
    /// found in it rests on (`convert.rs`, `different`).
    pub(crate) comparing: Option<crate::rules::convert::Comparing>,
    /// Whether the rule that takes a part now is one that takes a frame
    /// mark: `end_cell` at its mark, a statement that opens a value.
    pub(crate) frame_taken: bool,
    /// While a layout is asked by `has_layout`, what it stopped at
    /// (`layout.rs`, `stuck_on`).
    pub(crate) layout_stuck: Option<crate::rules::layout::Stuck>,
    /// How many checkpoints are open: the engine of the replay runs only
    /// where none is (`count_finished`), so none has to take it back.
    pub(crate) attempts: u32,
    /// The rules of computation in force for the block in work.
    pub(crate) in_force: crate::rules::rules_in_force::InForce<'s>,
    /// Where what stands is refused where a member not decided yet, or a
    /// statement reserved in front, turns out an action: a call of it
    /// where nothing runs, in the order the rules told it (`lean`).
    pub(crate) leans_at: Vec<(crate::rules::action::Leaned, Spot)>,
    /// The spot the driver stands at (`Check::at`): where a walk taken
    /// up stands, which is not the spot its count blames.
    pub(crate) standing: Spot,
    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at, in the order made (`new_site`).
    pub(crate) sites_made: Vec<(luminus_terms::Site, Spot)>,
    /// What the frozen block states it read beside its terms, by the
    /// role a rule asks and the member it names, for a run that reads
    /// it (`Check::stated_mention`).
    pub(crate) stated_reads: Option<&'s crate::rules::known::StatedReads>,
    /// The members the library answers rows with (`stated.rs`): given by
    /// the driver.
    pub(crate) stated: crate::rules::stated::RowsInForce<'s>,
    /// Each row a rule asked since the driver last took them, once, in
    /// the order asked (`take_rows_asked`).
    pub(crate) rows_asked: luminus_structures::Set<crate::rules::stated::StatedRow>,
    /// The level of the sort of each binder of each type of a constructor
    /// a rule typed for a block being written, by its term: the rule of
    /// the constructor reads it where the constructor is declared
    /// (`declare_constructor`).
    pub(crate) field_levels: luminus_structures::Map<Term, Vec<crate::rules::level::Found>>,
    /// What the statements that ended logged, held against what the
    /// block states where it ends (`ends.rs`).
    pub(crate) ended: crate::rules::ends::Ended,
    /// Whether the kernel's driver reads a term written back from values
    /// (`written_typed`), whose parts the rules that made the values
    /// compared already: a comparison it leaves blocked is handed back.
    pub(crate) reading_back: bool,
    /// The comparisons the kernel's driver left blocked reading a term
    /// written back: it takes the part at its type, and whoever runs the
    /// rules asks each again (`take_handed_back`), as a rule that waits
    /// hands its comparison to its driver.
    pub(crate) handed_back: Vec<crate::rules::undecided::Comparison>,
    /// The facts about levels the rules ask, where the check keeps them:
    /// the kernel's walk keeps each, an elaborator's none (`facts.rs`).
    /// Given when the check is made, and only there.
    keeping: Option<Box<Keeping<'s>>>,
}

/// The state of a check to come back to (`Check::checkpoint`), with
/// where the writer stood there.
pub struct Checkpoint<'s> {
    stood: (u32, Environment),
    region: RegionMark,
    state: StateMark<'s>,
    count: CountMark,
    entries: crate::rules::entries::EntriesMark,
    class_least: bool,
    walking: crate::rules::walk::Walking,
    level_refused: bool,
    recursion: RecursionMark,
    comparing: Option<crate::rules::convert::Comparing>,
    frame_taken: bool,
    layout_stuck: Option<crate::rules::layout::Stuck>,
    leans_at: usize,
    handed_back: usize,
    facts: Option<FactsMark>,
}

impl<'s> Check<'s> {
    /// A check of the block in work `work`, that uses the memory of a
    /// region, emptied first, and keeps no fact about levels: each it is
    /// asked holds.
    pub fn new(work: Work<'s>, region: Region, limits: Limits) -> Self {
        Self {
            work,
            state: State::new(region, limits),
            entries: crate::rules::entries::Entries::new(),
            count: Count::new(),
            frame_taken: false,
            layout_stuck: None,
            attempts: 0,
            class_least: false,
            walking: crate::rules::walk::Walking::new(),
            level_refused: false,
            recursion: Recursion::new(),
            comparing: None,
            in_force: crate::rules::rules_in_force::InForce::default(),
            leans_at: Vec::new(),
            standing: Spot::default(),
            sites_made: Vec::new(),
            stated_reads: None,
            stated: crate::rules::stated::RowsInForce::default(),
            rows_asked: luminus_structures::Set::new(),
            field_levels: luminus_structures::Map::default(),
            ended: crate::rules::ends::Ended::default(),
            reading_back: false,
            handed_back: Vec::new(),
            keeping: None,
        }
    }

    /// Runs `walk` over a check that keeps each fact about levels its
    /// rules ask and asks who finds the ranks whether it can stand: the
    /// kernel's. Gives back what `walk` answered, the region,
    /// and the facts kept, which only this gives.
    pub(crate) fn keeping<T>(
        work: Work<'s>,
        region: Region,
        limits: Limits,
        keeping: Keeping<'s>,
        walk: impl FnOnce(&mut Self) -> T,
    ) -> (T, Region, Keeping<'s>) {
        let mut check = Self::new(work, region, limits);
        check.keeping = Some(Box::new(keeping));
        let walked = walk(&mut check);
        let keeping = check
            .keeping
            .take()
            .expect("only `keeping` sets what is kept");
        let (_, region) = check.finish();
        (walked, region, *keeping)
    }

    /// Keeps, from here on, each fact about levels the rules ask, with
    /// whoever finds the ranks: the check of a block being written, whose
    /// levels are stated where it is frozen (`take_levels`).
    pub fn keep_levels(&mut self, ranks: impl crate::rules::facts::Ranks + 'static) {
        let limits = self.limits();
        self.keeping = Some(Box::new(Keeping::new(limits, Box::new(ranks))));
    }

    /// What was kept of the levels since `keep_levels`, once the walk
    /// ended; none where the check kept none.
    pub fn take_levels(&mut self) -> Option<crate::rules::facts::LevelsKept> {
        let keeping = self.keeping.take()?;
        let blamed = keeping.blamed();
        Some(crate::rules::facts::LevelsKept {
            recorded: keeping.finish(),
            blamed,
        })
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
    /// for the next check. The kernel's own: the writer leaves a check
    /// only frozen (`Check::freeze`).
    pub(crate) fn finish(self) -> (Work<'s>, Region) {
        (self.work, self.state.region)
    }

    /// The value of a term of the block in work.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn evaluate(&mut self, term: Term, environment: Environment) -> Result<Value, Wrong> {
        let root = self.state.root;
        self.state.evaluate(&self.work, root, term, environment)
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
            // The driver gives it, between its attempts.
            in_force: _,
            leans_at,
            // The driver says where it stands, and a site made stays in
            // the builder, given up or not.
            standing: _,
            sites_made: _,
            // The block states them, and the check is given them once.
            stated_reads: _,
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
            handed_back,
            keeping,
        } = self;
        *attempts += 1;
        Checkpoint {
            stood: (work.depth(), work.environment_now()),
            region: state.region.checkpoint(),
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
            handed_back: handed_back.len(),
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
            stood,
            region,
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
            handed_back,
            facts,
        } = checkpoint;
        self.state.region.rollback(region);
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
        self.handed_back.truncate(handed_back);
        if let (Some(keeping), Some(facts)) = (self.keeping.as_deref_mut(), facts) {
            keeping.back(facts);
        }
        self.work.stand_back(stood.0, stood.1);
        self.attempts -= 1;
        if self.attempts == 0 {
            self.entries.settled();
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
    pub fn commit(&mut self, _checkpoint: Checkpoint<'s>) {
        self.attempts -= 1;
        if self.attempts == 0 {
            self.entries.settled();
        }
        self.state.region.commit();
    }

    /// Stands at a position of the clock of the block in work, with its
    /// first `declared` members declared: what a mention of a member of
    /// it reads there (`Read::written`). A check stands after all the
    /// block wrote until told otherwise. What was found at another
    /// position is not read here (`position_moved`).
    pub fn stand_at(&mut self, position: u32, declared: u32) {
        self.state.stand_at(position, declared);
        self.position_moved();
    }

    /// Notes that what stands at a spot is refused where what it leaned
    /// on turns out an action: a call of it where nothing runs.
    pub fn lean(&mut self, leaned: crate::rules::action::Leaned, spot: Spot) {
        self.leans_at.push((leaned, spot));
    }

    /// The spots noted since this was last asked, each with what it
    /// leaned on, in the order they were noted (`lean`).
    pub fn take_leans(&mut self) -> Vec<(crate::rules::action::Leaned, Spot)> {
        std::mem::take(&mut self.leans_at)
    }

    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at when it was made, in the order made.
    #[must_use]
    pub fn sites_made(&self) -> &[(luminus_terms::Site, Spot)] {
        &self.sites_made
    }

    /// The sites made, as `sites_made`, taken: what the walk of the block
    /// in work made once it is done.
    pub fn take_sites(&mut self) -> Vec<(luminus_terms::Site, Spot)> {
        std::mem::take(&mut self.sites_made)
    }

    /// Keeps what the rules read of other blocks from now on, for
    /// `take_reads`.
    pub fn keep_reads(&mut self) {
        self.state.reads.get_or_insert_default();
    }

    /// What the rules read of the members of other blocks since this was
    /// last asked, each part once, in the order it was first read: the
    /// one list of what the block in work rests on outside itself.
    pub fn take_reads(
        &mut self,
    ) -> Vec<(
        &'s std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
        crate::rules::run::Part,
    )> {
        self.state.take_reads()
    }

    /// Gives the rules of computation in force for the block in work,
    /// which a check reads from then on. A check has none until given.
    pub fn rules_in_force(&mut self, in_force: crate::rules::rules_in_force::InForce<'s>) {
        self.in_force = in_force;
    }

    /// Gives the members the library answers rows with, which a check
    /// reads from then on. A check has none until given.
    pub fn rows_in_force(&mut self, stated: crate::rules::stated::RowsInForce<'s>) {
        self.stated = stated;
    }

    /// The member that answers a row, told to the driver
    /// (`take_rows_asked`). O(1) expected.
    pub(crate) fn stated_row(
        &mut self,
        row: crate::rules::stated::StatedRow,
    ) -> Option<(
        &'s std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
    )> {
        self.rows_asked.insert(row);
        self.stated.member(row)
    }

    /// The comparisons the kernel's driver left blocked reading terms
    /// written back since this was last asked (`handed_back`), for
    /// whoever runs the rules to ask again. An attempt given up takes back
    /// those it handed. O(1) beside the list.
    pub fn take_handed_back(&mut self) -> Vec<crate::rules::undecided::Comparison> {
        std::mem::take(&mut self.handed_back)
    }

    /// The rows the rules asked since this was last asked, each once, in
    /// the order first asked: whoever drives says what they rest on.
    pub fn take_rows_asked(&mut self) -> Vec<crate::rules::stated::StatedRow> {
        self.rows_asked.drain().collect()
    }

    /// Says which `type` of the block in work has its constructors being
    /// written, if one has: its class is not final until it has the
    /// last. Gives the one said before.
    pub fn forming(
        &mut self,
        former: Option<luminus_terms::Member>,
    ) -> Option<luminus_terms::Member> {
        self.state.forming(former)
    }

    /// The limits of the definition in work: each budget of the run, or
    /// `n` times each under `budget(n)`.
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.state.limits
    }

    /// From here on, the check spends within `limits`, each budget whole
    /// again: whoever drives it calls this as each definition begins.
    pub fn within(&mut self, limits: Limits) {
        self.state.within(limits);
    }

    /// The steps the check took since it was made, whatever budget each
    /// was spent within.
    #[must_use]
    pub fn steps_taken(&self) -> u64 {
        self.state.taken
    }

    /// Runs `aside` with a budget of steps of its own, whole, and gives
    /// the check back the steps it had left: what `aside` spends is
    /// spent by no answer. For what is made of an answer and read by no
    /// rule, the term of a message (`quote_settled`), so that the text
    /// does not hang on what was spent before it, and the work after it
    /// on what it spent.
    pub(crate) fn steps_aside<T>(&mut self, aside: impl FnOnce(&mut Self) -> T) -> T {
        let left = self.state.steps;
        self.state.steps = self.state.limits.steps;
        let made = aside(self);
        self.state.steps = left;
        made
    }

    /// The stack the walks of the check grow (`Limits::stack`). Whoever
    /// drives the rules runs a level of its own walk on it
    /// (`luminus_structures::deeper`), so one bound holds over both. O(1).
    pub fn stack(&mut self) -> &mut luminus_structures::GrowingStack {
        &mut self.state.stack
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
        deeper(self, |check| &mut check.state.stack, inside)
            .unwrap_or_else(|| Err(Wrong::Bound(crate::Budget::Stack).into()))
    }
}
