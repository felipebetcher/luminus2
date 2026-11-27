//! One check: who runs the rules, and the state the rules work in.

use luminus_structures::deeper;
use luminus_terms::Term;

use crate::rules::count::{Count, CountMark};
use crate::rules::evaluate::{State, StateMark};
use crate::rules::run::{Limits, Run, Wrong};
use crate::rules::termination::{Recursion, RecursionMark};
use crate::rules::value::{Environment, Region, RegionMark, Value};

/// The rules, run by `R` over the block it has in work. The kernel makes
/// one to admit a block; an elaborator makes one for the block it writes.
pub struct Check<'s, R: Run<'s>> {
    pub(crate) run: R,
    pub(crate) state: State<'s, R::Unknown>,
    /// The log of the count of uses of the member in work.
    pub(crate) count: Count<R::Unknown, R::Place>,
    /// Whether a `type` that lacks constructors is read at the least
    /// class, for a kind found from below (`count.rs`, `kind_of`).
    pub(crate) class_least: bool,
    /// What the walks of a type are reading (`walk.rs`).
    pub(crate) walking: crate::rules::walk::Walking<R::Unknown>,
    /// Whether a fact about levels was refused since this was last
    /// lowered (`level.rs`).
    pub(crate) level_refused: bool,
    /// The mentions, in the bodies in work, of definitions whose cycle
    /// of calls is not whole (`termination.rs`).
    pub(crate) recursion: Recursion<R::Unknown, R::Place>,
    /// The reading of the turn of conversion in work, which a difference
    /// found in it rests on (`convert.rs`, `different`).
    pub(crate) comparing: Option<crate::rules::convert::Comparing<R::Unknown>>,
    /// Whether the rule that takes a part now is one that takes a frame
    /// mark: `end_cell` at its mark, a statement that opens a value.
    pub(crate) frame_taken: bool,
    /// The binder of a `Frame` of the call whose arguments are filled
    /// next, where it is a call of `end_cell`.
    pub(crate) frame_binder: Option<usize>,
    /// The variables that stand for arguments given last while the
    /// other arguments of their call are walked (`typing.rs`, `fill`).
    pub(crate) given_last: Vec<crate::rules::value::Local<R::Unknown>>,
    /// While a layout is asked by `has_layout`, what it stopped at
    /// (`layout.rs`, `stuck_on`).
    pub(crate) layout_stuck: Option<crate::rules::layout::Stuck<R::Unknown>>,
}

/// The state of a check to come back to (`Check::checkpoint`).
pub struct Checkpoint<'s, U, P> {
    region: RegionMark<U>,
    state: StateMark<'s, U>,
    count: CountMark<U, P>,
    class_least: bool,
    walking: crate::rules::walk::Walking<U>,
    level_refused: bool,
    recursion: RecursionMark<U, P>,
    comparing: Option<crate::rules::convert::Comparing<U>>,
    frame_taken: bool,
    frame_binder: Option<usize>,
    given_last: Vec<crate::rules::value::Local<U>>,
    layout_stuck: Option<crate::rules::layout::Stuck<U>>,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// A check that uses the memory of a region, emptied first.
    pub fn new(run: R, region: Region<R::Unknown>, limits: Limits) -> Self {
        Self {
            run,
            state: State::new(region, limits),
            count: Count::new(),
            frame_taken: false,
            frame_binder: None,
            given_last: Vec::new(),
            layout_stuck: None,
            class_least: false,
            walking: crate::rules::walk::Walking::new(),
            level_refused: false,
            recursion: Recursion::new(),
            comparing: None,
        }
    }

    /// Ends the check and gives back who ran it and the region, for the
    /// next check.
    pub fn finish(self) -> (R, Region<R::Unknown>) {
        (self.run, self.state.region)
    }

    pub fn run(&self) -> &R {
        &self.run
    }

    pub fn run_mut(&mut self) -> &mut R {
        &mut self.run
    }

    /// The value of a term of the block in work.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn evaluate(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let root = self.state.root;
        self.state.evaluate(&self.run, root, term, environment)
    }

    /// Marks the state of the check, to come back to with `rollback`.
    /// Checkpoints nest: the last one made is the first one closed. Every
    /// field of the check is named here, so one added does not compile
    /// until it says how it comes back. O(the depth of the walk), and
    /// what the region's checkpoint costs.
    pub fn checkpoint(&mut self) -> Checkpoint<'s, R::Unknown, R::Place> {
        let Self {
            run: _,
            state,
            count,
            class_least,
            walking,
            level_refused,
            recursion,
            comparing,
            frame_taken,
            frame_binder,
            given_last,
            layout_stuck,
        } = self;
        Checkpoint {
            region: state.region.checkpoint(),
            state: state.mark(),
            count: count.mark(),
            class_least: *class_least,
            walking: walking.clone(),
            level_refused: *level_refused,
            recursion: recursion.mark(),
            comparing: *comparing,
            frame_taken: *frame_taken,
            frame_binder: *frame_binder,
            given_last: given_last.clone(),
            layout_stuck: layout_stuck.clone(),
        }
    }

    /// Gives up what was done since a checkpoint, whatever ended it, a
    /// refusal included: the cells forced and the answers kept since are
    /// emptied, in O(1) each, every value made since is released and must
    /// not be used again, and the rest of the check is as it was. The
    /// steps spent stay spent. Whoever runs the rules takes back the
    /// unknowns it solved since.
    pub fn rollback(&mut self, checkpoint: Checkpoint<'s, R::Unknown, R::Place>) {
        let Checkpoint {
            region,
            state,
            count,
            class_least,
            walking,
            level_refused,
            recursion,
            comparing,
            frame_taken,
            frame_binder,
            given_last,
            layout_stuck,
        } = checkpoint;
        self.state.region.rollback(region);
        self.state.back(state);
        self.count.back(count);
        self.class_least = class_least;
        self.walking = walking;
        self.level_refused = level_refused;
        self.recursion.back(recursion);
        self.comparing = comparing;
        self.frame_taken = frame_taken;
        self.frame_binder = frame_binder;
        self.given_last = given_last;
        self.layout_stuck = layout_stuck;
    }

    /// Keeps what was done since a checkpoint.
    pub fn commit(&mut self, _checkpoint: Checkpoint<'s, R::Unknown, R::Place>) {
        self.state.region.commit();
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

    /// One level of a walk of the rules, or of whoever drives them,
    /// that nests once for each level of what it reads. It runs on a
    /// stack that grows, so its depth is bounded by `Limits::stack`.
    ///
    /// # Errors
    ///
    /// `Bound` where the stack may grow no more, and what `inside`
    /// refuses.
    pub fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        deeper(self, |check| &mut check.state.stack, inside)
            .unwrap_or_else(|| Err(Wrong::Bound(crate::Budget::Stack).into()))
    }
}
