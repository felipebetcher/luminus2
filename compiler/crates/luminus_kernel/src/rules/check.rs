//! One check: who runs the rules, and the state the rules work in.

use luminus_structures::deeper;
use luminus_terms::Term;

use crate::rules::class::Inside;
use crate::rules::count::Count;
use crate::rules::evaluate::State;
use crate::rules::run::{Limits, Run, Wrong};
use crate::rules::termination::Recursion;
use crate::rules::value::{Checkpoint, Environment, Region, Value};

/// The rules, run by `R` over the block it has in work. The kernel makes
/// one to admit a block; an elaborator makes one for the block it writes.
pub struct Check<'s, R: Run<'s>> {
    pub(crate) run: R,
    pub(crate) state: State<'s, R::Unknown>,
    /// The log of the count of uses of the member in work.
    pub(crate) count: Count<R::Unknown, R::Place>,
    /// The types whose class is being found, outermost first.
    pub(crate) classes_inside: Vec<Inside>,
    /// The outermost of them that a type inside it met again.
    pub(crate) class_met_again: usize,
    /// Whether the classes of two arguments are being compared, to tell
    /// whether a type is met again (`class.rs`, `same_instance`).
    pub(crate) class_of_argument: bool,
    /// Whether a class was found from a `type` of the block in work that
    /// lacks constructors, since this was last lowered: such a class is
    /// not final, and is not kept.
    pub(crate) class_unwhole: bool,
    /// Whether a `type` that lacks constructors is read at the least
    /// class, for a kind found from below (`count.rs`, `kind_of`).
    pub(crate) class_least: bool,
    /// The types inside which a type that may hold a code address is
    /// looked for (`action.rs`).
    pub(crate) codes_inside: Vec<Inside>,
    /// Whether a fact about levels was refused since this was last
    /// lowered (`level.rs`).
    pub(crate) level_refused: bool,
    /// The mentions, in the bodies in work, of definitions whose cycle
    /// of calls is not whole (`termination.rs`).
    pub(crate) recursion: Recursion<R::Unknown, R::Place>,
    /// The unknown a rule of computation waited on since this was last
    /// taken: a comparison that would answer that two values differ is
    /// stuck on it (`computation.rs`).
    pub(crate) rule_waits: Option<R::Unknown>,
    /// Whether the rule that takes a part now is one that takes a frame
    /// mark: `end_cell` at its mark, a statement that opens a value.
    pub(crate) frame_taken: bool,
    /// The binder of a `Frame` of the call whose arguments are filled
    /// next, where it is a call of `end_cell`.
    pub(crate) frame_binder: Option<usize>,
    /// The variables that stand for arguments given last while the
    /// other arguments of their call are walked (`typing.rs`, `fill`).
    pub(crate) given_last: Vec<crate::rules::value::Local<R::Unknown>>,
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
            classes_inside: Vec::new(),
            class_met_again: usize::MAX,
            class_of_argument: false,
            class_unwhole: false,
            class_least: false,
            codes_inside: Vec::new(),
            level_refused: false,
            recursion: Recursion::new(),
            rule_waits: None,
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
    /// Checkpoints nest: the last one made is the first one closed.
    pub fn checkpoint(&mut self) -> Checkpoint {
        let mut checkpoint = self.state.region.checkpoint();
        checkpoint.count = self.count.written();
        checkpoint.mentions = self.recursion.written();
        checkpoint
    }

    /// Gives up what was done since a checkpoint: the cells forced and the
    /// answers kept since are emptied, in O(1) each, and every value made
    /// since is released and must not be used again. Whoever runs the
    /// rules takes back the unknowns it solved since.
    pub fn rollback(&mut self, checkpoint: Checkpoint) {
        self.state.region.rollback(&checkpoint);
        self.count.truncate(checkpoint.count);
        self.recursion.truncate(checkpoint.mentions);
    }

    /// Keeps what was done since a checkpoint.
    pub fn commit(&mut self, _checkpoint: Checkpoint) {
        self.state.region.commit();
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
            .unwrap_or_else(|| Err(Wrong::Bound.into()))
    }
}
