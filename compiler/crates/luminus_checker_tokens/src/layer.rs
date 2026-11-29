//! The layer of the search for tokens and of the stages that fill what a
//! statement left open: the layer below it (`luminus_checker_state`, `layer.rs`) and what
//! only this layer and the walk above read: the statements reserved in
//! front and the sequences that ended, the accesses thawed, the fuels of
//! the join points, what a statement reserved in front gave, the uses of
//! a lambda's environment, and the steps of this layer that wait.
//!
//! **An attempt.** `mark_own` names each field and how it comes back: a
//! table changed in place by its trail, a log by its length.
//! O(the fields) to mark and O(what changed) to take back.

use luminus_rules::terms::Unknown;
use luminus_rules::{Local, Value};
use luminus_structures::{TrailMark, TrailedMap};
use luminus_syntax::Statement;

use crate::waiting::{Claim, Postponed, TokensStep};
use luminus_checker_asking::layer::Asking;
use luminus_checker_search::layer::Searching;
use luminus_checker_state::checker::{Checker, Parts};
use luminus_checker_state::context::{Context, Framed};
use luminus_checker_state::layer::Reaches;
use luminus_checker_state::logs::Appended;

/// The search for tokens and the stages at work over one block.
pub struct Tokens<'s> {
    /// The layer below, which this layer reaches by dereference, and by
    /// this field where a borrow of it stands beside one of its own.
    pub(crate) below: Searching<'s>,
    /// Which sequences written so far have ended, by their serial
    /// (`Writing::serial`): a statement reserved in front of a statement
    /// of one that ended is settled with it (`luminus_checker`, `front.rs`, `settle`).
    pub(crate) sequences_ended: Vec<bool>,
    /// The statements reserved in front whose part is not walked yet,
    /// each with the serial of its sequence and the unknown that names
    /// it: a sequence that ends before one is settled leans on it.
    pub(crate) reservations_open: TrailedMap<Unknown, u32>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: an end there is reached by no value (`luminus_checker`, `rows.rs`), and
    /// a value built there is the refutation of its branch
    /// (`called.rs`, `built`).
    pub(crate) unreached: u32,
    /// What this layer appends over the block.
    pub(crate) logs: Logs,
    /// The steps of this layer that wait, each at the index its step in
    /// the unknowns names (`Waits::Tokens`), none once taken up.
    kept: Vec<Option<Postponed<TokensStep>>>,
    /// The tokens requests that wait will take, in the order claimed
    /// (`waiting.rs`).
    claims: Vec<Claim>,
    /// The parts in work of the search for tokens around the walk
    /// (`luminus_checker_state`, `context.rs`).
    pub(crate) frames: Context<'s, TokenFrame<'s>>,
}

luminus_checker_state::layer!(Tokens, below: Searching, Mark, Option<Context<'s, TokenFrame<'s>>>, [Asking, Checker]);

luminus_checker_state::frames! { TokenFrame<'s>;
    0 Front(crate::in_front::Front<'s>),
    1 Statement(crate::in_front::OpenStatement),
    2 Fuel(crate::fuel::Fuel),
    3 Call(crate::CallInWork),
    4 Environment(crate::in_front::EnvironmentInWork),
}

/// A layer at or above the search for tokens, which code of this layer
/// is handed where it runs code of a layer above.
pub trait ReachesTokens<'s>: luminus_checker_search::layer::ReachesSearching<'s> {
    fn tokens(&mut self) -> &mut Tokens<'s>;
}

impl<'s, L: luminus_checker_search::layer::ReachesSearching<'s> + Reaches<Tokens<'s>>>
    ReachesTokens<'s> for L
{
    fn tokens(&mut self) -> &mut Tokens<'s> {
        self.reach()
    }
}

luminus_checker_state::logs! {
    Logs, LogsMark;
    /// The addresses an access was thawed at for a call that gives it
    /// back, to be frozen again after the read or the statement, with
    /// where and the former of the token, whose instance of `Freezable`
    /// freezes it (`frozen.rs`, `luminus_checker`, `refreezing.rs`).
    thawed: Appended<(Value, luminus_syntax::Node, luminus_names::names::Key)>,
    /// What the entry of a join point with a fuel passes, at the measure
    /// of the values it calls with (`luminus_checker`, `measure.rs`).
    fuel_makers: Appended<(Local, Value)>,
    /// Each join point of the definition that has a fuel, with the
    /// position of its fuel binder.
    fueled: Appended<(Local, usize)>,
    /// Each use of a token of the scope around a lambda read through its
    /// environment (`luminus_checker`, `environment.rs`).
    environments: Appended<crate::in_front::Reached>,
    /// What a statement reserved in front of a statement of a sequence
    /// gave once its part was walked, for the sequence to hold when it
    /// ends (`luminus_checker`, `front.rs`, `settle`).
    held_late: Appended<(u32, luminus_rules::WalkGave)>,
}

/// Where this layer stood as an attempt began, field by field
/// (`Tokens::mark_own`).
pub struct Mark {
    frames: luminus_checker_state::context::Mark,
    kept: usize,
    claims: usize,
    reservations_open: TrailMark,
    unreached: u32,
    logs: LogsMark,
}

impl<'s> Tokens<'s> {
    pub fn new(below: Searching<'s>) -> Self {
        Self {
            below,
            sequences_ended: Vec::new(),
            reservations_open: TrailedMap::default(),
            unreached: 0,
            logs: Logs::default(),
            kept: Vec::new(),
            claims: Vec::new(),
            frames: Context::default(),
        }
    }

    /// The layer below, where the walk is done.
    pub fn into_below(self) -> Checker<'s> {
        self.below.into_below()
    }

    /// Starts a statement with nothing in scope and nothing waiting
    /// (`luminus_checker_state`, `checker.rs`, `start`): no join point of the one before
    /// has a fuel.
    pub fn start(&mut self, statement: Statement<'s>, index: u32) {
        self.below.start(statement, index);
        self.logs.fueled.clear();
        self.logs.fuel_makers.clear();
        self.kept.clear();
        self.claims.clear();
        self.frames = Context::default();
    }

    /// The tokens of the scope around read through the environments of
    /// lambdas, in the order reached (`in_front.rs`).
    pub fn environments(&self) -> &[crate::in_front::Reached] {
        &self.logs.environments
    }

    /// How many accesses were thawed so far.
    pub fn thawed_count(&self) -> usize {
        self.logs.thawed.len()
    }

    /// The accesses thawed since the first `since`, taken off.
    pub fn take_thawed_since(
        &mut self,
        since: usize,
    ) -> Vec<(Value, luminus_syntax::Node, luminus_names::names::Key)> {
        self.logs.thawed.split_off(since)
    }

    /// The body of the join point `join` has a fuel at `position`.
    pub fn fueled(&mut self, join: Local, position: usize) {
        self.logs.fueled.push((join, position));
    }

    /// What makes the fuel of the join point `join`.
    pub fn fuel_maker(&mut self, join: Local, maker: Value) {
        self.logs.fuel_makers.push((join, maker));
    }

    /// What the statement reserved in front in the sequence `serial`
    /// gave, held to its end.
    pub fn held_late(&mut self, serial: u32, gave: luminus_rules::WalkGave) {
        self.logs.held_late.push((serial, gave));
    }

    /// The statement reserved for `unknown` is no longer open.
    pub fn reservation_closed(&mut self, unknown: Unknown) {
        self.reservations_open.remove(&unknown);
    }

    /// Whether the sequence `serial` ended.
    pub fn sequence_ended(&self, serial: u32) -> bool {
        self.sequences_ended[serial as usize]
    }

    /// Whether the walk stands where nothing is reached (`unreached`).
    pub fn is_unreached(&self) -> bool {
        self.unreached != 0
    }

    /// The walk enters `dead` branches nothing reaches.
    pub fn enter_unreached(&mut self, dead: u32) {
        self.unreached += dead;
    }

    /// The walk leaves `dead` branches nothing reaches.
    pub fn leave_unreached(&mut self, dead: u32) {
        self.unreached -= dead;
    }

    /// The parts in work of this layer, read.
    pub fn token_frames(&self) -> &Context<'s, TokenFrame<'s>> {
        &self.frames
    }

    /// Pushes a part in work of this layer (`Context::push`); its place.
    pub fn push_frame<T: Framed<'s, TokenFrame<'s>>>(&mut self, frame: T) -> usize {
        self.frames.push(frame)
    }

    /// Pops the part in work at the top, of the kind `T` (`Context::pop`).
    pub fn pop_frame<T: Framed<'s, TokenFrame<'s>>>(&mut self) -> Result<T, luminus_rules::Wrong> {
        self.frames.pop()
    }

    /// Changes the part in work at a place (`Context::change`).
    pub fn change_frame<T: Framed<'s, TokenFrame<'s>>, R>(
        &mut self,
        at: usize,
        change: impl FnOnce(&mut T) -> (R, Box<dyn FnOnce(&mut T) + 's>),
    ) -> R {
        self.frames.change(at, change)
    }

    /// Changes the innermost part in work of the kind `T`
    /// (`Context::change_last`).
    pub fn change_last_frame<T: Framed<'s, TokenFrame<'s>>, R>(
        &mut self,
        change: impl FnOnce(&mut T) -> (R, Box<dyn FnOnce(&mut T) + 's>),
    ) -> Option<R> {
        self.frames.change_last(change)
    }

    fn set_aside_own(&mut self, parts: Parts) -> Option<Context<'s, TokenFrame<'s>>> {
        matches!(parts, Parts::Apart).then(|| std::mem::take(&mut self.frames))
    }

    fn bring_back_own(&mut self, frames: Option<Context<'s, TokenFrame<'s>>>) {
        if let Some(frames) = frames {
            self.frames = frames;
        }
    }

    /// Claims a token for a request that waits.
    pub(crate) fn claim(&mut self, claim: Claim) {
        self.claims.push(claim);
    }

    /// The tokens claimed, in the order claimed.
    pub(crate) fn claims(&self) -> &[Claim] {
        &self.claims
    }

    /// Keeps a step that waits; its index. O(1).
    pub(crate) fn keep_postponed(&mut self, postponed: Postponed<TokensStep>) -> u32 {
        self.kept.push(Some(postponed));
        (self.kept.len() - 1) as u32
    }

    /// Takes a step kept, to take it up: a step is taken up once, and an
    /// attempt given up does not give it back (`Unknowns::settle`).
    pub fn take_postponed(&mut self, index: u32) -> Option<Postponed<TokensStep>> {
        self.kept.get_mut(index as usize).and_then(Option::take)
    }

    /// Marks every field of this layer as an attempt begins, each named
    /// with how it comes back. O(the fields).
    fn mark_own(&mut self) -> Mark {
        let Self {
            below: _,
            // A numbering of the sequences, which no answer reads as made
            // by the attempt.
            sequences_ended: _,
            reservations_open,
            unreached,
            logs,
            kept,
            claims,
            frames,
        } = self;
        Mark {
            frames: frames.mark(),
            kept: kept.len(),
            claims: claims.len(),
            reservations_open: reservations_open.mark(),
            unreached: *unreached,
            logs: logs.mark(),
        }
    }

    fn keep_own(&mut self, mark: Mark) {
        self.frames.keep(mark.frames);
        self.reservations_open.commit();
        self.logs.keep(mark.logs);
    }

    fn back_own(&mut self, mark: Mark) {
        self.frames.back(mark.frames);
        self.reservations_open.back(mark.reservations_open);
        self.unreached = mark.unreached;
        self.logs.truncate(mark.logs);
        self.kept.truncate(mark.kept);
        self.claims.truncate(mark.claims);
    }
}
