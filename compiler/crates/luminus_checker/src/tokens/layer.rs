//! The layer of the search for tokens and of the stages that fill what a
//! statement left open: the layer below it (`state/layer.rs`) and what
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

use crate::asking::layer::Asking;
use crate::search::layer::Searching;
use crate::state::checker::Checker;
use crate::state::layer::{Reaches, layer};
use crate::state::logs::Appended;
use crate::tokens::waiting::{Claim, Postponed, TokensStep};

/// The search for tokens and the stages at work over one block.
pub(crate) struct Tokens<'s> {
    /// The layer below, which this layer reaches by dereference, and by
    /// this field where a borrow of it stands beside one of its own.
    pub(in crate::tokens) below: Searching<'s>,
    /// Which sequences written so far have ended, by their serial
    /// (`Writing::serial`): a statement reserved in front of a statement
    /// of one that ended is settled with it (`walk/front.rs`, `settle`).
    pub(crate) sequences_ended: Vec<bool>,
    /// The statements reserved in front whose part is not walked yet,
    /// each with the serial of its sequence and the unknown that names
    /// it: a sequence that ends before one is settled leans on it.
    pub(crate) reservations_open: TrailedMap<Unknown, u32>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: an end there is reached by no value (`walk/rows.rs`), and
    /// a value built there is the refutation of its branch
    /// (`tokens/called.rs`, `built`).
    pub(crate) unreached: u32,
    /// What this layer appends over the block.
    pub(crate) logs: Logs,
    /// The steps of this layer that wait, each at the index its step in
    /// the unknowns names (`Waits::Tokens`), none once taken up.
    kept: Vec<Option<Postponed<TokensStep>>>,
    /// The tokens requests that wait will take, in the order claimed
    /// (`waiting.rs`).
    claims: Vec<Claim>,
}

layer!(Tokens, below: Searching, Mark, [Asking, Checker]);

/// A layer at or above the search for tokens, which code of this layer
/// is handed where it runs code of a layer above.
pub(crate) trait ReachesTokens<'s>: crate::search::layer::ReachesSearching<'s> {
    fn tokens(&mut self) -> &mut Tokens<'s>;
}

impl<'s, L: crate::search::layer::ReachesSearching<'s> + Reaches<Tokens<'s>>> ReachesTokens<'s>
    for L
{
    fn tokens(&mut self) -> &mut Tokens<'s> {
        self.reach()
    }
}

crate::state::logs::logs! {
    Logs, LogsMark;
    /// The addresses an access was thawed at for a call that gives it
    /// back, to be frozen again after the read or the statement, with
    /// where and the former of the token, whose instance of `Freezable`
    /// freezes it (`tokens/frozen.rs`, `walk/refreezing.rs`).
    thawed: Appended<(Value, luminus_syntax::Node, luminus_names::names::Key)>,
    /// What the entry of a join point with a fuel passes, at the measure
    /// of the values it calls with (`walk/measure.rs`).
    fuel_makers: Appended<(Local, Value)>,
    /// Each join point of the definition that has a fuel, with the
    /// position of its fuel binder.
    fueled: Appended<(Local, usize)>,
    /// Each use of a token of the scope around a lambda read through its
    /// environment (`walk/environment.rs`).
    environments: Appended<crate::tokens::in_front::Reached>,
    /// What a statement reserved in front of a statement of a sequence
    /// gave once its part was walked, for the sequence to hold when it
    /// ends (`walk/front.rs`, `settle`).
    held_late: Appended<(u32, luminus_rules::WalkGave)>,
}

/// Where this layer stood as an attempt began, field by field
/// (`Tokens::mark_own`).
pub(crate) struct Mark {
    kept: usize,
    claims: usize,
    reservations_open: TrailMark,
    unreached: u32,
    logs: LogsMark,
}

impl<'s> Tokens<'s> {
    pub(crate) fn new(below: Searching<'s>) -> Self {
        Self {
            below,
            sequences_ended: Vec::new(),
            reservations_open: TrailedMap::default(),
            unreached: 0,
            logs: Logs::default(),
            kept: Vec::new(),
            claims: Vec::new(),
        }
    }

    /// The layer below, where the walk is done.
    pub(crate) fn into_below(self) -> Checker<'s> {
        self.below.into_below()
    }

    /// Starts a statement with nothing in scope and nothing waiting
    /// (`state/checker.rs`, `start`): no join point of the one before
    /// has a fuel.
    pub(crate) fn start(&mut self, statement: Statement<'s>, index: u32) {
        self.below.start(statement, index);
        self.logs.fueled.clear();
        self.logs.fuel_makers.clear();
        self.kept.clear();
        self.claims.clear();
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
    pub(crate) fn take_postponed(&mut self, index: u32) -> Option<Postponed<TokensStep>> {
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
        } = self;
        Mark {
            kept: kept.len(),
            claims: claims.len(),
            reservations_open: reservations_open.mark(),
            unreached: *unreached,
            logs: logs.mark(),
        }
    }

    fn keep_own(&mut self, mark: Mark) {
        self.reservations_open.commit();
        self.logs.keep(mark.logs);
    }

    fn back_own(&mut self, mark: Mark) {
        self.reservations_open.back(mark.reservations_open);
        self.unreached = mark.unreached;
        self.logs.truncate(mark.logs);
        self.kept.truncate(mark.kept);
        self.claims.truncate(mark.claims);
    }
}
