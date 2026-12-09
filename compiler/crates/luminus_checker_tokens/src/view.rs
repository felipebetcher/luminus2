//! What the search for tokens and the stages keep over the block
//! (`TokensKept`): the statements reserved in front and the sequences that
//! ended, the accesses thawed, the fuels of the join points, what a
//! statement reserved in front gave, the uses of a lambda's environment,
//! and the steps of this crate that wait. And the view a function of this
//! crate is given (`Tokens`): the checker, what the askers and the search
//! keep, and this part, one `&mut` each, which whoever holds them lends
//! (`HoldsTokens`).
//!
//! **An attempt.** `TokensKept::mark` names each field and how it comes
//! back: a table changed in place by its trail, a log by its length.
//! O(the fields) to mark and O(what changed) to take back. The view marks
//! this part with those below (`Driver`).

use luminus_rules::terms::Unknown;
use luminus_rules::{Local, Value};
use luminus_structures::Part;
use luminus_structures::{TrailMark, TrailedMap};

use crate::waits::waiting::{Claim, Postponed, TokensStep};
use luminus_checker_asking::view::{Asking, AskingKept, HoldsAsking};
use luminus_checker_goals::view::{HoldsSearching, SearchKept, Searching};
use luminus_checker_state::checker::{Checker, Parts};
use luminus_checker_state::context::{Context, Framed, PushedFrame};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::logs::Appended;

/// What the search for tokens and the stages keep over one block.
pub struct TokensKept<'s> {
    /// Which sequences written so far have ended, by their serial
    /// (`Writing::serial`): a statement reserved in front of a statement
    /// of one that ended is settled with it (`luminus_checker`, `bound_in_front.rs`, `settle`).
    pub(crate) sequences_ended: Vec<bool>,
    /// The statements reserved in front whose part is not walked yet,
    /// each with the serial of its sequence and the unknown that names
    /// it: a sequence that ends before one is settled leans on it.
    // tidy(table): no answer: the statements reserved in front whose part is not walked yet, by
    // their unknown, each with the serial of its sequence
    pub(crate) reservations_open: TrailedMap<Unknown, u32>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: an end there is reached by no value (`luminus_checker`, `rows.rs`), and
    /// a value built there is the refutation of its branch
    /// (`called.rs`, `built`).
    pub(crate) unreached: u32,
    /// What this part appends over the block.
    pub(crate) logs: Logs,
    /// The steps of this crate that wait, each at the index its step in
    /// the unknowns names (`Waits::Tokens`), none once taken up.
    kept: Vec<Option<Postponed<TokensStep>>>,
    /// The tokens requests that wait will take, in the order claimed
    /// (`waiting.rs`).
    claims: Vec<Claim>,
    /// The placeholders of the walks taken up and in work, the outermost
    /// first: the claim of a walk holds outside it, never inside
    /// (`waiting.rs`, `walked`). Put back on every path out by the one
    /// function that sets it, so an attempt has nothing of it to mark.
    walks_in_work: Vec<Unknown>,
    /// The parts in work of the search for tokens around the walk
    /// (`luminus_checker_state`, `context.rs`).
    pub(crate) frames: Context<'s, TokenFrame<'s>>,
    /// The way from the driver of a call and the driver of stages back
    /// up to the search (`SearchAbove`): set where the part is made, and
    /// never changed.
    search_above: SearchAbove,
}

/// The one way from the driver of a call and the driver of stages back
/// up to the search, which runs them again: the driver of a call asks
/// the search for what the call gives last once its other arguments are
/// walked (`checked.rs`, `steps`), and the driver of stages asks the
/// stage of the search for a token (`stages.rs`, `staged`). The search
/// sets it where the part is made (`search.rs`, `SEARCH_ABOVE`), and it
/// never changes; each driver reads it through the part
/// (`TokensKept::search_above`), so it names no item of the search.
/// Each is one call through a pointer.
#[derive(Clone, Copy)]
pub(crate) struct SearchAbove {
    /// The requests of the call at `node` answered in turn
    /// (`search.rs`, `search_call`).
    pub(crate) call: fn(
        &mut Tokens<'_, '_>,
        luminus_abstract_syntax::Node,
    ) -> luminus_checker_state::checker::Stopping<()>,
    /// A request taken up by the stages, answered as it stands where
    /// `ending` says (`stage.rs`, `token`).
    pub(crate) token: fn(
        &mut Tokens<'_, '_>,
        &crate::waits::stages::Open,
        crate::waits::stages::Ending,
    )
        -> luminus_checker_state::checker::Stopping<crate::waits::stages::Staged>,
}

/// What a function of the search for tokens is given: the checker, what
/// the askers and the search keep, and what this crate keeps.
pub struct Tokens<'c, 's> {
    pub checker: &'c mut Checker<'s>,
    pub asking: &'c mut AskingKept<'s>,
    pub searching: &'c mut SearchKept,
    pub tokens: &'c mut TokensKept<'s>,
}

luminus_checker_state::frames! { pub TokenFrame<'s>;
    0 Front(crate::in_front::Front<'s>),
    1 Statement(crate::in_front::OpenStatement),
    2 Fuel(crate::call::fuel::Fuel),
    3 Call(crate::call::CallInWork),
    4 Environment(crate::in_front::EnvironmentInWork),
}

/// Runs `walk` with `frame` a part in work of this crate, popped once
/// `walk` answers, on every path (`luminus_checker_state`, `context.rs`,
/// `framed`): the frame as `walk` left it, and the answer.
pub fn framed<'s, L: HoldsTokens<'s>, K: Framed<'s, TokenFrame<'s>>, R>(
    check: &mut L,
    frame: K,
    walk: impl FnOnce(&mut L) -> R,
) -> Result<(K, R), luminus_rules::Wrong> {
    fn frames<'a, 's, L: HoldsTokens<'s>>(check: &'a mut L) -> &'a mut Context<'s, TokenFrame<'s>> {
        &mut check.tokens().tokens.frames
    }
    luminus_checker_state::context::framed(check, frames::<L>, frame, |check, _| walk(check))
}

/// Whoever holds what the search for tokens reads, which code of this
/// crate is handed where it runs code of a crate above: it lends the view.
pub trait HoldsTokens<'s>: HoldsSearching<'s> {
    fn tokens(&mut self) -> Tokens<'_, 's>;
}

luminus_checker_state::logs! {
    Logs, LogsMark;
    /// Each access a `Frozen` gave for a call that gives it back, by the
    /// local the thaw bound it to, to be frozen again where a path closes
    /// the scope that local stands in (`frozen.rs`; `luminus_checker`,
    /// `path_end.rs`, `close`).
    // tidy(table): no answer: each access a `Frozen` thawed and not frozen again yet, by the local
    // the thaw bound it to
    thawed: TrailedMap<Local, crate::moves::frozen::Thawed>,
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
    /// ends (`luminus_checker`, `bound_in_front.rs`, `settle`).
    held_late: Appended<(u32, luminus_rules::WalkHeld)>,
    /// The second name of each place kept for a step that waits, which
    /// holds what its block leaves (`waiting.rs`, `reserve_place`).
    rests: Appended<Local>,
    /// The type of the binder each place kept for the moves of a request
    /// gives its token to, by the first name of the place, once the call
    /// asks that binder again (`waiting.rs`, `moved_token`): the request
    /// the moves answer when they are taken up.
    // tidy(table): no answer: the binder each place of moves gives its token to, by its first name
    asked_at_binder: TrailedMap<Local, Value>,
}

/// Where this part stood as an attempt began, field by field
/// (`TokensKept::mark`).
pub struct Mark {
    frames: luminus_checker_state::context::Mark,
    kept: usize,
    claims: usize,
    reservations_open: TrailMark,
    unreached: u32,
    logs: LogsMark,
}

impl<'s> TokensKept<'s> {
    /// The part, empty, with the way back up to the search
    /// (`search.rs`, `TokensKept::new`).
    pub(crate) fn with_search_above(search_above: SearchAbove) -> Self {
        Self {
            sequences_ended: Vec::new(),
            reservations_open: TrailedMap::default(),
            unreached: 0,
            logs: Logs::default(),
            kept: Vec::new(),
            claims: Vec::new(),
            walks_in_work: Vec::new(),
            frames: Context::default(),
            search_above,
        }
    }

    /// The way back up to the search (`SearchAbove`).
    pub(crate) fn search_above(&self) -> SearchAbove {
        self.search_above
    }

    /// The tokens of the scope around read through the environments of
    /// lambdas, in the order reached (`in_front.rs`).
    pub fn environments(&self) -> &[crate::in_front::Reached] {
        &self.logs.environments
    }

    /// The access a `Frozen` gave, where `local` is the local the thaw
    /// bound it to and it is not frozen again yet.
    pub fn thawed(&self, local: Local) -> Option<crate::moves::frozen::Thawed> {
        self.logs.thawed.get(&local).copied()
    }

    /// The access thawed at `local` is frozen again on every path from
    /// here: it is no more.
    pub fn frozen_again(&mut self, local: Local) {
        self.logs.thawed.remove(&local);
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
    pub fn held_late(&mut self, serial: u32, gave: luminus_rules::WalkHeld) {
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

    /// The parts in work of this crate, read.
    pub fn token_frames(&self) -> &Context<'s, TokenFrame<'s>> {
        &self.frames
    }

    /// Pushes a part in work of this crate that outlives the function
    /// that pushes it (`Context::push_kept`): the fuel of a measure, which
    /// its end reads after the body (`luminus_checker`, `measure.rs`).
    pub fn push_fuel(
        &mut self,
        fuel: crate::call::fuel::Fuel,
    ) -> PushedFrame<crate::call::fuel::Fuel> {
        self.frames.push_kept(fuel)
    }

    /// Pops the fuel `push_fuel` pushed, which `kept` stands for
    /// (`Context::pop_kept`).
    pub fn pop_fuel(
        &mut self,
        kept: PushedFrame<crate::call::fuel::Fuel>,
    ) -> Result<crate::call::fuel::Fuel, luminus_rules::Wrong> {
        self.frames.pop_kept(kept)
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

    /// Claims a token for a request that waits.
    pub(crate) fn claim(&mut self, claim: Claim) {
        self.claims.push(claim);
    }

    /// The tokens claimed, in the order claimed.
    pub(crate) fn claims(&self) -> &[Claim] {
        &self.claims
    }

    /// Whether the walk that fills `placeholder` is taken up and in work.
    pub(crate) fn in_its_walk(&self, placeholder: Unknown) -> bool {
        self.walks_in_work.contains(&placeholder)
    }

    /// The walks taken up and in work, to push and pop (`waiting.rs`,
    /// `walked`).
    pub(crate) fn walks_in_work(&mut self) -> &mut Vec<Unknown> {
        &mut self.walks_in_work
    }

    /// Keeps a step that waits; its index. O(1).
    pub(crate) fn keep_step(&mut self, postponed: Postponed<TokensStep>) -> u32 {
        self.kept.push(Some(postponed));
        (self.kept.len() - 1) as u32
    }

    /// What a step kept still waits on, once what it was kept on is
    /// solved (`TokensStep::waits_still`): none where it is taken up now.
    pub fn waits_still(&self, index: u32, rules: &luminus_rules::Check<'_>) -> Option<Unknown> {
        let postponed = self.kept.get(index as usize)?.as_ref()?;
        postponed.step.waits_still(rules)
    }

    /// Takes a step kept, to take it up: a step is taken up once, and an
    /// attempt given up does not give it back (`Unknowns::settle`).
    pub fn take_step(&mut self, index: u32) -> Option<Postponed<TokensStep>> {
        self.kept.get_mut(index as usize).and_then(Option::take)
    }

    /// Sets aside the parts in work where the walk goes elsewhere with
    /// its parts `Apart`.
    pub fn set_aside(&mut self, parts: Parts) -> Aside<'s> {
        matches!(parts, Parts::Apart).then(|| std::mem::take(&mut self.frames))
    }

    /// Brings back what `set_aside` set aside.
    pub fn bring_back(&mut self, frames: Aside<'s>) {
        if let Some(frames) = frames {
            self.frames = frames;
        }
    }

    /// Starts a statement: no join point of the one before has a fuel.
    pub fn statement_starts(&mut self) {
        self.logs.fueled.clear();
        self.logs.fuel_makers.clear();
        self.kept.clear();
        self.claims.clear();
        self.frames = Context::default();
    }
}

/// The parts in work, set aside where the walk goes elsewhere with its
/// parts `Apart` (`TokensKept::set_aside`).
pub type Aside<'s> = Option<Context<'s, TokenFrame<'s>>>;

/// Every field is named in `mark`, with how it comes back.
impl<'s> Part for TokensKept<'s> {
    type Mark = Mark;

    fn mark(&mut self) -> Mark {
        let Self {
            // A numbering of the sequences, which no answer reads as made
            // by the attempt.
            sequences_ended: _,
            reservations_open,
            unreached,
            logs,
            kept,
            claims,
            frames,
            // Put back by the one function that sets it.
            walks_in_work: _,
            // Set where the part is made, and never changed.
            search_above: _,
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

    fn keep(&mut self, mark: Mark) {
        self.frames.keep(mark.frames);
        self.reservations_open.keep(mark.reservations_open);
        self.logs.keep(mark.logs);
    }

    fn back(&mut self, mark: Mark) {
        self.frames.back(mark.frames);
        self.reservations_open.back(mark.reservations_open);
        self.unreached = mark.unreached;
        self.logs.back(mark.logs);
        self.kept.truncate(mark.kept);
        self.claims.truncate(mark.claims);
    }
}

/// The view lends itself again, for as long as it is borrowed.
impl<'s> HoldsTokens<'s> for Tokens<'_, 's> {
    fn tokens(&mut self) -> Tokens<'_, 's> {
        Tokens {
            checker: self.checker,
            asking: self.asking,
            searching: self.searching,
            tokens: self.tokens,
        }
    }
}

/// The view lends the search's view.
impl<'s> HoldsSearching<'s> for Tokens<'_, 's> {
    fn searching(&mut self) -> Searching<'_, 's> {
        Searching {
            checker: self.checker,
            asking: self.asking,
            searching: self.searching,
        }
    }
}

/// The view lends the askers' view.
impl<'s> HoldsAsking<'s> for Tokens<'_, 's> {
    fn asking(&mut self) -> Asking<'_, 's> {
        Asking {
            checker: self.checker,
            asking: self.asking,
        }
    }
}

/// An attempt over the view marks each part it holds, and ends them in
/// the same order.
impl<'s> luminus_rules::Driver<'s> for Tokens<'_, 's> {
    type Mark = (
        Mark,
        luminus_checker_goals::view::Mark,
        luminus_checker_asking::view::Mark,
        <Checker<'s> as luminus_rules::Driver<'s>>::Mark,
    );

    fn before_attempt(&mut self) {
        self.checker.before_attempt();
    }

    fn attempt_marks(&mut self) -> Self::Mark {
        (
            self.tokens.mark(),
            self.searching.mark(),
            self.asking.mark(),
            self.checker.attempt_marks(),
        )
    }

    fn attempt_ends(&mut self) {
        self.checker.attempt_ends();
    }

    fn attempt_kept(&mut self, (tokens, searching, asking, checker): Self::Mark) {
        self.tokens.keep(tokens);
        self.searching.keep(searching);
        self.asking.keep(asking);
        self.checker.attempt_kept(checker);
    }

    fn attempt_given_up(&mut self, (tokens, searching, asking, checker): Self::Mark) {
        self.tokens.back(tokens);
        self.searching.back(searching);
        self.asking.back(asking);
        self.checker.attempt_given_up(checker);
    }

    fn after_given_up(&mut self) {
        self.checker.after_given_up();
    }
}

/// The view lends the rules' stack of the check.
impl<'s> luminus_rules::Layer<'s> for Tokens<'_, 's> {
    fn steps(&mut self) -> luminus_rules::Steps<'_, 's> {
        luminus_rules::Layer::steps(&mut self.checker.rules)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        luminus_rules::Layer::walk_stack(&mut self.checker.rules)
    }
}

/// The view lends the view of typing of the check.
impl<'s> luminus_rules::HoldsTyping<'s> for Tokens<'_, 's> {
    #[inline]
    fn typing(&mut self) -> luminus_rules::Typing<'_, 's> {
        self.checker.rules.typing()
    }
}

/// The parts in work of this crate and the askers' are set aside.
impl<'s> HoldsChecker<'s> for Tokens<'_, 's> {
    fn checker(&mut self) -> &mut Checker<'s> {
        self.checker
    }

    type Aside = (Aside<'s>, luminus_checker_asking::view::Aside<'s>);

    fn set_aside(&mut self, parts: Parts) -> Self::Aside {
        (self.tokens.set_aside(parts), self.asking.set_aside(parts))
    }

    fn bring_back(&mut self, (tokens, asking): Self::Aside) {
        self.tokens.bring_back(tokens);
        self.asking.bring_back(asking);
    }
}
