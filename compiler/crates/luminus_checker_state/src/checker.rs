//! The checker at work over a block being written: the rules' check
//! and the checker's own state side by side, the scope, the unknowns and what
//! waits on them.
//!
//! **Lifetimes.** `CheckerState` lives for one block, and holds what lives
//! as long: the scope, what the block read and what it gives. What lives shorter is held apart, each
//! with its own way to end: the unknowns and their trail (`unknowns.rs`),
//! what the block appends, which an attempt drops (`logs.rs`), and what the
//! state reads of one statement (`StatementFacts`), which `start` makes anew.
//!
//! **Scope.** The names in scope are a stack of entries, one for each
//! binder open in the builder, and a map from a name to its innermost
//! entry, each entry keeping the one it hides. Entering a binder, leaving
//! one and finding a name are O(1). Every binder that was ever in scope
//! keeps a record: its name, its level and the binder outside it. So the
//! scopes of a statement are a tree, of which the stack is one path, and
//! a scope is named by its innermost binder in O(1).
//!
//! **Origins.** A binder of a join point, a loop or a label that is
//! handed a local around it stands for that local: its origin is the
//! local's, and each binder is an origin of its own otherwise. A second
//! map, from an origin to its innermost entry, finds what stands for a
//! local where the walk is, whatever its name, and a local with none:
//! O(1), as a name is.
//!
//! **Going back to a scope.** A walk that waited is taken up in the scope
//! it stood in (`luminus_checker`, `steps.rs`), which may have closed. `move_to` leaves the
//! binders down to the first that both scopes share and enters again
//! those of the other, as a persistent array is rerooted (Conchon and
//! Filliâtre, "A persistent union-find data structure", 2007, after
//! Baker): O(the binders between the two scopes), and nothing where the
//! walk stood in a scope that is still open around this one.
//!
//! **The check beside.** The `Checker` holds the rules' `Check`,
//! whose block in work is the `Writer`, and the `CheckerState`, side by
//! side, as Lean's `MetaM` holds its state over `CoreM`'s. A function of
//! the checker is given both; a function of the rules the check
//! alone. The rules run code of the checker only inside a bracket, one
//! function of the rules given the `Checker` (`Driver`) and the code,
//! which it opens, runs and closes with what the code answered, as
//! `MetaM` closes `withNewMCtxDepth` in a `finally`.
//!
//! **Unknowns.** An unknown belongs to the scope it was made in, which
//! is the rules': the environment of its entry (`luminus_rules`,
//! `entries.rs`). Whether a local is in that scope, or one scope goes on
//! from another, the rules answer from the environments
//! (`Check::local_level`, `scope_within`). So making an unknown is O(1)
//! in time and in space whatever the scope, and writing a solution costs
//! the solution alone (`luminus_checker_asking`, `unify.rs`, `quote.rs`).
//!
//! **Giving up.** An attempt marks the rules' checkpoint and every field
//! of the layer it is given (`layer.rs`), here those of the state
//! (`CheckerState::mark`, which names each field and how it comes back,
//! so a field added does not compile until it says): the unknowns
//! (`unknowns.rs`), the logs (`logs.rs`), each table
//! changed in place by its trail (`luminus_structures`, `Trail`), each
//! list that only grows by its length and each value a part sets by what
//! it was. Giving it up takes all of it back, at the cost of what the
//! attempt changed. What stays is what no answer reads past the attempt
//! as made by it: numberings (the binders, the members' places, the
//! sequences), what was read (the roles), memos of
//! what is frozen, and indices checked against what they index at every
//! question (the path index, the dependents).
//!
//! **Saying.** Every diagnostic of the block is written through one
//! door, `CheckerState::say`: `error` and `error_found_by` make one and
//! say it.
//!
//! **Walking elsewhere.** There is one way to walk elsewhere and come back,
//! a setting (`Surroundings`, `luminus_structures`, `setting.rs`): it enters the other scope and
//! the parts in work there, and comes back whatever the walk answers,
//! inside the bracket of the rules that moves
//! the writer and the refinement there and back: where an entry stands
//! (`where_entry_stands`, `Check::in_scope_of`) or at the top of the block
//! (`Check::at_top`).

use std::sync::Arc;

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_reduced::{Name, Node, Statement};
use luminus_rules::terms::{Block, Class, Member, Unknown};
use luminus_rules::{
    Budget, Check, Checkpoint, Environment, Escape, Local, MadeAs, Refusal, Wrong,
};
use luminus_structures::{Map, Part, PersistentMap, Set, Trail, TrailMark, TrailedMap};

use crate::layer::CheckerLayer;
use crate::logs::Logs;
use crate::unknowns::{Purpose, UnknownEntry, Unknowns};
use luminus_names::names::{
    At, Constructor, Failure, Module, Names, Place, Program, Stands, WrittenAt,
};
use luminus_structures::setting::{Bracket, Setting};

/// The checker at work over one block: the rules' check of the
/// block in work and the checker's own state, side by side, which
/// `check_block` (`luminus_checker`, `definition.rs`) makes, walks the block with and takes
/// apart to freeze the check once the walk is done. A function of the
/// checker is given both; a function of the rules is given the check
/// alone (`Deref`), and reaches nothing of the checker by its type. A
/// bracket of the rules is given it whole (`Driver`), and gives it back
/// to the checker's code inside.
///
/// Once the block's check ended, the walk is done and the checker holds
/// the check that ended in its place (`Judged`), which it reads to say
/// what the judgments where the block ends refused and writes nothing of:
/// a function that says a refusal reads the check through `Reads`, and
/// so says it of either.
// tidy(layer): the bottom layer of the checker, the rules' check and the checker's state over a
// block, which reaches `Check`
pub struct Checker<'s, C = Check<'s>> {
    pub rules: C,
    pub state: CheckerState<'s>,
}

impl<C> std::ops::Deref for Checker<'_, C> {
    type Target = C;

    fn deref(&self) -> &Self::Target {
        &self.rules
    }
}

impl<C> std::ops::DerefMut for Checker<'_, C> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.rules
    }
}

/// The checker lends the rules its check around code of its own
/// (`Driver`): the code is given the check and the state both.
impl<'s> luminus_rules::Driver<'s> for Checker<'s> {
    type Mark = ();

    fn check(&mut self) -> &mut luminus_rules::Typing<'s> {
        &mut self.rules
    }

    fn attempt_marks(&mut self) {}

    fn attempt_kept(&mut self, (): ()) {}

    fn attempt_given_up(&mut self, (): ()) {}
}

impl<'s, C> Checker<'s, C> {
    /// The state and the rules' check, apart.
    pub fn state_and_rules(&mut self) -> (&mut CheckerState<'s>, &mut C) {
        (&mut self.state, &mut self.rules)
    }
}

/// The bottom layer: its mark is the state's (`CheckerState::mark`).
impl<'s> crate::layer::CheckerLayer<'s> for Checker<'s> {
    type Mark = Mark<'s>;

    fn mark(&mut self) -> Mark<'s> {
        self.state.mark()
    }

    fn keep(&mut self, mark: Mark<'s>) {
        self.state.keep(mark);
    }

    fn back(&mut self, mark: Mark<'s>) {
        self.state.back(mark);
    }

    /// The bottom keeps no part in work.
    type Aside = ();

    fn set_aside(&mut self, _: Parts) {}

    fn bring_back(&mut self, (): ()) {}

    fn checker(&mut self) -> &mut Checker<'s> {
        self
    }

    fn into_checker(self) -> Checker<'s> {
        self
    }

    fn start_statement(&mut self, statement: Statement<'s>, index: u32) {
        start(self, statement, index);
    }
}

/// The bottom layer is a layer of the rules': its stack is the check's.
impl<'s> luminus_rules::Layer<'s> for Checker<'s> {
    fn work_layer(&mut self) -> &mut luminus_rules::Work<'s> {
        luminus_rules::Layer::work_layer(&mut self.rules)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        luminus_rules::Layer::walk_stack(&mut self.rules)
    }
}

/// The checker's table of unknowns, and the one door to it: it first
/// makes the entry of each unknown the rules made since
/// (`Check::take_made`), at its number, so no reader reads the table
/// short of what the rules made. An entry made in the scope of another
/// is of the other's statement and place, and stands for the one of a
/// deeper scope solved to it: it has that one's role, so the stage that
/// would have filled that one fills it; any other is of where the walk
/// stands, at the place the rules say. O(1) beside the entries made.
pub fn unknowns<'c, 's, C: luminus_rules::Reads<'s>>(
    check: &'c mut Checker<'s, C>,
) -> &'c mut Unknowns {
    for made in check.take_made() {
        let environment = check.writer().environment_now();
        let standing = standing_place(check);
        let run = &mut check.state;
        let (in_statement, place, computed) = match made.as_ {
            MadeAs::Beside { scope, .. } => {
                let entry = run.unknowns.entry(scope);
                (entry.in_statement, entry.place, entry.computed)
            }
            MadeAs::Here | MadeAs::Raised | MadeAs::Kind => {
                let place = Place::of_spot(made.spot).unwrap_or(standing);
                (run.standing(environment).in_statement(), place, false)
            }
        };
        let role = match made.as_ {
            MadeAs::Beside { stands_for, .. } => run.unknowns.entry(stands_for).role.clone(),
            MadeAs::Kind => Purpose::Kind,
            MadeAs::Here | MadeAs::Raised => Purpose::Made,
        };
        let entry = UnknownEntry {
            unknown: made.unknown,
            role,
            in_statement,
            place,
            computed,
            refined: made.refined,
        };
        run.unknowns.push(entry, made.as_ == MadeAs::Here);
    }
    &mut check.state.unknowns
}

/// Where the walk last said it stands, which the rules keep
/// (`Check::standing_spot`): the root of the statement in work where it
/// said nothing yet.
pub fn standing_place<'s, C: luminus_rules::Reads<'s>>(check: &Checker<'s, C>) -> Place {
    Place::of_spot(check.rules.standing_spot())
        .unwrap_or_else(|| check.state.place(At::Node(check.state.statement.root())))
}

/// A step that waits or waited, read beside the check: a step holds no
/// entry, so the entries the rules made need not be taken first.
pub fn step<'c, 's>(check: &'c Checker<'s>, kept: u32) -> &'c crate::unknowns::Waiting {
    check.state.unknowns.step(kept)
}

/// Starts a statement with nothing in scope and nothing waiting: what
/// the rules made before is an entry of the statement before.
fn start<'s>(check: &mut Checker<'s>, statement: Statement<'s>, index: u32) {
    unknowns(check);
    // The binders a failed statement left open are given up.
    check.rules.statement_starts();
    check.state.start(statement, index);
}

/// Where an unknown stands: the scope of its entry, which is the
/// rules' (`Check::entry_environment`), named by the innermost binder
/// of it the walk entered, and where it was made in its statement.
/// O(the frames walked to that binder).
pub fn standing_of(check: &mut Checker<'_>, unknown: Unknown) -> Standing {
    let in_statement = unknowns(check).entry(unknown).in_statement;
    let environment = check
        .entry_environment(unknown)
        .unwrap_or(Environment::EMPTY);
    let depth = check
        .scope_depth(unknown)
        .unwrap_or(luminus_rules::terms::Depth::OUTERMOST);
    let scope = depth.binders().rev().find_map(|level| {
        let local = check.scope_local(unknown, level)?;
        check.state.locals.get(&local).copied()
    });
    Standing {
        scope,
        environment,
        surrounding: in_statement.surrounding,
    }
}

/// Where a thing stood: the innermost binder of its scope, the
/// environment of the next node there, and what it stood under in its
/// statement, by the version of it (`Surrounding`). Each unknown holds
/// the one it was made in, and a stage that reads a scope for it stands
/// there (`luminus_checker_asking`, `unify.rs`, `in_own_scope`); a walk kept to be taken up
/// and a call of a join point with a fuel stand where their unknown
/// does.
#[derive(Clone, Copy)]
pub struct Standing {
    pub scope: Option<u32>,
    pub environment: Environment,
    pub surrounding: u32,
}

impl Standing {
    /// Where it stood in its statement, its scope aside.
    fn in_statement(self) -> InStatement {
        InStatement {
            surrounding: self.surrounding,
        }
    }
}

/// Where a thing stood in its statement, besides its scope: the version
/// of what the walk stood under (`Surrounding`).
#[derive(Clone, Copy)]
pub(crate) struct InStatement {
    surrounding: u32,
}

/// What the walk stands under in its statement, besides its scope: the
/// names bound in the blocks around it to a module or to a field of one,
/// each with how many binders stood outside it, which are no locals and
/// have no term; the member `self` names, inside the function of a
/// definition; and the member `Self` names, inside a `type`. Each change
/// is a version of its own, which is never changed, so a thing made
/// holds where it stood by the number of its version (`InStatement`),
/// and a walk that waits comes back to it. A version shares its map of
/// names with the one before.
#[derive(Clone, Default)]
struct Surrounding<'s> {
    // tidy(table): no answer: the names a block binds to a module, in a version of what the walk
    // stands under, one for each change
    aliases: PersistentMap<&'s str, (&'s Stands, u32)>,
    self_value: Option<Member>,
    self_type: Option<Member>,
}

/// The binder at a position of the scope of the walk, whose positions
/// are the binders the writer opened, the outermost first.
pub fn level_at(position: usize) -> luminus_rules::terms::BinderLevel {
    luminus_rules::terms::Depth::OUTERMOST
        .deeper(position as u32)
        .next_binder()
}

/// The binder the next entry of the scope of the walk stands for.
pub fn next_level<T>(scope: &[T]) -> luminus_rules::terms::BinderLevel {
    level_at(scope.len())
}

/// The position of a binder in the scope of the walk; none past it.
pub fn position_of<T>(scope: &[T], level: luminus_rules::terms::BinderLevel) -> Option<usize> {
    level
        .position_in(luminus_rules::terms::Depth::OUTERMOST, scope.len() as u32)
        .map(|position| position as usize)
}

/// Where a walk stands, besides the binders of its scope: where it
/// stood, and whether the parts in work around it (the frames of
/// each layer, `context.rs`) are its own or set aside. A walk taken up
/// elsewhere and a member written at the top of a block go there by
/// this setting alone (`luminus_structures`, `setting.rs`), which brings all of it back. It
/// moves what the checker holds of where it stands; the writer and the
/// refinement in force are the rules' to move, inside one of their
/// brackets around it: where an entry stands (`Check::in_scope_of`) or
/// at the top (`Check::at_top`). O(the binders between the two scopes)
/// to put and to put back. It is of the source `'s` of the layer it is
/// put in, since what it sets aside is that layer's (`CheckerLayer::Aside`).
pub struct Surroundings<'s> {
    standing: Standing,
    parts: Parts,
    source: std::marker::PhantomData<&'s ()>,
}

impl Surroundings<'_> {
    /// Where the walk goes, and whether its parts in work go with it.
    pub fn new(standing: Standing, parts: Parts) -> Self {
        Self {
            standing,
            parts,
            source: std::marker::PhantomData,
        }
    }
}

/// Whether the parts in work stand where a walk goes elsewhere.
#[derive(Clone, Copy)]
pub enum Parts {
    /// They are the walk's as they are.
    Kept,
    /// None is in work there: they are set aside and brought back.
    Apart,
}

impl<'s, L: CheckerLayer<'s>> Setting<L> for Surroundings<'s> {
    /// Where the walk stood, and its parts in work as they were.
    type Before = (Standing, L::Aside);

    fn put(self, check: &mut L, _: Bracket) -> Self::Before {
        let checker = check.checker();
        let (run, writer) = (&mut checker.state, &checker.rules);
        let from = run.standing(writer.writer().environment_now());
        run.move_to(self.standing.scope);
        run.surrounding = self.standing.surrounding;
        (from, check.set_aside(self.parts))
    }

    fn put_back((from, parts): Self::Before, check: &mut L, _: Bracket) {
        check.bring_back(parts);
        let run = &mut check.checker().state;
        run.move_to(from.scope);
        run.surrounding = from.surrounding;
    }
}

/// Walks where an entry stands, and comes back: the writer, the
/// refinement and the scope of the entry (`Check::in_scope_of`), and
/// what the checker holds of where it stood (`Surroundings`), the parts
/// in work as `parts` says.
pub fn where_entry_stands<'s, L: CheckerLayer<'s>, T>(
    check: &mut L,
    (unknown, parts): (Unknown, Parts),
    walk: impl FnOnce(&mut L) -> T,
) -> Result<T, Wrong> {
    let standing = standing_of(check.checker(), unknown);
    luminus_rules::Typing::in_scope_of(check, unknown, |check| {
        luminus_structures::setting::with(check, Surroundings::new(standing, parts), walk)
    })
}

/// Why a step of the checker gives no answer: it reported, a rule refused,
/// or it waits.
///
/// **A wait is no answer.** A step that meets an unknown not solved yet
/// reads nothing past it and gives `Waits` of it, on the side of a
/// `Result` an answer is not on: `?` passes it up, and nothing reads it as
/// "no", "apart" or "in doubt" without naming it. Only a place that can
/// keep the work where it stopped names it and goes on: a step kept on the
/// unknown with its place (`unknowns.rs`, `Waits`), an attempt that takes
/// back what it wrote and keeps the request instead
/// (`luminus_checker_tokens`, `find_among`), and the one driver that
/// presses what a step waits on at a boundary the text names
/// (`luminus_checker_tokens`, `stages.rs`, `pressed`); each is listed in
/// `luminus_tidy`, `waits`. A refusal that answers "no"
/// is read by `Reading::decided`, which passes a wait up. This is Lean 4's
/// `Exception.postpone`, which `elabTermEnsuringType` catches only where
/// `catchExPostpone` lets it make a synthetic metavariable and which
/// `observing` rethrows after restoring the state
/// (`src/Lean/Elab/Term/TermElabM.lean`, `elabUsingElabFnsAux`), and
/// Agda's `patternViolation`, a `PatternErr` carrying its `Blocker` that
/// only `catchConstraint` turns into a constraint
/// (`Agda/TypeChecking/Monad/Constraints.hs`). Agda's `Blocked` holds its
/// value beside the blocker and is read past it only by `ignoreBlocking`,
/// named; a wait here holds no value, since what a step did before it met
/// the unknown is kept by the place that catches it or taken back.
///
/// What a wait waits on is one type at every layer: the unknown, as the
/// rules' `Refusal::Stuck` holds it, which `?` turns into `Waits`. A step
/// waits on one unknown at a time (`unknowns.rs`), so no set of them, as
/// Agda's `UnblockOnAll`, is needed.
#[derive(Clone, Copy, Debug)]
#[must_use]
// tidy(keeps_wait): the one representation of a wait of the checker
pub enum Stop {
    /// The diagnostic is written, or the definition is listed as not
    /// checked.
    Reported,
    /// A rule refused, and no place is blamed yet. Never a wait: only
    /// `From<Refusal>` makes one, and it makes a wait `Waits`.
    Refusal(Refused),
    /// The step read this unknown, not solved yet, and nothing past it.
    Waits(Unknown),
}

/// A refusal of a rule that is no wait: `Refusal::Stuck` is `Stop::Waits`
/// (`Stop`). Made only here, by `From<Refusal>` and `From<Wrong>`.
#[derive(Clone, Copy, Debug)]
pub struct Refused(Refusal);

impl Refused {
    /// The rules' refusal, which says what is wrong.
    pub fn refusal(self) -> Refusal {
        self.0
    }

    /// Whether it is a bound passed (`Wrong::Bound`), which is no answer.
    pub fn is_bound(&self) -> bool {
        matches!(
            self.0,
            Refusal::Wrong(Wrong::Bound(_)) | Refusal::Differs(Wrong::Bound(_), _)
        )
    }

    /// What is wrong, the two types of a mismatch dropped.
    // tidy(waits refusal_stuck): a `Refused` is never a wait
    pub fn wrong(self) -> Wrong {
        match self.0 {
            Refusal::Wrong(wrong) | Refusal::Differs(wrong, _) => wrong,
            Refusal::Stuck(_) => Wrong::malformed(),
        }
    }
}

/// An error a step gives, read as the checker's `Stop`: the checker's
/// own, the rules' `Refusal` (a wait, `Refusal::Stuck`, or a bound passed
/// among its `Wrong`s), a `Wrong`, and an `Escape` of a solution
/// (`Escape::Waits`; one out of scope, or one that holds its own unknown,
/// is refused).
trait Stops {
    fn stop(self) -> Stop;
}

impl Stops for Stop {
    fn stop(self) -> Stop {
        self
    }
}

impl Stops for Refusal {
    fn stop(self) -> Stop {
        self.into()
    }
}

impl Stops for Refused {
    fn stop(self) -> Stop {
        Stop::Refusal(self)
    }
}

impl Stops for Wrong {
    fn stop(self) -> Stop {
        self.into()
    }
}

impl Stops for Escape {
    fn stop(self) -> Stop {
        escaped(self)
    }
}

/// The ways a reader goes on past the error of a step, each of which
/// passes a wait, a report and a bound passed up (`Stop`; `CLAUDE.md`, A
/// limit only refuses). A reader has one of four reasons to go on past an
/// error, and says which by the way it reads it: a refusal is the answer
/// "no" (`decided`, `refused_as_none`); an attempt a rule refused is given
/// up and taken back (`given_up_where_refused`, read by `attempt`); an
/// error is said where the walk goes on past it (`luminus_checker_report`,
/// `said` and `blamed`); and a message drops what it cannot word
/// (`luminus_checker_report`, `Worded`). An error that is no stop of a
/// step is read by `Answered`. The methods of `Result` that drop an error
/// whole do not pass `clippy` in the crates of the checker
/// (`clippy.toml`), and the patterns that do are listed in
/// `luminus_tidy`, `drops_error`. Time: O(1) each.
pub trait Reading<T>: Sized {
    /// The answer, or the refusal that is the answer "no".
    fn decided(self) -> Stopping<Result<T, Refused>>;

    /// The answer, or none where a rule refused: a bound passed is no
    /// "no", and passes up.
    fn refused_as_none(self) -> Stopping<Option<T>> {
        match self.decided()? {
            Ok(answer) => Ok(Some(answer)),
            Err(refused) if refused.is_bound() => Err(refused.into()),
            Err(Refused { .. }) => Ok(None),
        }
    }

    /// The answer of an attempt, kept, or the attempt given up where a
    /// rule refused (`attempt`).
    fn given_up_where_refused(self) -> Stopping<Tried<T, ()>> {
        Ok(match self.refused_as_none()? {
            Some(answer) => Tried::Kept(answer),
            None => Tried::GivenUp(()),
        })
    }
}

impl<T, E: Stops> Reading<T> for Result<T, E> {
    fn decided(self) -> Stopping<Result<T, Refused>> {
        match self.map_err(Stops::stop) {
            Ok(answer) => Ok(Ok(answer)),
            Err(Stop::Refusal(refused)) => Ok(Err(refused)),
            Err(stop) => Err(stop),
        }
    }
}

/// An error that is no stop of a step: a number out of the range of a
/// type, a part a rule handed back, the words of why a reader did not
/// read, a report said. A result of one is read past by
/// `Answered::answer`.
pub(crate) trait NeverWaits {}

impl NeverWaits for std::num::TryFromIntError {}
impl NeverWaits for std::num::ParseFloatError {}
impl NeverWaits for luminus_rules::Unrefuted {}
impl NeverWaits for luminus_rules::Mismatched {}
impl NeverWaits for luminus_rules::NotFrozen {}
/// Why the rules did not admit a block: a verdict where the block
/// ends, which waits on nothing.
impl NeverWaits for luminus_rules::Refused {}
/// A row a role of the run answers that no member answers: the rule
/// that asks it refuses.
impl NeverWaits for luminus_rules::Unanswered {}
/// A part a rule handed back, as a cast that was not written does.
impl<C> NeverWaits for luminus_rules::Typed<C> {}
/// What a reader says of why it did not read, as words.
impl NeverWaits for String {}
/// The name a pattern of a binding is, where it is no pattern.
impl NeverWaits for Name {}
impl<E: NeverWaits> NeverWaits for &E {}

/// The answer of a result whose error is no stop of a step, or none.
/// Time: O(1).
pub trait Answered<T> {
    fn answer(self) -> Option<T>;
}

impl<T, E: NeverWaits> Answered<T> for Result<T, E> {
    #[expect(
        clippy::disallowed_methods,
        reason = "the one reading of an error that is no stop of a step"
    )]
    // tidy(drops_error): the one reading of an error that is no stop of a step (`Answered`)
    fn answer(self) -> Option<T> {
        self.ok()
    }
}

/// A step waits on this unknown, not solved yet (`Stop::Waits`).
// tidy(waits stop_waits): the one maker of a wait of the checker
pub fn waits(on: Unknown) -> Stop {
    Stop::Waits(on)
}

impl From<Refusal> for Stop {
    // tidy(waits refusal_stuck): the one place the checker reads the rules' wait, as `Stop::Waits`
    fn from(refusal: Refusal) -> Self {
        match refusal {
            Refusal::Stuck(on) => Self::Waits(on),
            refusal @ (Refusal::Wrong(_) | Refusal::Differs(..)) => Self::Refusal(Refused(refusal)),
        }
    }
}

impl From<Refused> for Stop {
    fn from(refused: Refused) -> Self {
        Self::Refusal(refused)
    }
}

impl From<luminus_rules::Mismatched> for Stop {
    fn from(mismatched: luminus_rules::Mismatched) -> Self {
        Refusal::from(mismatched).into()
    }
}

/// A stop that is said: the diagnostic is written. Never a wait, and
/// read past where the walk goes on (`NeverWaits`).
#[derive(Clone, Copy, Debug)]
pub struct Reported;

impl From<Reported> for Stop {
    fn from(_: Reported) -> Self {
        Self::Reported
    }
}

impl NeverWaits for Reported {}

impl From<Wrong> for Refused {
    fn from(wrong: Wrong) -> Self {
        Self(Refusal::Wrong(wrong))
    }
}

impl From<Wrong> for Stop {
    fn from(wrong: Wrong) -> Self {
        Self::Refusal(wrong.into())
    }
}

pub type Stopping<T> = Result<T, Stop>;

/// A binder in scope.
pub struct ScopeEntry<'s> {
    pub name: Option<&'s str>,
    pub local: Local,
    /// The record of the binder.
    pub binder: u32,
    /// The entry of the same name this one hides.
    hidden: Option<usize>,
    /// The entry of the same origin this one hides.
    hidden_origin: Option<usize>,
}

/// When a binder was in scope, and where.
#[derive(Clone, Copy)]
pub struct BinderRecord<'s> {
    pub name: Option<&'s str>,
    /// How many binders stood outside it.
    pub level: u32,
    /// The mark its binder writes, where it is a binder of a function.
    pub mark: Option<Class>,
    /// The binder outside it.
    parent: Option<u32>,
    pub local: Local,
    /// The local it stands for (`CheckerState::origin_of`).
    origin: Option<Local>,
    /// Whether it is a binding of the source that hides a variable a
    /// loop in work writes (`luminus_checker`, `writes.rs`, `hiding`).
    hides: bool,
    /// Whether the checker made it for itself, and no program wrote it
    /// (`enter_own`).
    own: bool,
}

/// A comparison kept to the end of the block: it waited on the value of
/// a binding decided there (`CheckerState::late`).
pub struct LateComparison {
    pub owed: luminus_rules::Owed,
    pub place: Place,
}

/// An attempt open: where the check and each layer stood as it began.
/// Only `begin_attempt` makes one, and `keep` or `give_up` takes it; all
/// three are private to this module, so the only attempts are those of
/// `attempt` and of a stack of them (`attempts`), each of which ends every
/// attempt it began on every path.
#[must_use = "an attempt is ended by `keep` or `give_up`"]
struct Attempt<'s, M> {
    check: Checkpoint<'s>,
    state: M,
}

/// A change the state made in place to one of its own tables, as what
/// undoes it.
enum Change {
    /// A `type` of the block in work was declared.
    Former(Member),
    /// A constructor of it was.
    Constructor(Member),
    /// A binder was marked as hiding a written variable.
    Hides { binder: u32, before: bool },
    /// The local entered at `at` came to stand for `origin`
    /// (`stands_for`), where it hid `hidden_origin`.
    Origin {
        binder: u32,
        at: usize,
        local: Local,
        origin: Local,
        before: Option<Local>,
        hidden_origin: Option<usize>,
    },
}

/// Where the state stood as an attempt began, field by field
/// (`CheckerState::mark`).
pub struct Mark<'s> {
    surrounding: u32,
    roles_in_work: usize,
    instances_in_work: usize,
    instances_failed: usize,
    own: TrailMark,
    here: Option<u32>,
    locals: TrailMark,
    unknowns: crate::unknowns::Mark,
    logs: crate::logs::Mark,
    errors_said: luminus_rules::ErrorsSaidMark,
    mentions_untyped: Option<(&'s str, Option<Failure>)>,
    finishing: bool,
    changes: TrailMark,
}

/// A name of the block in work.
#[derive(Clone, Copy)]
pub struct Own {
    pub statement: u32,
    /// None where the definition failed and left no type.
    pub member: Option<Member>,
    /// Whether the statement that gives its body was met.
    pub defined: bool,
    /// What the attributes of its forward declaration carry to its
    /// definition.
    pub ahead: crate::attributes::Ahead,
}

/// Where a constructor of the block was written.
pub struct Written {
    pub statement: u32,
    /// How many of its binders are the parameters of its type.
    pub parameters: u32,
    pub fields: Vec<Node>,
    pub result: Option<Node>,
}

/// What the field of an instance holds, once read: the member, and
/// whether it gives a tuple, an operation of the machine.
type Held<'s> = (&'s Arc<Block>, Member, bool);

/// The checker's own state over one block (the module's header, Lifetimes).
pub struct CheckerState<'s> {
    /// The roles a decider of the search answers a goal of, which the
    /// askers read (`luminus_checker_asking`, `unify.rs`, `answers`): data the search
    /// registers (`luminus_checker_search`, `deciders.rs`, `DECIDED`), given where the
    /// checker is made.
    decided: &'static [luminus_names::role_table::Role],
    /// The statements of the file, in which a place is read (`written`).
    statements: &'s [Statement<'s>],
    pub(crate) statement: Statement<'s>,
    pub(crate) statement_index: u32,
    pub(crate) names: &'s Names,
    /// The modules of the run.
    pub(crate) program: &'s Program,
    /// What the walk stood under in the statement, a version for each
    /// change (`Surrounding`).
    surroundings: Vec<Surrounding<'s>>,
    /// The version in force.
    surrounding: u32,
    /// The roles read of other modules, each once.
    pub(crate) roles_read: Vec<luminus_names::role_table::Role>,
    /// The roles the block in work plays, each once a statement declared
    /// it and it stood (`luminus_checker`, `roles.rs`, `state_role`).
    pub(crate) roles_in_work: Vec<(luminus_names::role_table::Role, Member)>,
    /// The instances the block in work declares, by their slot, each once
    /// its statement declared it (`luminus_checker`, `statement.rs`, `state_instance`).
    pub(crate) instances_in_work: Vec<(luminus_names::names::Slot, Member)>,
    /// The names of the instances of the block in work whose type failed.
    pub(crate) instances_failed: Vec<(&'s str, u32)>,
    /// The operations of numbers this block read as it began, those its
    /// file and the modules below had not (`luminus_checker`, `called.rs`,
    /// `read_number_operations`), for the table of the run.
    numbers: Vec<luminus_names::NumberOperation>,
    /// What the field of the instance at a former holds, once read
    /// (`luminus_checker_search`, `decisions.rs`, `held`): a memo of the run, which
    /// changes no answer.
    // tidy(table): an answer read again, off with `Shortcuts::kept`: the member a field of an
    // instance holds, read off the table of instances, which no refinement gives
    held: Map<(luminus_names::names::Key, luminus_names::operations::Held), Option<Held<'s>>>,
    // tidy(table): no answer: the members the block binds by name
    pub(crate) own: TrailedMap<&'s str, Own>,
    /// Read anywhere; written through `declare_former` and
    /// `declare_constructor` alone.
    // tidy(table): no answer: the constructors of each `type` of the block
    own_types: Map<Member, Vec<Constructor>>,
    /// The rules of the run, which admits the block of each shape as the
    /// `type` that is it is written (`luminus_checker`, `local.rs`, `unbound_type`).
    pub(crate) admissions: &'s mut luminus_rules::Admissions,
    /// The rules' note of the errors said of the block, which the one
    /// door of what is said notes (`say`) and the admission of the block
    /// takes back (`Judged::admit`), lent by the check as it is made.
    errors_said: luminus_rules::ErrorsSaid,

    pub(crate) scope: Vec<ScopeEntry<'s>>,
    // tidy(table): no answer: the innermost entry of the scope of each name
    innermost: Map<&'s str, usize>,
    /// The innermost entry of each origin in scope.
    // tidy(table): no answer: the innermost entry of the scope of each origin
    innermost_of: Map<Local, usize>,
    binders: Vec<BinderRecord<'s>>,
    // tidy(table): no answer: the place of each local in scope
    locals: TrailedMap<Local, u32>,
    /// What undoes each change the state made in place to its own tables
    /// while an attempt is open (`Change`).
    changes: Trail<Change>,

    /// Read through `unknowns`, the one door to it.
    unknowns: Unknowns,
    /// What the block appends as it goes (`logs.rs`).
    logs: Logs,
    /// What the state read of the statement in work.
    pub(crate) statement_facts: StatementFacts<'s>,
    /// The definition in work ends (`luminus_checker`, `ends.rs`, `finish`): what is still
    /// open now is open for good. Set by `Finishing` alone.
    finishing: bool,
    /// The rule that asks the check in work of a part of its own: the
    /// place of the part, and the section of the rule. Set by
    /// `CheckAsked` alone.
    check_asked: Option<(Place, &'static str)>,

    /// The cycles of calls of the block (`termination.rs`).
    pub(crate) cycles: crate::termination::Cycles,

    /// Where each member of the block was reserved, by its number.
    pub(crate) places: Vec<Place>,
    /// Where the search stands on the paths (`path_index.rs`,
    /// `StandingAt`).
    pub(crate) standing_at: Option<u32>,
    /// The locals of the scope by the locals their types name
    /// (`luminus_checker`, `loops.rs`, `Dependents`).
    pub(crate) dependents: crate::dependents::Dependents,
}

/// What the state reads of the statement in work, beside what the walk
/// holds of it (`luminus_checker`, `layer.rs`, `StatementWalk`): the
/// attributes it is written with and the name with no type it mentions.
/// `start` makes it anew, so nothing of it outlives its statement.
#[derive(Default)]
pub struct StatementFacts<'s> {
    /// The `n` of `budget(n)` on the statement, which the block states
    /// on what it defines.
    pub(crate) budget: Option<std::num::NonZeroU64>,
    /// Whether the statement is written `#[unfolds_only_when_closed]`,
    /// which the block states on the member it defines.
    pub(crate) only_when_closed: bool,
    /// The name with no type that the definition in work mentions, and
    /// where it failed where that is another block.
    pub(crate) mentions_untyped: Option<(&'s str, Option<Failure>)>,
}

/// What the layers above read of what the state read of the statement
/// in work.
impl<'s> StatementFacts<'s> {
    pub fn budget(&self) -> Option<std::num::NonZeroU64> {
        self.budget
    }

    pub fn only_when_closed(&self) -> bool {
        self.only_when_closed
    }

    pub fn mentions_untyped(&self) -> Option<&(&'s str, Option<Failure>)> {
        self.mentions_untyped.as_ref()
    }
}

impl<'s> CheckerState<'s> {
    /// The state over a block of the file whose statements are
    /// `statements`, standing in `statement`, the block's first.
    pub fn new(
        (statements, statement): (&'s [Statement<'s>], Statement<'s>),
        (names, program): (&'s Names, &'s Program),
        (admissions, errors_said): (&'s mut luminus_rules::Admissions, luminus_rules::ErrorsSaid),
        decided: &'static [luminus_names::role_table::Role],
    ) -> Self {
        Self {
            decided,
            statements,
            admissions,
            errors_said,
            program,
            surroundings: vec![Surrounding::default()],
            surrounding: 0,
            roles_read: Vec::new(),
            roles_in_work: Vec::new(),
            instances_in_work: Vec::new(),
            instances_failed: Vec::new(),
            numbers: Vec::new(),
            held: Map::default(),
            statement,
            statement_index: 0,
            names,
            own: TrailedMap::default(),
            own_types: Map::default(),
            scope: Vec::new(),
            innermost: Map::default(),
            innermost_of: Map::default(),
            binders: Vec::new(),
            locals: TrailedMap::default(),
            changes: Trail::new(),
            unknowns: Unknowns::default(),
            logs: Logs::default(),
            statement_facts: StatementFacts::default(),
            finishing: false,
            check_asked: None,
            cycles: crate::termination::Cycles::default(),
            places: Vec::new(),
            standing_at: None,
            dependents: crate::dependents::Dependents::default(),
        }
    }

    /// The place of a part of the statement in work.
    pub fn place(&self, at: At) -> Place {
        Place::new(self.statement_index, at)
    }

    /// What a place names, read in its own statement: the one reading of
    /// a place a walk did not just make. O(1).
    pub fn written(&self, place: Place) -> WrittenAt<'s> {
        place.written_where(self.statements, (self.statement_index, self.statement))
    }

    /// The node a place names where the walk stands in its statement, for
    /// what acts where the walk stands, as a search that writes in front
    /// of the statement in work; none in any other statement. Where the
    /// walk stands is a fact of the run, which no type holds, so this is
    /// read at run time.
    pub fn node_in_work(&self, place: Place) -> Option<Node> {
        if place.statement() != self.statement_index {
            return None;
        }
        match self.written(place).at {
            At::Node(node) => Some(node),
            At::Text(_) | At::First(_) | At::Before(_) => None,
        }
    }

    /// Starts a statement with nothing in scope and nothing waiting,
    /// once the entries the rules made are taken (`start`).
    fn start(&mut self, statement: Statement<'s>, index: u32) {
        self.statement = statement;
        self.statement_index = index;
        self.leave(0);
        // Version 0 names nothing; the versions after it stay, as an
        // unknown of an earlier statement holds where it stood by one.
        self.surrounding = 0;
        self.unknowns.start();
        self.finishing = false;
        self.statement_facts = StatementFacts::default();
    }

    /// Brings a binder into scope, the innermost. O(1).
    pub fn enter(&mut self, name: Option<&'s str>, local: Local) {
        self.enter_marked(name, local, None);
    }

    /// Brings a binder of a function into scope, with the mark it writes.
    ///
    /// # Panics
    ///
    /// When the local is in scope already: a local has one record, read
    /// by the unknowns made while it is open, and a statement in front
    /// is entered once, under its name, where it is bound (`luminus_checker_tokens`, `in_front.rs`,
    /// `bind`). The rows of an or-pattern enter one local on paths that
    /// leave the scope between them, so no token used up by entering
    /// can stand for this.
    pub fn enter_marked(&mut self, name: Option<&'s str>, local: Local, mark: Option<Class>) {
        self.enter_for(name, local, mark, None, false);
    }

    /// Brings into scope a binder the checker makes for itself, which no
    /// program writes and whose name it never reads: the parts a loop's
    /// head opens and the fuel of a measure (`luminus_checker`,
    /// `loops.rs`, `measure.rs`). It is no hypothesis of a hole
    /// (`language/proofs.md`, Decided arithmetic, Hypotheses, which are
    /// the program's), so no reading of the scope reads its type, which
    /// may hold unknowns that only the end of its part solves
    /// (`is_own`). O(1).
    pub fn enter_own(&mut self, local: Local, mark: Option<Class>) {
        self.enter_for(None, local, mark, None, true);
    }

    /// Whether a local in scope is a binder the checker made for itself
    /// (`enter_own`). O(1).
    pub fn is_own(&self, local: Local) -> bool {
        self.locals
            .get(&local)
            .is_some_and(|&binder| self.binders[binder as usize].own)
    }

    /// Brings into scope a binder that stands for `origin`, a local
    /// handed to a join point, a loop or a label (`luminus_checker`, `loops.rs`, `Handed`):
    /// it is found for that local from here on. O(1).
    pub fn enter_standing_for(
        &mut self,
        name: Option<&'s str>,
        local: Local,
        mark: Option<Class>,
        origin: Local,
    ) {
        self.enter_for(name, local, mark, Some(origin), false);
    }

    fn enter_for(
        &mut self,
        name: Option<&'s str>,
        local: Local,
        mark: Option<Class>,
        origin: Option<Local>,
        own: bool,
    ) {
        {
            assert!(
                self.bound_at(local).is_none(),
                "a local is entered once while it is in scope"
            );
        }
        let binder = self.binders.len() as u32;
        self.binders.push(BinderRecord {
            name,
            level: self.scope.len() as u32,
            mark,
            parent: self.scope.last().map(|entry| entry.binder),
            local,
            origin,
            hides: false,
            own,
        });
        self.locals.insert(local, binder);
        self.push_entry(name, local, binder);
    }

    /// Pushes the entry of a binder, under its name and its origin.
    fn push_entry(&mut self, name: Option<&'s str>, local: Local, binder: u32) {
        let at = self.scope.len();
        let hidden = name.and_then(|name| self.innermost.insert(name, at));
        let hidden_origin = self.innermost_of.insert(self.origin_of(local), at);
        self.scope.push(ScopeEntry {
            name,
            local,
            binder,
            hidden,
            hidden_origin,
        });
    }

    /// The local a local stands for: itself, or the origin of what the
    /// binder it is handed stands for. O(1).
    /// How a message names a local: the name of its binder, or the part
    /// as written it was bound for in front, or `_`, as for a name nobody
    /// wrote (`luminus_reduced::unwritten`).
    pub fn named_local(&self, local: Local) -> &str {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].name)
            .filter(|name| !luminus_reduced::unwritten(name))
            .or_else(|| self.logs.as_written.get(&local).map(String::as_str))
            .unwrap_or("_")
    }

    /// The name a local was bound by and its place in the scope, where
    /// its binder is in scope. O(1).
    pub fn bound_as(&self, local: Local) -> Option<(&'s str, usize)> {
        let level = self.bound_at(local)?;
        Some((self.binders[self.scope[level].binder as usize].name?, level))
    }

    /// The place in the scope of a local whose binder is in scope. O(1).
    fn bound_at(&self, local: Local) -> Option<usize> {
        let level = self.binders[*self.locals.get(&local)? as usize].level as usize;
        let entry = self.scope.get(level)?;
        (entry.local == local).then_some(level)
    }

    pub fn origin_of(&self, local: Local) -> Local {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].origin)
            .unwrap_or(local)
    }

    /// How many of the binders `indexed`, entered by an index of the
    /// scope outermost first, still stand where they stood: a binder
    /// stands on the ones below it, so the first that is where it was
    /// says the rest are. O(the binders that left).
    pub fn indexed_standing<T>(&self, indexed: &[T], binder: impl Fn(&T) -> u32) -> usize {
        let mut kept = indexed.len().min(self.scope.len());
        while kept > 0 && self.scope[kept - 1].binder != binder(&indexed[kept - 1]) {
            kept -= 1;
        }
        kept
    }

    /// The innermost local in scope of a name that `skip` does not pass
    /// over, by the chain of the entries that hide one another. O(the
    /// entries of the name passed over).
    pub fn innermost_named_unless(
        &self,
        name: &str,
        skip: impl Fn(&Self, Local) -> bool,
    ) -> Option<Local> {
        let mut at = *self.innermost.get(name)?;
        loop {
            let local = self.scope[at].local;
            if !skip(self, local) {
                return Some(local);
            }
            at = self.scope[at].hidden?;
        }
    }

    /// Marks the binder of `local` as a binding of the source that hides a
    /// variable a loop in work writes. O(1).
    pub fn mark_hiding(&mut self, local: Local) {
        if let Some(&binder) = self.locals.get(&local) {
            let before = std::mem::replace(&mut self.binders[binder as usize].hides, true);
            self.changes.record(|| Change::Hides { binder, before });
        }
    }

    /// Whether the binder of `local` is a binding that hides a variable a
    /// loop in work writes (`mark_hiding`). O(1).
    pub fn hides(&self, local: Local) -> bool {
        self.locals
            .get(&local)
            .is_some_and(|&binder| self.binders[binder as usize].hides)
    }

    /// The local entered last stands for `origin` from here on: a write
    /// of a written variable stands for what the variable stands for, so
    /// its current value is found by its origin, whatever binding hides
    /// its name since. O(1).
    pub fn stands_for(&mut self, local: Local, origin: Local) {
        let Some(&binder) = self.locals.get(&local) else {
            return;
        };
        let at = self.binders[binder as usize].level as usize;
        if self.scope.get(at).map(|entry| entry.local) != Some(local) {
            return;
        }
        let hidden_origin = self.scope[at].hidden_origin;
        match hidden_origin {
            Some(hidden) => self.innermost_of.insert(local, hidden),
            None => self.innermost_of.remove(&local),
        };
        let before = self.binders[binder as usize].origin.replace(origin);
        self.scope[at].hidden_origin = self.innermost_of.insert(origin, at);
        self.changes.record(|| Change::Origin {
            binder,
            at,
            local,
            origin,
            before,
            hidden_origin,
        });
    }

    /// The innermost local in scope that stands for an origin, with its
    /// place in the scope. O(1).
    pub fn standing_for(&self, origin: Local) -> Option<(usize, Local)> {
        let at = *self.innermost_of.get(&origin)?;
        Some((at, self.scope[at].local))
    }

    /// The mark the binder of a local writes, where it is in scope.
    pub fn mark_of_local(&self, local: Local) -> Option<Class> {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].mark)
    }

    /// Takes out of scope every binder past the outermost `depth`. O(1)
    /// for each.
    pub fn leave(&mut self, depth: usize) {
        while self.scope.len() > depth {
            let entry = self.scope.pop().expect("the scope is deeper");
            if let Some(name) = entry.name {
                match entry.hidden {
                    Some(hidden) => self.innermost.insert(name, hidden),
                    None => self.innermost.remove(name),
                };
            }
            let origin = self.origin_of(entry.local);
            match entry.hidden_origin {
                Some(hidden) => self.innermost_of.insert(origin, hidden),
                None => self.innermost_of.remove(&origin),
            };
        }
    }

    /// The scope as it is now, by its innermost binder.
    fn here(&self) -> Option<u32> {
        self.scope.last().map(|entry| entry.binder)
    }

    /// Where the walk stands now, the writer standing in `environment`.
    pub fn standing(&self, environment: Environment) -> Standing {
        Standing {
            scope: self.here(),
            environment,
            surrounding: self.surrounding,
        }
    }

    /// Makes the scope the one whose innermost binder is `top`: the
    /// binders down to the first the two scopes share are left, and those
    /// of the other entered again. O(the binders between the two).
    fn move_to(&mut self, top: Option<u32>) {
        let mut entered = Vec::new();
        let mut at = top;
        let shared = loop {
            let Some(binder) = at else { break 0 };
            let record = &self.binders[binder as usize];
            let level = record.level as usize;
            if self
                .scope
                .get(level)
                .is_some_and(|entry| entry.binder == binder)
            {
                break level + 1;
            }
            entered.push(binder);
            at = record.parent;
        };
        self.leave(shared);
        for binder in entered.into_iter().rev() {
            let record = &self.binders[binder as usize];
            let (name, local) = (record.name, record.local);
            self.push_entry(name, local, binder);
        }
    }

    /// The innermost binder of a name.
    pub fn find(&self, name: &str) -> Option<&ScopeEntry<'s>> {
        self.innermost.get(name).map(|index| &self.scope[*index])
    }

    /// How many binders stand outside the innermost binder of a name.
    pub fn find_depth(&self, name: &str) -> Option<usize> {
        self.innermost.get(name).copied()
    }

    /// The constructors of a `type`, where the member is one.
    pub fn constructors(
        &self,
        block: Option<&Arc<Block>>,
        member: Member,
    ) -> Option<&[Constructor]> {
        match block {
            None => self.own_types.get(&member).map(Vec::as_slice),
            Some(block) => {
                luminus_names::outside::constructors(self.names, self.program, block, member)
            }
        }
    }

    /// The module of a block, where it is of another file.
    pub fn home(&self, block: Option<&Arc<Block>>) -> Option<&'s Arc<Module>> {
        let program: &'s Program = self.program;
        program.home(Arc::as_ptr(block?) as usize)
    }

    /// Refuses a constructor of a `type` of another module that its
    /// module does not export (LUS1005). Every way the source writes a
    /// constructor comes here: a value built by `.name`, `.(...)`,
    /// `Type.name` and `Type.(...)`, a branch of a `match`, and a pattern
    /// of a binding or of a parameter. `block` is the address of the block
    /// of the type, none for the block in work. O(1).
    pub fn may_write(
        &mut self,
        block: Option<usize>,
        constructor: &Constructor,
        at: At,
    ) -> Stopping<()> {
        let program: &'s Program = self.program;
        let home = block.and_then(|block| program.home(block));
        let Some(module) = home.filter(|_| !constructor.public) else {
            return Ok(());
        };
        let message = match &constructor.name {
            Some(name) => Message::new("`{module}` does not export the constructor `.{name}`")
                .with("name", luminus_diagnostics::Value::Text(name.clone())),
            None => Message::new("`{module}` does not export the constructor of this type"),
        };
        Err(self.error_found_by(
            Code::NameNotPublic,
            "syntax.md#modules-and-visibility",
            at,
            message.with(
                "module",
                luminus_diagnostics::Value::Text(module.name().to_owned()),
            ),
        ))
    }

    /// What a name bound to a module, or to a field of one, in a block
    /// around the walk stands for, where no binder inside that block
    /// hides it.
    pub(crate) fn alias(&self, name: &'s str) -> Option<&'s Stands> {
        let (stands, outside) = self.surrounding_in_force().aliases.get(&name)?;
        match self.innermost.get(name) {
            Some(binder) if *binder as u32 >= *outside => None,
            _ => Some(stands),
        }
    }

    /// Binds a name of the block in work to what a path through a module
    /// ends in, from here to the end of the block.
    pub fn bind_alias(&mut self, name: &'s str, stands: &'s Stands) {
        let outside = self.scope.len() as u32;
        let aliases = self
            .surrounding_in_force()
            .aliases
            .with(name, (stands, outside));
        self.surrounding = self.version_with(|surrounding| surrounding.aliases = aliases);
    }

    fn surrounding_in_force(&self) -> &Surrounding<'s> {
        &self.surroundings[self.surrounding as usize]
    }

    /// The version of what the walk stands under that `change` makes of
    /// the one in force, which stays in force. O(1).
    fn version_with(&mut self, change: impl FnOnce(&mut Surrounding<'s>)) -> u32 {
        let mut surrounding = self.surrounding_in_force().clone();
        change(&mut surrounding);
        self.surroundings.push(surrounding);
        self.surroundings.len() as u32 - 1
    }

    /// Declares a `type` of the block in work, with no constructor yet.
    pub fn declare_former(&mut self, former: Member) {
        self.own_types.insert(former, Vec::new());
        self.changes.record(|| Change::Former(former));
    }

    /// Declares a constructor of a `type` declared.
    pub fn declare_constructor(&mut self, former: Member, constructor: Constructor) {
        self.own_types
            .get_mut(&former)
            .expect("the type is there")
            .push(constructor);
        self.changes.record(|| Change::Constructor(former));
    }
}

/// Every field is named in `mark`, with how it comes back (the module's
/// header, Giving up). O(the fields) to mark and to keep; going back
/// O(what was changed since).
impl<'s> Part for CheckerState<'s> {
    type Mark = Mark<'s>;

    /// Marks every field as an attempt begins. Each field is named, with
    /// how it comes back (the module's header, Giving up). O(the fields).
    fn mark(&mut self) -> Mark<'s> {
        let Self {
            // Unchanged inside an attempt: the statement changes only
            // where one starts, which no attempt spans, and a shape
            // admitted is one block for each shape, whoever admits it.
            decided: _,
            statements: _,
            statement: _,
            statement_index: _,
            names: _,
            program: _,
            admissions: _,
            // Numberings, which no answer reads as made by the attempt.
            surroundings: _,
            binders: _,
            // One for each member, taken back where an attempt given up
            // takes back the members it reserved (`give_up`).
            places: _,
            // What was read stays read, for the answer that leaves it.
            roles_read: _,
            // Memos of what is frozen.
            held: _,
            // Read as the block begins, before any attempt.
            numbers: _,
            // A setting, put back by whoever set it.
            standing_at: _,
            dependents: _,
            // Written where the statements of the block end, which no
            // attempt spans, and where a member written inside a part
            // ends, which only giving that part up takes back, and that
            // refuses the block (`luminus_rules`, `Check::member_ends`).
            cycles: _,
            // Comes back to where it stood (`move_to`), its maps with it.
            scope,
            innermost: _,
            innermost_of: _,
            surrounding,
            roles_in_work,
            instances_in_work,
            instances_failed,
            own,
            own_types: _,
            locals,
            changes,
            unknowns,
            logs,
            errors_said,
            statement_facts,
            finishing,
            // Put back by the bracket that set it, on every path.
            check_asked: _,
        } = self;
        let StatementFacts {
            mentions_untyped,
            // Read once of the source where the statement starts.
            budget: _,
            only_when_closed: _,
        } = statement_facts;
        Mark {
            surrounding: *surrounding,
            roles_in_work: roles_in_work.len(),
            instances_in_work: instances_in_work.len(),
            instances_failed: instances_failed.len(),
            own: own.mark(),
            here: scope.last().map(|entry| entry.binder),
            locals: locals.mark(),
            unknowns: unknowns.mark(),
            logs: logs.mark(),
            errors_said: errors_said.mark(),
            mentions_untyped: mentions_untyped.clone(),
            finishing: *finishing,
            changes: changes.mark(),
        }
    }

    /// Keeps what was changed since the mark.
    fn keep(&mut self, mark: Mark<'s>) {
        self.own.keep(mark.own);
        self.locals.keep(mark.locals);
        self.unknowns.keep(mark.unknowns);
        self.logs.keep(mark.logs);
        self.changes.commit(mark.changes);
    }

    /// Takes back what was changed since the mark, each field as `mark`
    /// says. O(what was changed since).
    fn back(&mut self, mark: Mark<'s>) {
        self.unknowns.give_up(mark.unknowns);
        self.logs.back(mark.logs);
        self.errors_said.back(mark.errors_said);
        self.own.back(mark.own);
        // The scope as it stood, before the binders' records come back:
        // what is left is left by the origins it was entered under.
        self.move_to(mark.here);
        let (own_types, binders) = (&mut self.own_types, &mut self.binders);
        let (scope, innermost_of) = (&mut self.scope, &mut self.innermost_of);
        self.changes.back(mark.changes, |change| match change {
            Change::Former(former) => {
                own_types.remove(&former);
            }
            Change::Constructor(former) => {
                if let Some(constructors) = own_types.get_mut(&former) {
                    constructors.pop();
                }
            }
            Change::Hides { binder, before } => binders[binder as usize].hides = before,
            Change::Origin {
                binder,
                at,
                local,
                origin,
                before,
                hidden_origin,
            } => {
                binders[binder as usize].origin = before;
                if let Some(entry) = scope.get_mut(at).filter(|entry| entry.binder == binder) {
                    match entry.hidden_origin {
                        Some(hidden) => innermost_of.insert(origin, hidden),
                        None => innermost_of.remove(&origin),
                    };
                    entry.hidden_origin = hidden_origin;
                    innermost_of.insert(local, at);
                }
            }
        });
        self.locals.back(mark.locals);
        self.surrounding = mark.surrounding;
        self.roles_in_work.truncate(mark.roles_in_work);
        self.instances_in_work.truncate(mark.instances_in_work);
        self.instances_failed.truncate(mark.instances_failed);
        self.statement_facts.mentions_untyped = mark.mentions_untyped;
        self.finishing = mark.finishing;
    }
}

impl<'s> CheckerState<'s> {
    /// Says an error of `code` at `at` (`say`), and stops what found it.
    pub fn error(&mut self, code: Code, at: impl Where, message: Message) -> Stop {
        let place = at.place(self);
        self.say(Diagnostic::new(code, place, message));
        Stop::Reported
    }

    /// The error of a code of several sections, found by the rule of
    /// `section` (`say`).
    pub fn error_found_by(
        &mut self,
        code: Code,
        section: &str,
        at: impl Where,
        message: Message,
    ) -> Stop {
        let place = at.place(self);
        self.say(Diagnostic::new(code, place, message).found_by(section));
        Stop::Reported
    }
}

/// `self` names the member for the extent of a walk (`luminus_structures`, `setting.rs`):
/// what the walk stands under is the version of it that names the
/// member, and the version that stood before is put back after.
pub struct SelfValue(pub Option<Member>);

impl<'s, L: CheckerLayer<'s>> Setting<L> for SelfValue {
    /// The version that stood.
    type Before = u32;

    fn put(self, check: &mut L, _: Bracket) -> u32 {
        let run = &mut check.checker().state;
        let before = run.surrounding;
        run.name_self_value(self.0);
        before
    }

    fn put_back(before: u32, check: &mut L, _: Bracket) {
        check.checker().state.surrounding = before;
    }
}

/// The names a block binds to modules, bound from their statements to
/// the end of the block (`luminus_structures`, `setting.rs`): the version of what the walk
/// stands under that stood as the block began is put back after it.
pub struct NamesOfBlock;

impl<'s, L: CheckerLayer<'s>> Setting<L> for NamesOfBlock {
    /// The version that stood.
    type Before = u32;

    fn put(self, check: &mut L, _: Bracket) -> u32 {
        check.checker().state.surrounding
    }

    fn put_back(before: u32, check: &mut L, _: Bracket) {
        check.checker().state.surrounding = before;
    }
}

/// A walk in `statement`, a statement apart from the one in work, with
/// nothing of it in work (`luminus_structures`, `setting.rs`): what the state reads of the
/// statement is new, `self` and `Self` name nothing, and the parts in
/// work are set aside. The statement in work, what the state read of
/// it, what the walk stood under and its parts are put back after: a
/// declaration read against the expected type of its role
/// (`luminus_checker`, `expected_types.rs`).
pub struct StatementApart<'s>(pub Statement<'s>);

impl<'s, L: CheckerLayer<'s>> Setting<L> for StatementApart<'s> {
    type Before = (L::Aside, Statement<'s>, StatementFacts<'s>, u32);

    fn put(self, check: &mut L, _: Bracket) -> Self::Before {
        let parts = check.set_aside(Parts::Apart);
        let run = &mut check.checker().state;
        let statement = std::mem::replace(&mut run.statement, self.0);
        let facts = std::mem::take(&mut run.statement_facts);
        let surrounding = run.surrounding;
        run.surrounding = run.version_with(|surrounding| {
            (surrounding.self_value, surrounding.self_type) = (None, None);
        });
        (parts, statement, facts, surrounding)
    }

    fn put_back((parts, statement, facts, surrounding): Self::Before, check: &mut L, _: Bracket) {
        let run = &mut check.checker().state;
        run.statement = statement;
        run.statement_facts = facts;
        run.surrounding = surrounding;
        check.bring_back(parts);
    }
}

luminus_structures::field_setting!(
    /// The definition in work ends (`luminus_checker`, `ends.rs`,
    /// `finish`), for the extent of a walk (`luminus_structures`, `setting.rs`): what is still
    /// open there is open for good, so a rule that refuses for an unknown
    /// says it cannot be inferred (`luminus_checker_report`, `blame.rs`),
    /// and not past it.
    pub Finishing(bool) for ['s, L: CheckerLayer<'s>] L,
    |check| &mut check.checker().state.finishing
);

impl CheckerState<'_> {
    /// Whether the definition in work ends (`finishing`).
    pub fn is_finishing(&self) -> bool {
        self.finishing
    }

    /// The section of the rule that asked the check in work of the part
    /// at `place`, where one did (`CheckAsked`).
    pub fn check_asked_at(&self, place: Place) -> Option<&'static str> {
        self.check_asked
            .and_then(|(asked, section)| (asked == place).then_some(section))
    }
}

luminus_structures::field_setting!(
    /// The rule that asks a check of a part of its own, a comparison or
    /// that a block gives a value, for the extent of that check
    /// (`luminus_structures`, `setting.rs`): the place of the part and the
    /// section of the rule. A diagnostic names the rule that asked the
    /// check (`language/errors.md`, top), so a refusal of that check said
    /// at that place names that section, and one said anywhere else,
    /// inside the part, names its own (`luminus_checker_report`,
    /// `blame.rs`). A comparison owed keeps it, and is asked again under
    /// it (`unknowns.rs`, `Waits::Owed`), and so does the proof of a cast
    /// it wrote (`luminus_checker_search`, `deciders.rs`, `Failing`).
    pub CheckAsked(Option<(Place, &'static str)>) for ['s, L: CheckerLayer<'s>] L,
    |check| &mut check.checker().state.check_asked
);

/// What the layers above read of the state, and the one method that
/// changes each thing the logs (`Logs`) and the cycles (`Cycles`) hold;
/// and the admissions of the run.
impl<'s> CheckerState<'s> {
    pub fn statement(&self) -> Statement<'s> {
        self.statement
    }

    pub fn statement_index(&self) -> u32 {
        self.statement_index
    }

    /// The statements of the file, by their number.
    pub fn statements(&self) -> &'s [Statement<'s>] {
        self.statements
    }

    pub fn scope(&self) -> &[ScopeEntry<'s>] {
        &self.scope
    }

    pub fn binders(&self) -> &[BinderRecord<'s>] {
        &self.binders
    }

    pub fn names(&self) -> &'s Names {
        self.names
    }

    pub fn program(&self) -> &'s Program {
        self.program
    }

    pub fn places(&self) -> &[Place] {
        &self.places
    }

    pub fn own_types(&self) -> &Map<Member, Vec<Constructor>> {
        &self.own_types
    }

    pub fn decided(&self) -> &'static [luminus_names::role_table::Role] {
        self.decided
    }

    pub fn held(
        &self,
    ) -> &Map<(luminus_names::names::Key, luminus_names::operations::Held), Option<Held<'s>>> {
        &self.held
    }

    pub fn locals(&self) -> &TrailedMap<Local, u32> {
        &self.locals
    }

    pub fn own(&self) -> &TrailedMap<&'s str, Own> {
        &self.own
    }

    /// The member `self` names where the walk stands.
    pub fn self_value(&self) -> Option<Member> {
        self.surrounding_in_force().self_value
    }

    /// The member `Self` names where the walk stands.
    pub fn self_type(&self) -> Option<Member> {
        self.surrounding_in_force().self_type
    }

    /// What `self` and `Self` name in a version of what the walk stands
    /// under.
    pub fn selves_at(&self, version: u32) -> (Option<Member>, Option<Member>) {
        let surrounding = &self.surroundings[version as usize];
        (surrounding.self_value, surrounding.self_type)
    }

    /// The version in force with `self` naming nothing, put in force by
    /// whoever stands in it (`Surroundings`).
    pub fn surrounding_with_no_self_value(&mut self) -> u32 {
        self.version_with(|surrounding| surrounding.self_value = None)
    }

    pub fn statement_facts(&self) -> &StatementFacts<'s> {
        &self.statement_facts
    }

    /// What the block said so far, in order.
    pub fn said(&self) -> &[Diagnostic<Place>] {
        &self.logs.diagnostics
    }

    /// The reasons the rules logged for members of the block.
    pub fn reasons(&self) -> &[(Member, luminus_rules::Reason)] {
        &self.logs.reasons
    }

    /// The symbols of the externals the block kept.
    pub fn symbols(&self) -> &[luminus_names::names::ExternalSymbol] {
        &self.logs.symbols
    }

    /// The fields a binding that started a constructor gave, in the
    /// cells of the shell `shell` (`started`).
    pub fn started_in(&self, shell: Local) -> Option<&Vec<(u32, Local)>> {
        self.logs.started.get(&shell)
    }

    /// Says a diagnostic: the one door every diagnostic of the block is
    /// written through (`error`, `error_found_by`, `say_all`). An error
    /// is noted on the rules' note too (`ErrorsSaid`), so the block it is
    /// said of is not admitted.
    pub fn say(&mut self, diagnostic: Diagnostic<Place>) {
        if diagnostic.code.severity() == luminus_diagnostics::Severity::Error {
            self.errors_said.note();
        }
        self.logs.diagnostics.push(diagnostic);
    }

    /// Where the part that failed and said the diagnostic at `said`
    /// stood on the log, none where no part that failed said it: such
    /// an error stopped its statement, or was said where the walk went
    /// on past it, at no point kept. O(the parts that failed in the
    /// block in work since its last statement ended).
    pub(crate) fn failed_at(&self, said: usize) -> Option<crate::path_index::Point> {
        self.logs
            .failed
            .iter()
            .rev()
            .find(|failed| failed.said.contains(&said))
            .map(|failed| failed.at)
    }

    /// Notes that what was said since the first `from` diagnostics rests
    /// on an error said before it in its statement, which was taken back
    /// by none: it is withdrawn where the statement ends
    /// (`withdraw_resting`), outside every attempt. O(what it notes).
    pub fn rests_since(&mut self, from: usize) {
        let said = self.logs.diagnostics.len();
        self.logs.resting.extend(from..said);
    }

    /// Withdraws what rests on an error said before it (`rests_since`),
    /// where a top-level statement ends, and forgets where its parts that
    /// failed stood, which no question reads after it. O(what was said).
    pub fn withdraw_resting(&mut self) {
        self.logs.failed.clear();
        let resting: Set<usize> = self.logs.resting.take().into_iter().collect();
        if resting.is_empty() {
            return;
        }
        let said = self.logs.diagnostics.take();
        self.logs.diagnostics.extend(
            said.into_iter()
                .enumerate()
                .filter(|(at, _)| !resting.contains(at))
                .map(|(_, diagnostic)| diagnostic),
        );
    }

    /// Says each diagnostic, in order.
    pub fn say_all(&mut self, said: impl IntoIterator<Item = Diagnostic<Place>>) {
        for diagnostic in said {
            self.say(diagnostic);
        }
    }

    /// Takes back what was said since the first `from` diagnostics, for
    /// whoever says again those it keeps (`say`). An error taken back
    /// stays noted (`ErrorsSaid`), which only an attempt given up takes
    /// back. A part that failed and said one of them is forgotten, and
    /// what is said again stood at no point kept.
    pub fn take_said_since(&mut self, from: usize) -> Vec<Diagnostic<Place>> {
        self.logs.failed.retain(|failed| failed.said.end <= from);
        self.logs.diagnostics.split_off(from)
    }

    /// Keeps the symbol of an external for the table of the run.
    pub fn keep_symbol(&mut self, symbol: luminus_names::names::ExternalSymbol) {
        self.logs.symbols.push(symbol);
    }

    /// Keeps the reasons the rules logged for members of the block.
    pub fn add_reasons(
        &mut self,
        reasons: impl IntoIterator<Item = (Member, luminus_rules::Reason)>,
    ) {
        self.logs.reasons.extend(reasons);
    }

    /// Forgets the reasons logged for `members`, which their walk again
    /// logs anew.
    pub fn forget_reasons_of(&mut self, members: &[Member]) {
        self.logs.reasons.retain(|(of, _)| !members.contains(of));
    }

    /// How a local is written in a message.
    pub fn write_as(&mut self, local: Local, text: String) {
        self.logs.as_written.insert(local, text);
    }

    /// The fields a binding that starts a constructor gave, in the cells
    /// of the shell `shell` (`luminus_checker`, `starts.rs`).
    pub fn started(&mut self, shell: Local, given: Vec<(u32, Local)>) {
        self.logs.started.insert(shell, given);
    }

    /// What the end of a statement found of the judgments its members
    /// hold where they call one another (`termination.rs`).
    pub fn holds_found(
        &mut self,
        not_ending: Vec<(Member, luminus_rules::terms::Holds)>,
        asked: Vec<luminus_rules::HoldsQuestion>,
    ) {
        for (member, place) in not_ending {
            self.cycles
                .not_ending
                .entry(member)
                .or_default()
                .push(place);
        }
        for ask in asked {
            self.cycles.asked.entry(ask.member).or_default().push(ask);
        }
    }

    /// Keeps the source of a definition, to walk it again with a fuel.
    pub fn keep_source(&mut self, member: Member, source: crate::termination::Source) {
        self.cycles.sources.insert(member, source);
    }

    /// The source of a definition, now walked again; none where none was
    /// kept.
    pub fn walk_source_again(&mut self, member: Member) -> Option<crate::termination::Source> {
        let source = self.cycles.sources.get_mut(&member)?;
        source.walked = true;
        Some(*source)
    }

    /// The first cycle to walk again with a fuel, taken off.
    pub fn take_again(&mut self) -> Option<Vec<Member>> {
        (!self.cycles.again.is_empty()).then(|| self.cycles.again.remove(0))
    }

    /// A member of a cycle walked again is `fueled` there.
    pub fn renamed(&mut self, member: Member, fueled: Member) {
        self.cycles.renamed.push((member, fueled));
    }

    /// No member of a cycle is walked again under another name.
    pub fn clear_renamed(&mut self) {
        self.cycles.renamed.clear();
    }

    pub fn admissions(&mut self) -> &mut luminus_rules::Admissions {
        self.admissions
    }
}

/// What the walk changes of the state, each through one method: where it
/// stands in the file, what `self`, `Self` and a bare name of a result
/// stand for, the names of the block, the members reserved, the roles and
/// instances the block declares, and the memo of what instances hold.
impl<'s> CheckerState<'s> {
    /// Stands in another statement of the file, for what is said there.
    pub fn stand_in_statement(&mut self, statement: Statement<'s>, index: u32) {
        self.statement = statement;
        self.statement_index = index;
    }

    /// The member `self` names from here to the end of the statement in
    /// work, whose start names none again: what a definition names
    /// (`luminus_checker`, `definition.rs`). A walk that names another for
    /// its own extent is given `SelfValue`.
    pub fn name_self_value(&mut self, member: Option<Member>) {
        self.surrounding = self.version_with(|surrounding| surrounding.self_value = member);
    }

    /// The member `Self` names from here to the end of what puts back
    /// what the walk stands under around it, the walk elsewhere a `type`
    /// of a block is written in (`Surroundings`), or the start of the
    /// statement.
    pub fn name_self_type(&mut self, member: Option<Member>) {
        self.surrounding = self.version_with(|surrounding| surrounding.self_type = member);
    }

    /// A name of the block in work.
    pub fn name_own(&mut self, name: &'s str, own: Own) {
        self.own.insert(name, own);
    }

    /// A member reserved, at the place its errors are reported.
    pub fn reserved_at(&mut self, place: Place) {
        self.places.push(place);
    }

    /// A role the block in work plays.
    pub fn role_declared(&mut self, role: luminus_names::role_table::Role, member: Member) {
        self.roles_in_work.push((role, member));
    }

    /// An instance the block in work declares, at its slot.
    pub fn instance_declared(&mut self, slot: luminus_names::names::Slot, member: Member) {
        self.instances_in_work.push((slot, member));
    }

    /// Whether the block in work declares an instance at a slot.
    pub fn declares_instance(&self, slot: luminus_names::names::Slot) -> bool {
        self.instances_in_work.iter().any(|(at, _)| *at == slot)
    }

    /// Keeps an operation of numbers the block read as it began.
    pub fn number_read(&mut self, number: luminus_names::NumberOperation) {
        self.numbers.push(number);
    }

    /// Whether the run, the file or this block read the operation of
    /// numbers at the former that plays `role`.
    pub fn number_known(
        &self,
        role: luminus_names::role_table::Role,
        operation: luminus_names::operations::Operation,
    ) -> bool {
        self.names.number_read(role, operation)
            || self.program.number_read(role, operation)
            || self
                .numbers
                .iter()
                .any(|(its, read, _)| (*its, *read) == (role, operation))
    }

    /// The operation of numbers a member is, read by this block, its file
    /// or a module of the run (`luminus_names`, `operations.rs`). O(1)
    /// expected, and the few this block read.
    pub fn operation_of(
        &self,
        block: &Arc<Block>,
        member: Member,
    ) -> Option<luminus_names::operations::Operation> {
        let read = self.numbers.iter().find_map(|(_, operation, held)| {
            let (its, at) = held.as_ref()?;
            (Arc::ptr_eq(its, block) && *at == member).then_some(*operation)
        });
        read.or_else(|| self.names.operation_of(block, member))
            .or_else(|| self.program.operation_of(block, member))
    }

    /// An instance of the block in work whose type failed.
    pub fn instance_failed(&mut self, name: &'s str, statement: u32) {
        self.instances_failed.push((name, statement));
    }

    /// What the field of the instance at a former holds, kept
    /// (`luminus_checker_search`, `decisions.rs`, `held`).
    pub fn hold(
        &mut self,
        key: (luminus_names::names::Key, luminus_names::operations::Held),
        found: Option<Held<'s>>,
    ) {
        self.held.insert(key, found);
    }

    /// What the block leaves where it ends, the state taken apart.
    pub fn into_ended(self) -> Ended<'s> {
        Ended {
            admissions: self.admissions,
            errors_said: self.errors_said,
            places: self.places,
            roles_read: self.roles_read,
            roles: self.roles_in_work,
            numbers: self.numbers,
            instances: self.instances_in_work,
            instances_failed: self.instances_failed,
            diagnostics: self.logs.diagnostics.into_vec(),
            symbols: self.logs.symbols.into_vec(),
            own_types: self.own_types,
        }
    }
}

/// What the state leaves where the block ends (`CheckerState::into_ended`).
pub struct Ended<'s> {
    pub admissions: &'s mut luminus_rules::Admissions,
    /// The rules' note of the errors said, for the admission of the
    /// block.
    pub errors_said: luminus_rules::ErrorsSaid,
    pub places: Vec<Place>,
    pub roles_read: Vec<luminus_names::role_table::Role>,
    pub roles: Vec<(luminus_names::role_table::Role, Member)>,
    pub instances: Vec<(luminus_names::names::Slot, Member)>,
    pub numbers: Vec<luminus_names::NumberOperation>,
    pub instances_failed: Vec<(&'s str, u32)>,
    /// What the block said, in order.
    pub diagnostics: Vec<Diagnostic<Place>>,
    /// The symbols of the externals the block kept.
    pub symbols: Vec<luminus_names::names::ExternalSymbol>,
    // tidy(table): no answer: the constructors of each `type` of the block, as the state left them
    // where the block ends
    pub own_types: Map<Member, Vec<Constructor>>,
}

/// What an attempt answers: what it keeps, or what leaves it given up.
pub enum Tried<T, L> {
    /// What was done is kept, and this is its answer.
    Kept(T),
    /// What was done is taken back, and only this leaves it.
    GivenUp(L),
}

/// What may leave an attempt given up: a type that holds nothing of the
/// region, whose values, parts and terms the attempt made are released
/// when it is given up (unit 28: three deciders answered a failure that
/// held values of an attempt given up, and the checker crashed). An
/// `Unknown` may leave: one the attempt made is given up, never released, so
/// what reads it reads that it is gone. Implemented here for the types of
/// the state and the rules, and beside each type of a layer above, each
/// for a type that holds no value (`luminus_tidy`, `decides`), or one
/// that drops what holds a value as it leaves (`left`): a refusal leaves
/// bare.
pub trait Leaves: Sized {
    /// What of it leaves an attempt given up.
    #[must_use]
    fn left(self) -> Self {
        self
    }
}

// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for () {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for bool {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for usize {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for u32 {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for luminus_rules::terms::ConstructorNumber {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for String {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Unknown {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Message {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Code {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Budget {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for luminus_names::role_table::Role {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Member {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for &Arc<Block> {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for luminus_rules::No {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl<T: Leaves> Leaves for Option<T> {
    fn left(self) -> Self {
        self.map(Leaves::left)
    }
}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl<T: Leaves> Leaves for Vec<T> {
    fn left(self) -> Self {
        self.into_iter().map(Leaves::left).collect()
    }
}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl<A: Leaves, B: Leaves> Leaves for (A, B) {
    fn left(self) -> Self {
        (self.0.left(), self.1.left())
    }
}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl<A: Leaves, B: Leaves, C: Leaves> Leaves for (A, B, C) {
    fn left(self) -> Self {
        (self.0.left(), self.1.left(), self.2.left())
    }
}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Stop {
    fn left(self) -> Self {
        match self {
            Self::Refusal(refused) => Self::Refusal(Refused(refused.0.bare())),
            Self::Reported => Self::Reported,
            Self::Waits(on) => Self::Waits(on),
        }
    }
}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Refused {
    fn left(self) -> Self {
        Self(self.0.bare())
    }
}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Refusal {
    fn left(self) -> Self {
        self.bare()
    }
}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl Leaves for Wrong {}
// tidy(decides leaves_for): what leaves an attempt given up of the state and of the rules
impl<T: Leaves, E: Leaves> Leaves for Result<T, E> {
    fn left(self) -> Self {
        self.map(Leaves::left).map_err(Leaves::left)
    }
}

/// Runs `body` as an attempt: what it does is kept where it answers
/// `Kept`, and taken back where it answers `GivenUp`, which is all that
/// leaves it (`Leaves`). A diagnostic reported keeps it; a refusal gives
/// it up (`stopped`). The one way the checker tries something it may
/// take back; a search that holds several open across a loop takes a
/// stack of them (`attempts`).
// tidy(decides begin_attempt): the one attempt, a closure
pub fn attempt<'s, Y: CheckerLayer<'s>, T, L: Leaves>(
    check: &mut Y,
    body: impl FnOnce(&mut Y) -> Stopping<Tried<T, L>>,
) -> Stopping<Tried<T, L>> {
    let trial = begin_attempt(check);
    match body(check) {
        Ok(Tried::Kept(kept)) => {
            keep(check, trial);
            Ok(Tried::Kept(kept))
        }
        Ok(Tried::GivenUp(leaving)) => {
            give_up(check, trial);
            Ok(Tried::GivenUp(leaving.left()))
        }
        Err(stop) => Err(stopped(check, trial, stop)),
    }
}

/// A part that failed: its walk stopped at an error it said, and was
/// taken back but what it said (`failing`). Only `failing` makes one, so
/// a value of it is evidence that an error was said, as rustc's
/// `ErrorGuaranteed`: what stands for the part (`Purpose::Failed`) holds
/// it, so nothing stands for a failure that was not said.
#[derive(Clone, Copy, Debug)]
pub struct Failed(());

/// A part that failed, as the question of what rests on it reads it
/// (`unknowns.rs`, `failed_before`): the errors it said, by their places
/// among those said, and where on the log it stood.
pub(crate) struct FailedPart {
    said: std::ops::Range<usize>,
    at: crate::path_index::Point,
}

/// Walks a part that may fail (`language/errors.md`, What a run
/// reports): what it gives where it stands, or, where its walk stopped
/// at an error it said, `Failed`, with what the walk did taken back as
/// an attempt given up is but the diagnostics it said, which are said
/// again. So nothing a walk that stopped half way opened or wrote is read
/// after it, and the walk goes on past the part. A wait passes up with
/// what the walk did kept, since what waits is kept where it stopped and
/// taken up from there; a stop that said no error, as a mention of a
/// name with no type, passes up as `attempt` passes it (`stopped`). O(1)
/// to begin, and what giving up takes back.
// tidy(waits stop_waits): a wait out of a part that may fail is no failure: it passes up as it
// came, with what the walk did kept, since what waits is kept where it stopped and taken up from
// there (`language/errors.md`, What a run reports)
// tidy(decides begin_attempt): a part that may fail, a closure: given up but what it said where it
// failed
pub fn failing<'s, Y: CheckerLayer<'s>, T>(
    check: &mut Y,
    walk: impl FnOnce(&mut Y) -> Stopping<T>,
) -> Stopping<Result<T, Failed>> {
    let trial = begin_attempt(check);
    // It is given up only where the walk said an error, which refuses
    // the block (`luminus_rules`, `Check::attempt_is_a_part`).
    check.checker().rules.attempt_is_a_part();
    let before = check.checker().state.said().len();
    match walk(check) {
        Ok(walked) => {
            keep(check, trial);
            Ok(Ok(walked))
        }
        Err(Stop::Reported)
            if check.checker().state.said()[before..]
                .iter()
                .any(|said| said.code.severity() == luminus_diagnostics::Severity::Error) =>
        {
            let said = check.checker().state.said()[before..].to_vec();
            give_up(check, trial);
            let checker = check.checker();
            let at = crate::path_index::here(checker);
            let from = checker.state.said().len();
            checker.state.say_all(said);
            let said = from..checker.state.said().len();
            checker.state.logs.failed.push(FailedPart { said, at });
            Ok(Err(Failed(())))
        }
        Err(stop @ Stop::Waits(_)) => {
            keep(check, trial);
            Err(stop)
        }
        Err(stop) => Err(stopped(check, trial, stop)),
    }
}

/// Runs `body` with a stack of attempts it opens and gives up one at a
/// time, as a search that backtracks over a list of choices does, the
/// attempts of the choices taken staying open across its loop
/// (`luminus_checker_tokens`, `stages.rs`, `answer_all`). Where `body`
/// answers, every attempt still open is ended as `attempt` ends its one,
/// innermost first: kept where it answers `Kept`, given up where it
/// answers `GivenUp`, and by its stop where it stops (`stopped`). So no
/// path leaves one open. The stack is lent to `body` and never handed out:
/// nothing else makes one.
pub fn attempts<'s, Y: CheckerLayer<'s>, T, L: Leaves>(
    check: &mut Y,
    body: impl FnOnce(&mut Y, &mut Attempts<'s, <Y as CheckerLayer<'s>>::Mark>) -> Stopping<Tried<T, L>>,
) -> Stopping<Tried<T, L>> {
    let mut stack = Attempts { open: Vec::new() };
    let answered = body(check, &mut stack);
    let open = stack.open;
    match answered {
        Ok(Tried::Kept(kept)) => {
            for trial in open.into_iter().rev() {
                keep(check, trial);
            }
            Ok(Tried::Kept(kept))
        }
        Ok(Tried::GivenUp(leaving)) => {
            for trial in open.into_iter().rev() {
                give_up(check, trial);
            }
            Ok(Tried::GivenUp(leaving.left()))
        }
        Err(mut stop) => {
            for trial in open.into_iter().rev() {
                stop = stopped(check, trial, stop);
            }
            Err(stop)
        }
    }
}

/// The attempts `attempts` lends its body, the last begun on top. O(1)
/// each to begin, and what giving up takes back.
pub struct Attempts<'s, M> {
    open: Vec<Attempt<'s, M>>,
}

impl<'s, M> Attempts<'s, M> {
    /// Begins an attempt on top of those open.
    // tidy(decides begin_attempt): an attempt on the stack `attempts` lends its body, which ends
    // every one it holds
    pub fn begin<L: CheckerLayer<'s, Mark = M>>(&mut self, check: &mut L) {
        self.open.push(begin_attempt(check));
    }

    /// Gives up the attempt on top: what was done since it began is taken
    /// back. Nothing where none is open.
    pub fn give_up_last<L: CheckerLayer<'s, Mark = M>>(&mut self, check: &mut L) {
        if let Some(trial) = self.open.pop() {
            give_up(check, trial);
        }
    }
}

/// Marks the state of the check, which holds where the writer stands
/// (`Check::checkpoint`), of the unknowns and of the logs, to come back
/// to.
fn begin_attempt<'s, L: CheckerLayer<'s>>(
    check: &mut L,
) -> Attempt<'s, <L as CheckerLayer<'s>>::Mark> {
    // What was given before the attempt wakes outside it.
    crate::unknowns::told(check.checker());
    let checkpoint = check.checker().checkpoint();
    Attempt {
        check: checkpoint,
        state: CheckerLayer::mark(check),
    }
}

/// Keeps what was done since an attempt started.
fn keep<'s, L: CheckerLayer<'s>>(
    check: &mut L,
    attempt: Attempt<'s, <L as CheckerLayer<'s>>::Mark>,
) {
    // What the attempt made is an entry made inside it.
    unknowns(check.checker());
    check.checker().commit(attempt.check);
    CheckerLayer::keep(check, attempt.state);
}

/// Gives up what was done since an attempt started: the values made, the
/// unknowns solved, the comparisons woken, what was logged, and the
/// binders the writer opened since. So a rule that is a value, which a
/// driver that stopped dropped between two steps, leaves nothing open
/// past the attempt, as a statement that failed leaves nothing past
/// itself (`CheckerState::start`).
fn give_up<'s, L: CheckerLayer<'s>>(
    check: &mut L,
    attempt: Attempt<'s, <L as CheckerLayer<'s>>::Mark>,
) {
    // What the attempt made is an entry made inside it, given up with it.
    unknowns(check.checker());
    CheckerLayer::back(check, attempt.state);
    let check = check.checker();
    check.rollback(attempt.check);
    // A member reserved since and declared by no rule is gone with the
    // attempt (`TermBuilder::forget_reserved_since`), and its place.
    let members = check.writer().builder.members_made();
    check.state.places.truncate(members);
    // What the attempt read stays read, for the answer that leaves it;
    // an unknown it made is gone with it.
    let made = crate::checker::unknowns(check).made();
    check.keep_met_made_before(made);
}

/// Ends an attempt that a stop ended: one that reported its error is
/// kept, so the report stays with the definition that fails; one a rule
/// refused, which no place was blamed for yet, is given up. The stop.
// tidy(waits stop_waits): an attempt a wait ended is given up, and the wait handed on
// tidy(decides stop_refusal): an attempt a refusal ended is given up, and the stop handed on
fn stopped<'s, L: CheckerLayer<'s>>(
    check: &mut L,
    attempt: Attempt<'s, <L as CheckerLayer<'s>>::Mark>,
    stop: Stop,
) -> Stop {
    match stop {
        Stop::Reported => {
            keep(check, attempt);
            stop
        }
        Stop::Refusal(_) | Stop::Waits(_) => {
            give_up(check, attempt);
            stop.left()
        }
    }
}

/// The place of a node, and of a name.
pub fn node(node: Node) -> At {
    At::Node(node)
}

/// Where something is said or made: a part of the statement the walk
/// stands in, or a place of any statement, which keeps its own. So what
/// is kept past its statement is said where it was written.
pub trait Where: Copy {
    fn place(self, run: &CheckerState<'_>) -> Place;
}

impl Where for At {
    fn place(self, run: &CheckerState<'_>) -> Place {
        run.place(self)
    }
}

impl Where for Place {
    fn place(self, _: &CheckerState<'_>) -> Place {
        self
    }
}

pub fn name(name: Name) -> At {
    At::Text(name.text())
}

/// The message of a budget passed (LUS9002, `language/errors.md`,
/// Limits): what passed it, the budget, and how it is raised. Every
/// LUS9002 is written by this one text.
pub fn passed(what: &str, budget: Budget) -> Message {
    Message::new(
        "{what} passed the budget `{budget}` of the run; `--budget {budget}=N` raises it for the run and `#[budget(n)]` for one definition. This says nothing of the program",
    )
    .with("what", luminus_diagnostics::Value::Text(what.to_owned()))
    .with("budget", luminus_diagnostics::Value::Text(budget.name().to_owned()))
}

/// The address of a block, as `CheckerState::sees` is told it.
pub fn address(block: Option<&std::sync::Arc<luminus_rules::terms::Block>>) -> Option<usize> {
    block.map(|block| std::sync::Arc::as_ptr(block) as usize)
}

// tidy(waits escape_waits): an escape of a solution that waits is a wait
// tidy(waits stop_waits): an escape of a solution that waits is a wait
pub fn escaped(escape: Escape) -> Stop {
    match escape {
        Escape::Waits(unknown) => Stop::Waits(unknown),
        Escape::Wrong(wrong) => wrong.into(),
        // A value a proposer gives at another type than the unknown's.
        Escape::OtherType => luminus_rules::Wrong::Given(luminus_rules::Given::Type).into(),
        Escape::OutOfScope | Escape::Occurs => luminus_rules::Wrong::malformed().into(),
    }
}
