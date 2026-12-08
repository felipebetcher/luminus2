//! The checker at work over a block being written: the rules' check
//! and the parts the checker keeps over the block side by side
//! (`Checker`): the statement in work (`here.rs`), the scope
//! (`scope.rs`), what the block said (`said.rs`), the members a name, a
//! role or an instance finds (`members.rs`), the cycles of calls
//! (`termination.rs`), and the unknowns and what waits on them
//! (`unknowns.rs`), read through one door (`unknowns`).
//!
//! **Lifetimes.** The parts live for one block, and hold what lives as
//! long. What lives shorter is held apart, each with its own way to end:
//! what a part appends, which an attempt drops (`logs.rs`), and what the
//! checker reads of one statement (`here.rs`, `StatementFacts`), which a
//! statement that starts makes anew.
//!
//! **The check beside.** The `Checker` holds the rules' `Check`,
//! whose block in work is the `Writer`, and its own parts, side by side,
//! as Lean's `MetaM` holds its state over `CoreM`'s. A function of the
//! checker is given the parts it reads; a function of the rules the
//! check alone. The rules run code of the checker only inside a bracket,
//! one function of the rules given the `Checker` (`Driver`) and the code,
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
//! of the holder it is given (`holder.rs`), here each part of the checker
//! (`Checker::mark`, which names each part, each of which names each of
//! its fields and how it comes back, so a field added does not compile
//! until it says). Giving it up takes all of it back, at the cost of what
//! the attempt changed. What stays is what no answer reads past the
//! attempt as made by it: numberings (the binders, the members' places,
//! the sequences), what was read (the roles), memos of what is frozen,
//! and indices checked against what they index at every question (the
//! path index, the dependents).
//!
//! **Saying.** Every diagnostic of the block is written through one
//! door, `Said::say`: `Checker::error` and `Checker::error_found_by`
//! make one at a place of the statement in work and say it.
//!
//! **Walking elsewhere.** There is one way to walk elsewhere and come back,
//! a setting (`Surroundings`, `luminus_structures`, `setting.rs`): it enters the other scope and
//! the parts in work there, and comes back whatever the walk answers,
//! inside the bracket of the rules that moves
//! the writer and the refinement there and back: where an entry stands
//! (`where_entry_stands`, `Check::in_scope_of`) or at the top of the block
//! (`Check::at_top`).

use crate::here::StatementInWork;
use crate::members::Members;
use crate::scope::Scope;
use crate::termination::Cycles;
use luminus_rules::HoldsConverting;
use luminus_rules::TypingReads;
use std::sync::Arc;

use luminus_abstract_syntax::{Name, Node, Statement};
use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_rules::terms::{Block, Member, Unknown};
use luminus_rules::{
    Budget, Check, Differ, End, Environment, Escape, Kind, Levels, MadeAs, Refusal, Stack, Wrong,
};
use luminus_structures::Part;

use crate::holder::HoldsChecker;
use crate::scope::Standing;
use crate::unknowns::{Purpose, UnknownEntry, Unknowns};
use luminus_names::names::{At, Constructor, Names, Place, Program};
use luminus_structures::setting::{Bracket, Setting};

/// The checker at work over one block: the rules' check of the
/// block in work and the parts the checker keeps, side by side, which
/// `check_block` (`luminus_checker`, `definition.rs`) makes, walks the block with and takes
/// apart to freeze the check once the walk is done. A function of the
/// checker is given the parts it reads; a function of the rules is given
/// the check alone (`rules`), and reaches nothing of the checker by its
/// type. A bracket of the rules is given it whole (`Driver`), and gives
/// it back to the checker's code inside.
///
/// Each part is a field, none inside another, each with private fields
/// and its own mark; the mark of an attempt names every part
/// (`Checker::mark`), so a part added does not compile until it says how
/// it comes back.
///
/// Once the block's check ended, the walk is done and the checker holds
/// the check that ended in its place (`Judged`), which it reads to say
/// what the judgments where the block ends refused and writes nothing of:
/// a function that says a refusal reads the check through `Reads`, and
/// so says it of either.
pub struct Checker<'s, C = Check<'s>> {
    pub rules: C,
    /// The statement in work (`here.rs`).
    pub here: StatementInWork<'s>,
    /// The names in scope and what the walk stands under (`scope.rs`).
    pub scope: Scope<'s>,
    /// What the block said (`said.rs`).
    pub said: crate::said::Said,
    /// The members a name, a role or an instance finds (`members.rs`).
    pub members: Members<'s>,
    /// The cycles of calls of the block (`termination.rs`).
    pub cycles: Cycles,
    /// Read through `unknowns`, the one door to it.
    unknowns: Unknowns,
    /// The locals of the scope by the locals their types name
    /// (`dependents.rs`), an index this crate alone reads.
    pub(crate) dependents: crate::dependents::Dependents,
    /// Where the search stands on the paths (`path_index.rs`,
    /// `StandingAt`), a setting the index alone reads.
    pub(crate) standing_at: Option<u32>,
    /// The local a path gives while its close runs (`path_index.rs`,
    /// `Giving`), a setting.
    pub(crate) giving: Option<luminus_rules::Local>,
}

/// Where each part stood as an attempt began (`Checker::mark`).
pub struct Mark<'s> {
    here: crate::here::Mark<'s>,
    scope: crate::scope::Mark,
    said: crate::said::Mark,
    members: crate::members::Mark,
    unknowns: crate::unknowns::Mark,
}

impl<'s> Checker<'s> {
    /// The checker over a block of the file whose statements are
    /// `statements`, standing in `statement`, the block's first, with the
    /// rules' check `rules`.
    pub fn new(
        rules: Check<'s>,
        (statements, statement): (&'s [Statement<'s>], Statement<'s>),
        (names, program): (&'s Names, &'s Program),
        (admissions, errors_said): (&'s mut luminus_rules::Admissions, luminus_rules::ErrorsSaid),
        decided: &'static [luminus_names::role_table::Role],
    ) -> Self {
        Self {
            rules,
            here: crate::here::StatementInWork::new(statements, statement),
            scope: crate::scope::Scope::default(),
            said: crate::said::Said::new(errors_said),
            members: crate::members::Members::new((names, program), admissions, decided),
            cycles: crate::termination::Cycles::default(),
            unknowns: Unknowns::default(),
            dependents: crate::dependents::Dependents::default(),
            standing_at: None,
            giving: None,
        }
    }

    /// Marks every part as an attempt begins. Each part is named, with
    /// how it comes back (the module's header, Giving up). O(the fields).
    fn mark(&mut self) -> Mark<'s> {
        let Self {
            // Marked by the rules' own bracket.
            rules: _,
            here,
            scope,
            said,
            members,
            unknowns,
            // Written where the statements of the block end, which no
            // attempt spans, and where a member written inside a part
            // ends, which only giving that part up takes back, and that
            // refuses the block (`luminus_rules`, `Check::member_ends`).
            cycles: _,
            // An index checked against what it indexes at every question.
            dependents: _,
            // Settings, put back by whoever set them.
            standing_at: _,
            giving: _,
        } = self;
        Mark {
            here: here.mark(),
            scope: scope.mark(),
            said: said.mark(),
            members: members.mark(),
            unknowns: unknowns.mark(),
        }
    }

    /// Keeps what was changed since the mark.
    fn keep(&mut self, mark: Mark<'s>) {
        self.here.keep(mark.here);
        self.scope.keep(mark.scope);
        self.said.keep(mark.said);
        self.members.keep(mark.members);
        self.unknowns.keep(mark.unknowns);
    }

    /// Takes back what was changed since the mark, each part as its
    /// mark says. O(what was changed since).
    fn back(&mut self, mark: Mark<'s>) {
        self.unknowns.give_up(mark.unknowns);
        self.said.back(mark.said);
        self.members.back(mark.members);
        self.scope.back(mark.scope);
        self.here.back(mark.here);
    }
}

impl<'s, C> Checker<'s, C> {
    /// The same parts over the check `rules` makes of this one's: the
    /// check that ended in place of the one at work (`Judged`).
    pub fn with_rules<D>(self, rules: impl FnOnce(C) -> D) -> Checker<'s, D> {
        let Self {
            rules: check,
            here,
            scope,
            said,
            members,
            cycles,
            unknowns,
            dependents,
            standing_at,
            giving,
        } = self;
        Checker {
            rules: rules(check),
            here,
            scope,
            said,
            members,
            cycles,
            unknowns,
            dependents,
            standing_at,
            giving,
        }
    }

    /// The rules' check, and what the parts leave where the block ends.
    pub fn into_ended(self) -> (C, crate::members::Ended<'s>) {
        let ended = self.members.into_ended(self.said.into_ended());
        (self.rules, ended)
    }
}

/// The checker lends the rules its check around code of its own
/// (`Driver`): the code is given the check and the state both.
///
/// An attempt marks the state with the check (`attempt`). What was given
/// before it wakes outside it, so the rules' queues are taken before the
/// rules are marked (`told`); what the attempt made is an entry made
/// inside it, so the state takes it before the attempt ends (`unknowns`).
/// Giving up takes back the values made, the unknowns solved, the
/// comparisons woken, what was logged, and the binders the writer opened
/// since: a rule that is a value, which a driver that stopped dropped
/// between two steps, leaves nothing open past the attempt, as a
/// statement that failed leaves nothing past itself (`start`).
impl<'s> luminus_rules::Driver<'s> for Checker<'s> {
    type Mark = Mark<'s>;

    fn before_attempt(&mut self) {
        crate::unknowns::told(self);
    }

    fn attempt_marks(&mut self) -> Mark<'s> {
        self.mark()
    }

    fn attempt_ends(&mut self) {
        unknowns(self);
    }

    fn attempt_kept(&mut self, mark: Mark<'s>) {
        self.keep(mark);
    }

    fn attempt_given_up(&mut self, mark: Mark<'s>) {
        self.back(mark);
    }

    /// A member reserved since and declared by no rule is gone with the
    /// attempt (`TermBuilder::forget_reserved_since`), and its place.
    /// What the attempt read stays read, for the answer that leaves it;
    /// an unknown it made is gone with it.
    fn after_given_up(&mut self) {
        let members = self.rules.writer().builder.members_made();
        self.members.forget_places_since(members);
        let made = unknowns(self).made();
        self.rules.converting().keep_met_made_before(made);
    }
}

/// The checker lends the view of typing of the check it holds.
impl<'s> luminus_rules::HoldsTyping<'s> for Checker<'s> {
    #[inline]
    fn typing(&mut self) -> luminus_rules::Typing<'_, 's> {
        self.rules.typing()
    }
}

/// The checker holds no part in work of its own.
impl<'s> crate::holder::HoldsChecker<'s> for Checker<'s> {
    type Aside = ();

    fn set_aside(&mut self, _: Parts) {}

    fn bring_back(&mut self, (): ()) {}

    fn checker(&mut self) -> &mut Checker<'s> {
        self
    }
}

/// The checker is a crate of the rules': its stack is the check's.
impl<'s> luminus_rules::Layer<'s> for Checker<'s> {
    fn steps(&mut self) -> luminus_rules::Steps<'_, 's> {
        luminus_rules::Layer::steps(&mut self.rules)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        luminus_rules::Layer::walk_stack(&mut self.rules)
    }
}

/// Logs `event` of the form at `node`, where the tuning reads the
/// events, and says a fault where the text orders an event logged before
/// it of the same form after it (`events.rs`).
pub fn happened(check: &mut Checker<'_>, node: Node, event: crate::events::Event) {
    if check.rules.limits().tuning.events == luminus_rules::Events::Unread {
        return;
    }
    let log = &mut unknowns(check).events;
    let Some(text) = crate::events::logged(log, node, event) else {
        return;
    };
    let place = check.here.place(luminus_names::names::At::Node(node));
    check.said.say(luminus_diagnostics::Diagnostic::new(
        luminus_diagnostics::Code::CompilerFault,
        place,
        luminus_diagnostics::Message::new(
            "the walk read this out of the order of the text ({text}): a fault of the compiler",
        )
        .with("text", luminus_diagnostics::Value::Text(text.to_owned())),
    ));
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
    for made in check.rules.take_made() {
        let environment = check.rules.writer().environment_now();
        let standing = standing_place(check);
        let (in_statement, place, computed) = match made.as_ {
            MadeAs::Beside { scope, .. } => {
                let entry = check.unknowns.entry(scope);
                (entry.in_statement, entry.place, entry.computed)
            }
            MadeAs::Here | MadeAs::Raised | MadeAs::Kind => {
                let place = Place::of_spot(made.spot).unwrap_or(standing);
                (
                    check.scope.standing(environment).in_statement(),
                    place,
                    false,
                )
            }
        };
        let role = match made.as_ {
            MadeAs::Beside { stands_for, .. } => check.unknowns.entry(stands_for).role.clone(),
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
        check.unknowns.push(entry, made.as_ == MadeAs::Here);
    }
    &mut check.unknowns
}

/// Where the walk last said it stands, which the rules keep
/// (`Check::standing_spot`): the root of the statement in work where it
/// said nothing yet.
pub fn standing_place<'s, C: luminus_rules::Reads<'s>>(check: &Checker<'s, C>) -> Place {
    Place::of_spot(check.rules.standing_spot())
        .unwrap_or_else(|| check.here.place(At::Node(check.here.statement().root())))
}

/// A step that waits or waited, read beside the check: a step holds no
/// entry, so the entries the rules made need not be taken first.
pub fn step<'c, 's>(check: &'c Checker<'s>, kept: u32) -> &'c crate::unknowns::Waiting {
    check.unknowns.step(kept)
}

/// Starts a statement with nothing in scope and nothing waiting: what
/// the rules made before is an entry of the statement before.
pub fn start<'s>(check: &mut Checker<'s>, statement: Statement<'s>, index: u32) {
    unknowns(check);
    // The binders a failed statement left open are given up.
    check.rules.statement_starts();
    check.here.start(statement, index);
    check.scope.start();
    check.unknowns.start();
}

/// Where an unknown stands: the scope of its entry, which is the
/// rules' (`Check::entry_environment`), named by the innermost binder
/// of it the walk entered, and where it was made in its statement.
/// O(the frames walked to that binder).
pub fn standing_of(check: &mut Checker<'_>, unknown: Unknown) -> Standing {
    let in_statement = unknowns(check).entry(unknown).in_statement;
    let environment = check
        .rules
        .entry_environment(unknown)
        .unwrap_or(Environment::EMPTY);
    let depth = check
        .rules
        .scope_depth(unknown)
        .unwrap_or(luminus_rules::terms::Depth::OUTERMOST);
    let scope = depth.binders().rev().find_map(|level| {
        let local = check.rules.scope_local(unknown, level)?;
        check.scope.locals().get(&local).copied()
    });
    in_statement.standing(scope, environment)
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
/// each crate, `context.rs`) are its own or set aside. A walk taken up
/// elsewhere and a member written at the top of a block go there by
/// this setting alone (`luminus_structures`, `setting.rs`), which brings all of it back. It
/// moves what the checker holds of where it stands; the writer and the
/// refinement in force are the rules' to move, inside one of their
/// brackets around it: where an entry stands (`Check::in_scope_of`) or
/// at the top (`Check::at_top`). O(the binders between the two scopes)
/// to put and to put back. It is of the source `'s` of the crate it is
/// put in, since what it sets aside is that crate's (`HoldsChecker::Aside`).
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

impl<'s, L: HoldsChecker<'s>> Setting<L> for Surroundings<'s> {
    /// Where the walk stood, and its parts in work as they were.
    type Before = (Standing, L::Aside);

    fn put(self, check: &mut L, _: Bracket) -> Self::Before {
        let checker = check.checker();
        let from = checker
            .scope
            .standing(checker.rules.writer().environment_now());
        checker.scope.stand(self.standing);
        (from, check.set_aside(self.parts))
    }

    fn put_back((from, parts): Self::Before, check: &mut L, _: Bracket) {
        check.bring_back(parts);
        check.checker().scope.stand(from);
    }
}

/// Walks where an entry stands, and comes back: the writer, the
/// refinement and the scope of the entry (`Check::in_scope_of`), and
/// what the checker holds of where it stood (`Surroundings`), the parts
/// in work as `parts` says.
pub fn where_entry_stands<'s, L: HoldsChecker<'s>, T>(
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
/// "no", "apart" or "in doubt" without naming it. A place that goes on
/// past a wait says why by the way it reads it (`waited.rs`, `Waited`):
/// it keeps the work where it stopped, passes the wait up, answers for a
/// reason no solution changes or at a boundary the text names, or answers
/// now, each such place listed in `luminus_tidy`, `waits`. A refusal that
/// answers "no" is read by `Reading::decided`, which passes a wait up.
/// This is Lean 4's `Exception.postpone`, which `elabTermEnsuringType`
/// catches only where `catchExPostpone` lets it make a synthetic
/// metavariable and which
/// `observing` rethrows after restoring the state
/// (`src/Lean/Elab/Term/TermElabM.lean`, `elabUsingElabFnsAux`), and
/// Agda's `patternViolation`, a `PatternErr` carrying its `Blocker` that
/// only `catchConstraint` turns into a constraint
/// (`Agda/TypeChecking/Monad/Constraints.hs`). Agda's `Blocked` holds its
/// value beside the blocker and is read past it only by `ignoreBlocking`,
/// named; a wait here holds no value, since what a step did before it met
/// the unknown is kept by the place that catches it or taken back.
///
/// What a wait waits on is one type at every crate: the unknown, as the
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
/// (`Stop`), and what a `Refused` holds has no wait to hold. Made only in
/// this crate: from the rules' `Refusal`, its wait apart (`waited.rs`),
/// and from a `Wrong`.
#[derive(Clone, Copy, Debug)]
pub struct Refused(pub(crate) Rejection);

/// What a rule refused, as the rules' `Refusal` says it, its wait apart:
/// what is wrong, and the two types of a mismatch where the rule gave
/// them.
#[derive(Clone, Copy, Debug)]
pub enum Rejection {
    Wrong(Wrong),
    Differs(Wrong, Differ),
}

impl Rejection {
    /// The same refusal with the two types of a mismatch dropped: what
    /// leaves an attempt given up, whose values are released
    /// (`Refusal::bare`).
    fn bare(self) -> Self {
        match self {
            Self::Differs(wrong, _) => Self::Wrong(wrong),
            rejection @ Self::Wrong(_) => rejection,
        }
    }
}

impl Refused {
    /// What the rule refused, which says what is wrong.
    pub fn refusal(self) -> Rejection {
        self.0
    }

    /// Whether it is a bound passed (`Wrong::Bound`), which is no answer.
    pub fn is_bound(&self) -> bool {
        matches!(
            self.0,
            Rejection::Wrong(Wrong::Bound(_)) | Rejection::Differs(Wrong::Bound(_), _)
        )
    }

    /// What is wrong, the two types of a mismatch dropped.
    pub fn wrong(self) -> Wrong {
        match self.0 {
            Rejection::Wrong(wrong) | Rejection::Differs(wrong, _) => wrong,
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
        self.into()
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

/// A writing that escaped, as the rules answer it (`Refusal: From<Escape>`),
/// a wait among them.
impl From<Escape> for Stop {
    fn from(escape: Escape) -> Self {
        Refusal::from(escape).into()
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
        Self(Rejection::Wrong(wrong))
    }
}

impl From<Wrong> for Stop {
    fn from(wrong: Wrong) -> Self {
        Self::Refusal(wrong.into())
    }
}

/// What evaluation refuses, as the rules refuse it: a value read where no
/// unknown reaches is one (`Value::as_it_stands_or_fault`).
impl From<luminus_rules::EvaluationWrong> for Stop {
    fn from(wrong: luminus_rules::EvaluationWrong) -> Self {
        let wrong: Wrong = wrong.into();
        Self::Refusal(wrong.into())
    }
}

pub type Stopping<T> = Result<T, Stop>;

/// A comparison kept to the end of the block: it waited on the value of
/// a binding decided there (`luminus_checker_asking`, `Asking::compared_late`).
pub struct LateComparison {
    pub owed: luminus_rules::Owed,
    pub place: Place,
}

/// What is said at a place of the statement in work, which two parts
/// make: the place, of the statement in work, and the saying.
impl<C> Checker<'_, C> {
    /// Says an error of `code` at `at` (`Said::say`), and stops what
    /// found it.
    pub fn error(&mut self, code: Code, at: impl Where, message: Message) -> Stop {
        let place = at.place(&self.here);
        self.said.say(Diagnostic::new(code, place, message));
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
        let place = at.place(&self.here);
        self.said
            .say(Diagnostic::new(code, place, message).found_by(section));
        Stop::Reported
    }
}

impl<C> Checker<'_, C> {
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
        let program: &Program = self.members.program();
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
}

/// `self` names the member for the extent of a walk (`luminus_structures`, `setting.rs`):
/// what the walk stands under is the version of it that names the
/// member, and the version that stood before is put back after.
pub struct SelfValue(pub Option<Member>);

impl<'s, L: HoldsChecker<'s>> Setting<L> for SelfValue {
    /// The version that stood.
    type Before = u32;

    fn put(self, check: &mut L, _: Bracket) -> u32 {
        let scope = &mut check.checker().scope;
        let before = scope.version();
        scope.name_self_value(self.0);
        before
    }

    fn put_back(before: u32, check: &mut L, _: Bracket) {
        check.checker().scope.put_version(before);
    }
}

/// The names a block binds to modules, bound from their statements to
/// the end of the block (`luminus_structures`, `setting.rs`): the version of what the walk
/// stands under that stood as the block began is put back after it.
pub struct NamesOfBlock;

impl<'s, L: HoldsChecker<'s>> Setting<L> for NamesOfBlock {
    /// The version that stood.
    type Before = u32;

    fn put(self, check: &mut L, _: Bracket) -> u32 {
        check.checker().scope.version()
    }

    fn put_back(before: u32, check: &mut L, _: Bracket) {
        check.checker().scope.put_version(before);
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

impl<'s, L: HoldsChecker<'s>> Setting<L> for StatementApart<'s> {
    type Before = (
        L::Aside,
        (Statement<'s>, crate::here::StatementFacts<'s>),
        u32,
    );

    fn put(self, check: &mut L, _: Bracket) -> Self::Before {
        let parts = check.set_aside(Parts::Apart);
        let checker = check.checker();
        let stood = checker.here.apart(self.0);
        let surrounding = checker.scope.with_no_selves();
        (parts, stood, surrounding)
    }

    fn put_back((parts, stood, surrounding): Self::Before, check: &mut L, _: Bracket) {
        let checker = check.checker();
        checker.here.put_back(stood);
        checker.scope.put_version(surrounding);
        check.bring_back(parts);
    }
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
/// the state and the rules, and beside each type of a crate above, each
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
    // tidy(waits stop_waits): what leaves an attempt given up: a wait passes up as it is
    fn left(self) -> Self {
        match self {
            Stop::Refusal(refused) => Stop::Refusal(Refused(refused.0.bare())),
            Stop::Reported => Stop::Reported,
            Stop::Waits(on) => Stop::Waits(on),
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
/// take back, a bracket of the rules (`luminus_rules::attempt`); a search
/// that holds several open across a loop takes a stack of them
/// (`attempts`).
// tidy(decides opens_attempt): the one attempt, a closure
pub fn attempt<'s, Y: HoldsChecker<'s>, T, L: Leaves>(
    check: &mut Y,
    body: impl FnOnce(&mut Y) -> Stopping<Tried<T, L>>,
) -> Stopping<Tried<T, L>> {
    let answered = luminus_rules::attempt(check, Kind::Trial, |check| {
        let answered = body(check);
        (tried_ends(&answered), answered)
    });
    leaves(answered)
}

/// A part that failed: its walk stopped at an error it said, and was
/// taken back but what it said (`failing`). Only `failing` makes one, so
/// a value of it is evidence that an error was said, as rustc's
/// `ErrorGuaranteed`: what stands for the part (`Purpose::Failed`) holds
/// it, so nothing stands for a failure that was not said.
#[derive(Clone, Copy, Debug)]
pub struct Failed(());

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
// tidy(decides opens_attempt): a part that may fail, a closure: given up but what it said where it
// failed
pub fn failing<'s, Y: HoldsChecker<'s>, T>(
    check: &mut Y,
    walk: impl FnOnce(&mut Y) -> Stopping<T>,
) -> Stopping<Result<T, Failed>> {
    // It is given up only where the walk said an error, which refuses
    // the block (`luminus_rules`, `Kind::Part`).
    let walked = luminus_rules::attempt(check, Kind::Part, |check| {
        let before = check.checker().said.said().len();
        match walk(check) {
            Ok(walked) => (End::Keep, Ok(Ok(walked))),
            Err(Stop::Reported)
                if check.checker().said.said()[before..]
                    .iter()
                    .any(|said| said.code.severity() == luminus_diagnostics::Severity::Error) =>
            {
                let said = check.checker().said.said()[before..].to_vec();
                (End::GiveUp(Levels::Back), Ok(Err(said)))
            }
            Err(stop @ Stop::Waits(_)) => (End::Keep, Err(stop)),
            Err(stop) => (stop_ends(&stop), Err(stop)),
        }
    });
    match walked {
        Ok(Ok(walked)) => Ok(Ok(walked)),
        Ok(Err(said)) => {
            let checker = check.checker();
            let at = crate::path_index::here(checker);
            let from = checker.said.said().len();
            checker.said.say_all(said);
            checker.said.failed(from, at);
            Ok(Err(Failed(())))
        }
        Err(stop @ Stop::Waits(_)) => Err(stop),
        Err(stop) => Err(stop_leaves(stop)),
    }
}

/// Runs `body` with a stack of attempts it opens and gives up one at a
/// time, as a search that backtracks over a list of choices does, the
/// attempts of the choices taken staying open across its loop
/// (`luminus_checker_tokens`, `stages.rs`, `answer_all`). Where `body`
/// answers, every attempt still open is ended as `attempt` ends its one,
/// innermost first: kept where it answers `Kept`, given up where it
/// answers `GivenUp`, and by its stop where it stops (`stopped`). So no
/// path leaves one open. The stack holds the crate and is lent to `body`
/// alone (`luminus_rules::attempts`).
// tidy(decides opens_attempt): a stack of attempts, each a choice of a search, which `attempts`
// ends on every path
pub fn attempts<'s, Y: HoldsChecker<'s>, T, L: Leaves>(
    check: &mut Y,
    body: impl FnOnce(&mut Stack<'_, 's, Y>) -> Stopping<Tried<T, L>>,
) -> Stopping<Tried<T, L>> {
    let answered = luminus_rules::attempts(check, |stack| {
        let answered = body(stack);
        (tried_ends(&answered), answered)
    });
    leaves(answered)
}

/// How an attempt that answered ends: kept where it answers `Kept` or a
/// stop that reported its error, so the report stays with the
/// definition that fails; given up otherwise (`stopped`).
fn tried_ends<T, L>(answered: &Stopping<Tried<T, L>>) -> End {
    match answered {
        Ok(Tried::Kept(_)) => End::Keep,
        Ok(Tried::GivenUp(_)) => End::GiveUp(Levels::Back),
        Err(stop) => stop_ends(stop),
    }
}

/// What leaves an attempt once it ended (`Leaves`): what an attempt
/// given up answers is bare of what it took back.
fn leaves<T, L: Leaves>(answered: Stopping<Tried<T, L>>) -> Stopping<Tried<T, L>> {
    match answered {
        Ok(Tried::Kept(kept)) => Ok(Tried::Kept(kept)),
        Ok(Tried::GivenUp(leaving)) => Ok(Tried::GivenUp(leaving.left())),
        Err(stop) => Err(stop_leaves(stop)),
    }
}

/// How an attempt that a stop ended ends, the stopped attempt: one that
/// reported its error is kept, so the report stays with the definition
/// that fails; one a rule refused, which no place was blamed for yet, or
/// one that waits, is given up.
// tidy(waits stop_waits): an attempt a wait ended is given up, and the wait handed on
// tidy(decides stop_refusal): an attempt a refusal ended is given up, and the stop handed on
fn stop_ends(stop: &Stop) -> End {
    match stop {
        Stop::Reported => End::Keep,
        Stop::Refusal(_) | Stop::Waits(_) => End::GiveUp(Levels::Back),
    }
}

/// The stop that leaves a stopped attempt: bare of what it took back
/// where it was given up (`stop_ends`).
fn stop_leaves(stop: Stop) -> Stop {
    match stop_ends(&stop) {
        End::Keep => stop,
        End::GiveUp(_) => stop.left(),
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
    fn place(self, here: &StatementInWork<'_>) -> Place;
}

impl Where for At {
    fn place(self, here: &StatementInWork<'_>) -> Place {
        here.place(self)
    }
}

impl Where for Place {
    fn place(self, _: &StatementInWork<'_>) -> Place {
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

/// The address of a block, none for the block in work.
pub fn address(block: Option<&std::sync::Arc<luminus_rules::terms::Block>>) -> Option<usize> {
    block.map(|block| std::sync::Arc::as_ptr(block) as usize)
}

luminus_structures::field_setting!(
    /// The definition in work ends (`luminus_checker`, `ends.rs`,
    /// `finish`), for the extent of a walk (`luminus_structures`, `setting.rs`): what is still
    /// open there is open for good, so a rule that refuses for an unknown
    /// says it cannot be inferred (`luminus_checker_report`, `blame.rs`),
    /// and not past it.
    pub Finishing(bool) for ['s, L: HoldsChecker<'s>] L,
    |check| check.checker().here.finishing()
);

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
    /// it wrote (`luminus_checker_goals`, `view.rs`, `Failing`).
    pub CheckAsked(Option<(Place, &'static str)>) for ['s, L: HoldsChecker<'s>] L,
    |check| check.checker().here.check_asked()
);
