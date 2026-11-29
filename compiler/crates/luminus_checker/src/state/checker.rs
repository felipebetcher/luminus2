//! The checker at work over a block being written: the rules' check
//! and the checker's own state side by side, the scope, the unknowns and what
//! waits on them.
//!
//! **Lifetimes.** `CheckerState` lives for one block, and holds what lives
//! as long: the scope, what the block read and what it gives. What lives shorter is held apart, each
//! with its own way to end: the unknowns and their trail (`state/unknowns.rs`),
//! what the block appends, which an attempt drops (`state/logs.rs`), the parts
//! in work, which nest (`state/context.rs`), and what lives for one statement
//! (`OfStatement`), which `start` makes anew.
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
//! it stood in (`walk/steps.rs`), which may have closed. `move_to` leaves the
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
//! the solution alone (`asking/unify.rs`, `quote.rs`).
//!
//! **Giving up.** An attempt marks the rules' checkpoint and every field
//! of the state (`CheckerState::mark`, which names each field and how it
//! comes back, so a field added does not compile until it says): the
//! unknowns (`state/unknowns.rs`), the logs (`state/logs.rs`), the frames
//! (`state/context.rs`), the meetings and the heads of loops, each table
//! changed in place by its trail (`luminus_structures`, `Trail`), each
//! list that only grows by its length and each value a part sets by what
//! it was. Giving it up takes all of it back, at the cost of what the
//! attempt changed. What stays is what no answer reads past the attempt
//! as made by it: numberings (the binders, the members' places, the
//! sequences, the statements made), what was read (the roles), memos of
//! what is frozen, and indices checked against what they index at every
//! question (the path index, the dependents).
//!
//! **Walking elsewhere.** There is one way to walk elsewhere and come back
//! (`elsewhere`): it enters the other scope and the parts in work there,
//! whatever the walk answers, inside the bracket of the rules that moves
//! the writer and the refinement there and back: where an entry stands
//! (`where_entry_stands`, `Check::in_scope_of`) or at the top of the block
//! (`Check::at_top`).

use std::sync::Arc;

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_rules::terms::{Block, Class, Member, Unknown};
use luminus_rules::{
    Budget, Check, Checkpoint, Environment, Escape, Expected, Local, MadeAs, Refusal, Typed, Value,
    Wrong,
};
use luminus_structures::{Map, PersistentMap, Trail, TrailMark, TrailedMap};
use luminus_syntax::{Node, Statement, Token};

use crate::state::context::Context;
use crate::state::logs::Logs;
use crate::state::unknowns::{Purpose, UnknownEntry, Unknowns};
use luminus_names::names::{At, Constructor, Failure, Module, Names, Place, Program, Stands};

/// The checker at work over one block: the rules' check of the
/// block in work and the checker's own state, side by side, which
/// `check_block` (`walk/definition.rs`) makes, walks the block with and takes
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
pub(crate) struct Checker<'s, C = Check<'s>> {
    pub(crate) rules: C,
    pub(crate) state: CheckerState<'s>,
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
    fn check(&mut self) -> &mut luminus_rules::Typing<'s> {
        &mut self.rules
    }
}

impl<'s> Checker<'s> {
    /// The value of a part the checker computes, walked for its value
    /// alone (`Check::computed`): the part is given up once its value is
    /// read, so no record of its walk is left for no rule to place,
    /// wherever it is asked.
    pub(crate) fn computed_value<E: From<luminus_rules::Wrong>>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed, E>,
    ) -> Result<Value, E> {
        let typed = luminus_rules::Typing::computed(self, walk)?;
        let value = self.rules.value(&typed);
        self.rules.given_up(typed);
        Ok(value?)
    }

    /// The head of a goal, read a step at a time (`Check::goal_reading`):
    /// each value met on the way is shown to `stop`, which says what it is
    /// where the reading stops there, and a function type it does not
    /// stop at is given to `open`, which gives its result or leaves it as
    /// the result. O(the steps to the head and the binders opened).
    ///
    /// # Errors
    ///
    /// What `open` and `stop` refuse, and the bound of the check.
    pub(crate) fn goal_head<T, E: From<Wrong>>(
        &mut self,
        goal: Value,
        open: &mut luminus_rules::Opens<'_, Self, E>,
        stop: &mut luminus_rules::Stops<'_, Self, T, E>,
    ) -> Result<luminus_rules::GoalHead<T>, E> {
        use luminus_rules::{GoalHead, GoalRead};
        let mut reading = self.rules.goal_reading(goal);
        loop {
            match self.rules.goal_read(&mut reading)? {
                GoalRead::Waits(unknown) => return Ok(GoalHead::Waits(unknown)),
                GoalRead::Result(result) => return Ok(GoalHead::Result(result)),
                GoalRead::Meets(forced) => {
                    if let Some(said) = stop(self, forced)? {
                        return Ok(GoalHead::Stopped(said, forced));
                    }
                }
                GoalRead::FunctionType(function) => match open(self, function)? {
                    Some(opened) => reading.goes_on(opened),
                    None => return Ok(GoalHead::Result(reading.result())),
                },
            }
        }
    }

    /// One level of a walk that nests once for each level of what it
    /// reads, run on the stack the walks of the check grow
    /// (`Check::stack`), so one bound holds over the walk of a finished terms and
    /// the checker's: `Limits::stack`.
    ///
    /// # Errors
    ///
    /// `Bound` where the stack may grow no more, and what `inside`
    /// refuses.
    pub(crate) fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        luminus_structures::deeper(self, |checker| checker.rules.stack(), inside)
            .unwrap_or_else(|| Err(Wrong::Bound(Budget::Stack).into()))
    }
}

/// The checker's table of unknowns, and the one door to it: it first
/// makes the entry of each unknown the rules made since
/// (`Check::take_made`), at its number, so no reader reads the table
/// short of what the rules made. An entry made in the scope of another
/// is of the other's statement and place; any other is of where the walk
/// stands, at the place the rules say. O(1) beside the entries made.
pub(crate) fn unknowns<'c, 's, C: luminus_rules::Reads<'s>>(
    check: &'c mut Checker<'s, C>,
) -> &'c mut Unknowns<'s> {
    for made in check.take_made() {
        let environment = check.writer().environment_now();
        let standing = standing_place(check);
        let run = &mut check.state;
        let (in_statement, place, computed) = match made.as_ {
            MadeAs::Beside(other) => {
                let entry = run.unknowns.entry(other);
                (entry.in_statement, entry.place, entry.computed)
            }
            MadeAs::Here | MadeAs::Raised | MadeAs::Kind => {
                let place = Place::of_spot(made.spot).unwrap_or(standing);
                (run.standing(environment).in_statement(), place, false)
            }
        };
        let role = match made.as_ {
            MadeAs::Kind => Purpose::Kind,
            MadeAs::Here | MadeAs::Beside(_) | MadeAs::Raised => Purpose::Made,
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
pub(crate) fn standing_place<'s, C: luminus_rules::Reads<'s>>(check: &Checker<'s, C>) -> Place {
    Place::of_spot(check.rules.standing_spot())
        .unwrap_or_else(|| check.state.place(At::Node(check.state.statement.root())))
}

/// A step that waits or waited, read beside the check: a step holds no
/// entry, so the entries the rules made need not be taken first.
pub(crate) fn step<'c, 's>(
    check: &'c Checker<'s>,
    kept: u32,
) -> &'c crate::state::unknowns::Waiting<'s> {
    check.state.unknowns.step(kept)
}

/// Starts a statement with nothing in scope and nothing waiting: what
/// the rules made before is an entry of the statement before.
pub(crate) fn start<'s>(check: &mut Checker<'s>, statement: Statement<'s>, index: u32) {
    unknowns(check);
    // The binders a failed statement left open are given up.
    check.rules.statement_starts();
    check.state.start(statement, index);
}

/// Where an unknown stands: the scope of its entry, which is the
/// rules' (`Check::entry_environment`), named by the innermost binder
/// of it the walk entered, and where it was made in its statement.
/// O(the frames walked to that binder).
pub(crate) fn standing_of(check: &mut Checker<'_>, unknown: Unknown) -> Standing {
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
        self_value: in_statement.self_value,
        self_type: in_statement.self_type,
        aliases: in_statement.aliases,
    }
}

/// Where a thing stood: the innermost binder of its scope, the
/// environment of the next node there, what `self` and `Self` named and
/// the names bound to modules. Each unknown holds the one it was made
/// in, and a stage that reads a scope for it stands there
/// (`asking/unify.rs`, `in_own_scope`); a walk kept to be taken up and a call
/// of a join point with a fuel stand where their unknown does. 32
/// bytes.
#[derive(Clone, Copy)]
pub(crate) struct Standing {
    pub(crate) scope: Option<u32>,
    pub(crate) environment: Environment,
    pub(crate) self_value: Option<Member>,
    pub(crate) self_type: Option<Member>,
    pub(crate) aliases: u32,
}

impl Standing {
    /// Where it stood in its statement, its scope aside.
    pub(crate) fn in_statement(self) -> InStatement {
        InStatement {
            self_value: self.self_value,
            self_type: self.self_type,
            aliases: self.aliases,
        }
    }
}

/// Where a thing stood in its statement, besides its scope: what `self`
/// and `Self` named and the names bound to modules.
#[derive(Clone, Copy)]
pub(crate) struct InStatement {
    pub(crate) self_value: Option<Member>,
    pub(crate) self_type: Option<Member>,
    pub(crate) aliases: u32,
}

/// The binder at a position of the scope of the walk, whose positions
/// are the binders the writer opened, the outermost first.
pub(crate) fn level_at(position: usize) -> luminus_rules::terms::BinderLevel {
    luminus_rules::terms::Depth::OUTERMOST
        .deeper(position as u32)
        .next_binder()
}

/// The binder the next entry of the scope of the walk stands for.
pub(crate) fn next_level<T>(scope: &[T]) -> luminus_rules::terms::BinderLevel {
    level_at(scope.len())
}

/// The position of a binder in the scope of the walk; none past it.
pub(crate) fn position_of<T>(
    scope: &[T],
    level: luminus_rules::terms::BinderLevel,
) -> Option<usize> {
    level
        .position_in(luminus_rules::terms::Depth::OUTERMOST, scope.len() as u32)
        .map(|position| position as usize)
}

/// Where a walk stands, besides the binders of its scope: where it
/// stood, and whether the parts in work around it (the frames of the
/// context, `state/context.rs`) are its own or set aside. A walk taken up
/// elsewhere and a member written at the top of a block go there through
/// `elsewhere` alone, which brings all of it back on every path. The
/// writer and the refinement in force are the rules' to move, inside
/// one of their brackets: where an entry stands (`Check::in_scope_of`)
/// or at the top (`Check::at_top`).
pub(crate) struct Surroundings {
    pub(crate) standing: Standing,
    pub(crate) parts: Parts,
}

/// Whether the parts in work stand where a walk goes elsewhere.
pub(crate) enum Parts {
    /// They are the walk's as they are.
    Kept,
    /// None is in work there: they are set aside and brought back.
    Apart,
}

/// Walks in `to` and comes back where the walk was, whatever the walk
/// answers. It moves what the checker holds of where it stands; it is
/// run inside the bracket of the rules that moves the writer there
/// (`Surroundings`). O(the binders between the two scopes).
pub(crate) fn elsewhere<'s, T>(
    check: &mut Checker<'s>,
    to: Surroundings,
    walk: impl FnOnce(&mut Checker<'s>) -> T,
) -> T {
    let (run, writer) = (&mut check.state, &check.rules);
    let from = (
        run.standing(writer.writer().environment_now()),
        run.of_statement.result_parameters.take(),
    );
    let standing = to.standing;
    run.move_to(standing.scope);
    (run.of_statement.self_value, run.of_statement.self_type) =
        (standing.self_value, standing.self_type);
    run.aliases = standing.aliases;
    let parts = match to.parts {
        Parts::Kept => None,
        Parts::Apart => Some(std::mem::take(&mut run.context)),
    };
    let answer = walk(check);
    let run = &mut check.state;
    if let Some(context) = parts {
        run.context = context;
    }
    run.move_to(from.0.scope);
    (run.of_statement.self_value, run.of_statement.self_type) =
        (from.0.self_value, from.0.self_type);
    run.aliases = from.0.aliases;
    run.of_statement.result_parameters = from.1;
    answer
}

/// Walks where an entry stands, and comes back: the writer, the
/// refinement and the scope of the entry (`Check::in_scope_of`), and
/// what the checker holds of where it stood (`elsewhere`), the parts in
/// work as `parts` says.
pub(crate) fn where_entry_stands<'s, T>(
    check: &mut Checker<'s>,
    (unknown, parts): (Unknown, Parts),
    walk: impl FnOnce(&mut Checker<'s>) -> T,
) -> Result<T, Wrong> {
    let standing = standing_of(check, unknown);
    luminus_rules::Typing::in_scope_of(check, unknown, |check| {
        elsewhere(check, Surroundings { standing, parts }, walk)
    })
}

/// Why a part of a definition is not checked_block.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Stop {
    /// The diagnostic is written, or the definition is listed as not
    /// checked.
    Reported,
    /// A rule refused, and no place is blamed yet.
    Refusal(Refusal),
}

impl From<Refusal> for Stop {
    fn from(refusal: Refusal) -> Self {
        Self::Refusal(refusal)
    }
}

impl From<luminus_rules::Mismatched> for Stop {
    fn from(mismatched: luminus_rules::Mismatched) -> Self {
        Self::Refusal(mismatched.into())
    }
}

impl From<Wrong> for Stop {
    fn from(wrong: Wrong) -> Self {
        Self::Refusal(Refusal::Wrong(wrong))
    }
}

pub(crate) type Stopping<T> = Result<T, Stop>;

/// A binder in scope.
pub(crate) struct ScopeEntry<'s> {
    pub(crate) name: Option<&'s str>,
    pub(crate) local: Value,
    /// The record of the binder.
    pub(crate) binder: u32,
    /// The entry of the same name this one hides.
    hidden: Option<usize>,
    /// The entry of the same origin this one hides.
    hidden_origin: Option<usize>,
}

/// When a binder was in scope, and where.
#[derive(Clone, Copy)]
pub(crate) struct BinderRecord<'s> {
    pub(crate) name: Option<&'s str>,
    /// How many binders stood outside it.
    pub(crate) level: u32,
    /// The mark its binder writes, where it is a binder of a function.
    pub(crate) mark: Option<Class>,
    /// The binder outside it.
    pub(crate) parent: Option<u32>,
    pub(crate) local: Value,
    /// The local it stands for (`CheckerState::origin_of`).
    origin: Option<Local>,
    /// Whether it is a binding of the source that hides a variable a
    /// loop in work writes (`walk/writes.rs`, `hiding`).
    hides: bool,
}

/// A comparison kept to the end of the block: it waited on the value of
/// a binding decided there (`CheckerState::late`).
pub(crate) struct LateComparison {
    pub(crate) owed: luminus_rules::Owed,
    pub(crate) place: Place,
}

pub(crate) struct Attempt<'s> {
    check: Checkpoint<'s>,
    state: Mark<'s>,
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
    /// A local a member closes over was found at a level.
    ClosedLevel {
        index: usize,
        before: Option<luminus_rules::terms::BinderLevel>,
    },
}

/// Where the state stood as an attempt began, field by field
/// (`CheckerState::mark`).
pub(crate) struct Mark<'s> {
    aliases: u32,
    roles_in_work: usize,
    instances_in_work: usize,
    instances_failed: usize,
    premises: TrailMark,
    reading_role: Option<crate::state::roles::Reading>,
    own: TrailMark,
    fields: TrailMark,
    here: Option<u32>,
    locals: TrailMark,
    unknowns: crate::state::unknowns::Mark,
    logs: crate::state::logs::Mark,
    context: crate::state::context::Mark,
    ends_at: TrailMark,
    result_parameters: Option<usize>,
    signature_holes: usize,
    mentions_untyped: Option<(&'s str, Option<Failure>)>,
    body: Option<Node>,
    defining: Option<Member>,
    closing: bool,
    searching: Option<Searching>,
    finishing: bool,
    conditions_asked: usize,
    shapes: usize,
    closed: usize,
    local_members: usize,
    reservations_open: TrailMark,
    meetings: TrailMark,
    heads: TrailMark,
    unreached: u32,
    changes: TrailMark,
}

/// A name of the block in work.
#[derive(Clone, Copy)]
pub(crate) struct Own {
    pub(crate) statement: u32,
    /// None where the definition failed and left no type.
    pub(crate) member: Option<Member>,
    /// Whether the statement that gives its body was met.
    pub(crate) defined: bool,
}

/// Where a constructor of the block was written.
pub(crate) struct Written {
    pub(crate) statement: u32,
    /// How many of its binders are the parameters of its type.
    pub(crate) parameters: u32,
    pub(crate) fields: Vec<Node>,
    pub(crate) result: Option<Node>,
}

/// What the field of an instance holds, once read: the member, and
/// whether it gives a tuple, an operation of the machine.
pub(crate) type Held<'s> = (&'s Arc<Block>, Member, bool);

/// The checker's own state over one block (the module's header, Lifetimes).
/// The rule of a call over the operands the checker gives, each with the
/// name of the binder it fills where it names one.
pub(crate) type CallWritten = for<'s, 'n> fn(
    &mut Checker<'s>,
    Node,
    Typed,
    Vec<(Option<&'n str>, crate::asking::operands::Operand)>,
) -> Stopping<Typed>;

/// What the layers above lend those below, handed down by the walk
/// where it makes the checker, so the layers below name nothing above
/// them: how a step that woke is taken up where it waits above the
/// layer that takes up what woke (`asking/woken.rs`), and the value a
/// stage builds as the walk builds a block with no value.
#[derive(Clone, Copy)]
pub(crate) struct Lent {
    /// Takes up the walk kept at this serial of the steps that wait.
    pub(crate) take_up_walk: for<'s> fn(&mut Checker<'s>, u32) -> Stopping<()>,
    /// Runs the stages again for an unknown, where its statement ended
    /// or not.
    pub(crate) stages_again: for<'s> fn(&mut Checker<'s>, Unknown, bool) -> Stopping<()>,
    /// The value of a type with every entry left out, as a block with no
    /// value at the node is (`walk/statements.rs`, `block_value`).
    pub(crate) left_out: for<'s> fn(&mut Checker<'s>, Node, Expected) -> Stopping<Typed>,
    /// A part met at the type expected, as the walk meets it: by the
    /// rule, as an array, a view or a cast (`walk/expression.rs`, `met`).
    pub(crate) meets: for<'s> fn(&mut Checker<'s>, Node, Typed, Expected) -> Stopping<Typed>,
    /// The rule of a call over operands the checker gives, which the walk
    /// writes where an operand is a part of the source
    /// (`walk/expression.rs`, `call_written`).
    pub(crate) call_written: CallWritten,
    /// The roles a decider of the search answers a goal of, data the
    /// search registers (`search/deciders.rs`, `DECIDED`).
    pub(crate) decided: &'static [luminus_names::role_table::Role],
}

pub(crate) struct CheckerState<'s> {
    /// What the layers above lend those below (`Lent`).
    pub(crate) lent: Lent,
    pub(crate) statement: Statement<'s>,
    pub(crate) statement_index: u32,
    /// The statements of the file, which a fix may write in front of
    /// (`walk/tags.rs`, the tag of a type of the file).
    pub(crate) statements: &'s [Statement<'s>],
    pub(crate) names: &'s Names,
    /// The modules of the run.
    pub(crate) program: &'s Program,
    /// The names bound in the blocks around the walk to a module or to a
    /// field of one, each with how many binders stood outside it: such a
    /// name is no local and has no term. A version is kept for each
    /// state, so a walk that waits comes back to the one it stood under.
    alias_versions: Vec<PersistentMap<&'s str, (&'s Stands, u32)>>,
    /// The version in force.
    pub(crate) aliases: u32,
    /// The roles read of other modules, each once.
    pub(crate) roles_read: Vec<luminus_names::role_table::Role>,
    /// The roles the block in work plays, each once a statement declared
    /// it and it stood (`walk/definition.rs`, `state_role`).
    pub(crate) roles_in_work: Vec<(luminus_names::role_table::Role, Member)>,
    /// The instances the block in work declares, by their slot, each once
    /// its statement declared it (`walk/definition.rs`, `state_instance`).
    pub(crate) instances_in_work: Vec<(luminus_names::names::Slot, Member)>,
    /// The names of the instances of the block in work whose type failed.
    pub(crate) instances_failed: Vec<(&'s str, u32)>,
    /// What the field of the instance at a former holds, once read
    /// (`search/decisions.rs`, `held`): a memo of the run, which
    /// changes no answer.
    pub(crate) held:
        Map<(luminus_names::names::Key, crate::search::decisions::Held), Option<Held<'s>>>,
    /// Each premise of an instance the table gave, an unknown, with the
    /// unknown the instance was given to and the slot and the type of
    /// that one's goal: the chain of goals (`asking/instances.rs`, `from_table`).
    pub(crate) premises: TrailedMap<
        luminus_rules::terms::Unknown,
        (
            luminus_rules::terms::Unknown,
            luminus_names::names::Slot,
            Value,
        ),
    >,
    /// The role whose expected type the walk reads, where it reads one
    /// (`walk/expected_types.rs`, `fits_expected`): its names are roles.
    pub(crate) reading_role: Option<crate::state::roles::Reading>,
    pub(crate) own: TrailedMap<&'s str, Own>,
    /// Read anywhere; written through `declare_former` and
    /// `declare_constructor` alone.
    pub(crate) own_types: Map<Member, Vec<Constructor>>,
    /// Each `type` that nothing binds and mentions no other member of the
    /// block, its former and then its constructors, with the block of its
    /// shape the rules admitted when it had its last constructor: it is
    /// set apart in that block when the block freezes (`walk/local.rs`,
    /// `unbound_type`).
    pub(crate) shapes: Vec<(Vec<Member>, Arc<Block>)>,
    /// The rules of the run, which admits the block of each shape as the
    /// `type` that is it is written (`walk/local.rs`, `unbound_type`).
    pub(crate) admissions: &'s mut luminus_rules::Admissions,
    /// Where each constructor of the block was written.
    pub(crate) fields: TrailedMap<Member, Written>,

    pub(crate) scope: Vec<ScopeEntry<'s>>,
    innermost: Map<&'s str, usize>,
    /// The innermost entry of each origin in scope.
    innermost_of: Map<Local, usize>,
    pub(crate) binders: Vec<BinderRecord<'s>>,
    pub(crate) statements_made: u32,
    pub(crate) locals: TrailedMap<Local, u32>,
    /// What undoes each change the state made in place to its own tables
    /// while an attempt is open (`Change`).
    changes: Trail<Change>,

    /// Read through `unknowns`, the one door to it.
    unknowns: Unknowns<'s>,
    /// What the block appends as it goes (`state/logs.rs`).
    pub(crate) logs: Logs,
    /// The parts in work around the walk (`state/context.rs`).
    pub(crate) context: Context<'s>,
    /// What lives for the statement in work.
    pub(crate) of_statement: OfStatement<'s>,
    /// Whether the closure of decided equality is asking the arithmetic
    /// of two numbers (`search/equality.rs`): that hole does not ask the closure
    /// again.
    pub(crate) closing: bool,
    /// What the outermost goal the driver asks may still spend, with
    /// every goal asked while it is: one budget for the whole question
    /// (`search/deciders.rs`); none where no goal is asked.
    pub(crate) searching: Option<Searching>,
    /// The definition in work ends (`walk/ends.rs`, `finish`): what is still
    /// open now is open for good.
    pub(crate) finishing: bool,
    /// The calls whose rules' conditions are being decided
    /// (`search/conditional.rs`): a condition asked again under itself, through
    /// the hypotheses that read the same call, is not taken up.
    pub(crate) conditions_asked: Vec<Value>,

    /// The cycles of calls of the block (`state/termination.rs`).
    pub(crate) cycles: crate::state::termination::Cycles,

    pub(crate) places: Vec<Place>,
    /// Where each site was written, for what its levels refuse.
    /// Which sequences written so far have ended, by their serial
    /// (`Writing::serial`), and what a statement reserved in front of a
    /// statement of one gave once its part was walked, for the sequence
    /// to hold when it ends (`front::settle`).
    pub(crate) sequences_ended: Vec<bool>,
    /// The locals the member being written closes over, which its first
    /// binders stand for, and the members the blocks bound by name
    /// (`walk/local.rs`).
    pub(crate) closed: Vec<crate::walk::local::Closed<'s>>,
    pub(crate) local_members: Vec<crate::walk::local::LocalMember<'s>>,
    /// The statements reserved in front whose part is not walked yet,
    /// each with the serial of its sequence and the unknown that names
    /// it: a sequence that ends before one is settled leans on it.
    pub(crate) reservations_open: TrailedMap<Unknown, u32>,
    /// The search's index of the log of the count (`state/path_index.rs`).
    pub(crate) index: crate::state::path_index::Index,
    /// The `match`es whose ends meet, in work or decided (`walk/meetings.rs`).
    pub(crate) meetings: crate::walk::meetings::Meetings<'s>,
    /// The heads of the loops, in work or decided (`asking/heads.rs`).
    pub(crate) heads: crate::asking::heads::Heads<'s>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: an end there is reached by no value (`walk/rows.rs`).
    pub(crate) unreached: u32,
    /// The locals of the scope by the locals their types name
    /// (`walk/loops.rs`, `Dependents`).
    pub(crate) dependents: crate::state::dependents::Dependents,
}

/// What lives for the statement in work: `start` makes it anew, so
/// nothing of it outlives its statement.
#[derive(Default)]
pub(crate) struct OfStatement<'s> {
    /// The part in work each block, `match` or loop ends, by its node
    /// (`walk/writes.rs`, `hand_on`).
    pub(crate) ends_at: TrailedMap<Node, usize>,
    /// Where the binders of the function type whose result is written
    /// next start in the scope: a bare name of that result names one.
    pub(crate) result_parameters: Option<usize>,
    /// Each `_` of the signatures in work that is a binder with no name:
    /// its node, the level of its binder and its variable.
    pub(crate) signature_holes: Vec<(Node, u32, Local)>,
    /// The `n` of `budget(n)` on the statement, which the block states
    /// on what it defines.
    pub(crate) budget: Option<std::num::NonZeroU64>,
    /// Whether the statement is written `#[unfolds_only_when_closed]`,
    /// which the block states on the member it defines.
    pub(crate) only_when_closed: bool,
    /// The member `self` names, inside the function of a definition.
    pub(crate) self_value: Option<Member>,
    /// The function that is the value of a definition whose type is
    /// stated apart: `self` names the definition inside it, as it does
    /// in a function whose signature gives the type.
    pub(crate) self_function: Option<luminus_syntax::Node>,
    /// The member `Self` names, inside a `type`.
    pub(crate) self_type: Option<Member>,
    /// The label of the function that is the value of the definition in
    /// work, which names the definition anywhere in its body, inside a
    /// lambda or a function written there too (`language/syntax.md`,
    /// Recursion).
    pub(crate) self_label: Option<(&'s str, Member)>,
    /// The binders `Self` is applied to first, inside a `type` a block
    /// binds.
    pub(crate) self_closed: Option<Vec<crate::walk::signatures::Item>>,
    /// The binders `self` and the label are applied to first, inside a
    /// function a block binds that is a member of its own (`walk/local.rs`).
    pub(crate) self_value_closed: Option<Vec<crate::walk::signatures::Item>>,
    /// The name with no type that the definition in work mentions, and
    /// where it failed where that is another block.
    pub(crate) mentions_untyped: Option<(&'s str, Option<Failure>)>,
    /// What the statement in work does with its locals (`luminus_names`, `blocks.rs`,
    /// `uses`), read when first asked.
    pub(crate) uses: Option<luminus_names::blocks::Uses<'s>>,
    /// The body of the function in work, while it is walked.
    pub(crate) body: Option<Node>,
    /// Where each name is written in the statement in work, by the place
    /// of its token, read when first asked (`walk/writes.rs`, `read_after`).
    pub(crate) name_places: Option<crate::walk::writes::NamePlaces<'s>>,
    /// The member whose body the statement in work gives.
    pub(crate) defining: Option<Member>,
}

impl<'s> CheckerState<'s> {
    pub(crate) fn new(
        (statements, statement): (&'s [Statement<'s>], Statement<'s>),
        (names, program): (&'s Names, &'s Program),
        admissions: &'s mut luminus_rules::Admissions,
        lent: Lent,
    ) -> Self {
        Self {
            lent,
            admissions,
            program,
            statements,
            alias_versions: vec![PersistentMap::new()],
            aliases: 0,
            roles_read: Vec::new(),
            roles_in_work: Vec::new(),
            instances_in_work: Vec::new(),
            instances_failed: Vec::new(),
            held: Map::default(),
            premises: TrailedMap::default(),
            reading_role: None,
            statement,
            statement_index: 0,
            names,
            own: TrailedMap::default(),
            own_types: Map::default(),
            shapes: Vec::new(),
            fields: TrailedMap::default(),
            scope: Vec::new(),
            innermost: Map::default(),
            innermost_of: Map::default(),
            binders: Vec::new(),
            statements_made: 0,
            locals: TrailedMap::default(),
            changes: Trail::new(),
            unknowns: Unknowns::default(),
            logs: Logs::default(),
            context: Context::default(),
            of_statement: OfStatement::default(),
            closing: false,
            searching: None,
            finishing: false,
            conditions_asked: Vec::new(),
            cycles: crate::state::termination::Cycles::default(),
            places: Vec::new(),
            sequences_ended: Vec::new(),
            closed: Vec::new(),
            local_members: Vec::new(),
            reservations_open: TrailedMap::default(),
            index: crate::state::path_index::Index::default(),
            meetings: Default::default(),
            heads: Default::default(),
            unreached: 0,
            dependents: crate::state::dependents::Dependents::default(),
        }
    }

    pub(crate) fn place(&self, at: At) -> Place {
        Place {
            statement: self.statement_index,
            at,
        }
    }

    /// Starts a statement with nothing in scope and nothing waiting,
    /// once the entries the rules made are taken (`start`).
    fn start(&mut self, statement: Statement<'s>, index: u32) {
        self.statement = statement;
        self.statement_index = index;
        self.leave(0);
        self.alias_versions.truncate(1);
        self.aliases = 0;
        self.unknowns.start();
        self.finishing = false;
        self.logs.kept_decisions.clear();
        self.logs.fueled.clear();
        self.logs.fuel_makers.clear();
        self.context = Context::default();
        self.of_statement = OfStatement::default();
    }

    /// Brings a binder into scope, the innermost. O(1).
    pub(crate) fn enter(&mut self, name: Option<&'s str>, local: Value) {
        self.enter_marked(name, local, None);
    }

    /// Brings a binder of a function into scope, with the mark it writes.
    ///
    /// # Panics
    ///
    /// When the local is in scope already: a local has one record, read
    /// by the unknowns made while it is open, and a statement in front
    /// is entered once, under its name, where it is bound (`tokens/in_front.rs`,
    /// `bind`). The rows of an or-pattern enter one local on paths that
    /// leave the scope between them, so no token used up by entering
    /// can stand for this.
    pub(crate) fn enter_marked(
        &mut self,
        name: Option<&'s str>,
        local: Value,
        mark: Option<Class>,
    ) {
        self.enter_for(name, local, mark, None);
    }

    /// Brings into scope a binder that stands for `origin`, a local
    /// handed to a join point, a loop or a label (`walk/loops.rs`, `Handed`):
    /// it is found for that local from here on. O(1).
    pub(crate) fn enter_standing_for(
        &mut self,
        name: Option<&'s str>,
        local: Value,
        mark: Option<Class>,
        origin: Local,
    ) {
        self.enter_for(name, local, mark, Some(origin));
    }

    fn enter_for(
        &mut self,
        name: Option<&'s str>,
        local: Value,
        mark: Option<Class>,
        origin: Option<Local>,
    ) {
        if let Value::Local(local) = local {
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
        });
        if let Value::Local(local) = local {
            self.locals.insert(local, binder);
        }
        self.push_entry(name, local, binder);
    }

    /// Pushes the entry of a binder, under its name and its origin.
    fn push_entry(&mut self, name: Option<&'s str>, local: Value, binder: u32) {
        let at = self.scope.len();
        let hidden = name.and_then(|name| self.innermost.insert(name, at));
        let hidden_origin = match local {
            Value::Local(local) => self.innermost_of.insert(self.origin_of(local), at),
            _ => None,
        };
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
    /// as written it was bound for in front, or `_`.
    pub(crate) fn named_local(&self, local: Local) -> &str {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].name)
            .or_else(|| self.logs.as_written.get(&local).map(String::as_str))
            .unwrap_or("_")
    }

    /// The name a local was bound by and its place in the scope, where
    /// its binder is in scope. O(1).
    pub(crate) fn bound_as(&self, local: Local) -> Option<(&'s str, usize)> {
        let level = self.bound_at(local)?;
        Some((self.binders[self.scope[level].binder as usize].name?, level))
    }

    /// The place in the scope of a local whose binder is in scope. O(1).
    fn bound_at(&self, local: Local) -> Option<usize> {
        let level = self.binders[*self.locals.get(&local)? as usize].level as usize;
        let entry = self.scope.get(level)?;
        (entry.local == Value::Local(local)).then_some(level)
    }

    pub(crate) fn origin_of(&self, local: Local) -> Local {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].origin)
            .unwrap_or(local)
    }

    /// How many of the binders `indexed`, entered by an index of the
    /// scope outermost first, still stand where they stood: a binder
    /// stands on the ones below it, so the first that is where it was
    /// says the rest are. O(the binders that left).
    pub(crate) fn indexed_standing<T>(&self, indexed: &[T], binder: impl Fn(&T) -> u32) -> usize {
        let mut kept = indexed.len().min(self.scope.len());
        while kept > 0 && self.scope[kept - 1].binder != binder(&indexed[kept - 1]) {
            kept -= 1;
        }
        kept
    }

    /// The innermost local in scope of a name that `skip` does not pass
    /// over, by the chain of the entries that hide one another. O(the
    /// entries of the name passed over).
    pub(crate) fn innermost_named_unless(
        &self,
        name: &str,
        skip: impl Fn(&Self, Local) -> bool,
    ) -> Option<Local> {
        let mut at = *self.innermost.get(name)?;
        loop {
            if let Value::Local(local) = self.scope[at].local
                && !skip(self, local)
            {
                return Some(local);
            }
            at = self.scope[at].hidden?;
        }
    }

    /// Marks the binder of `local` as a binding of the source that hides a
    /// variable a loop in work writes. O(1).
    pub(crate) fn mark_hiding(&mut self, local: Local) {
        if let Some(&binder) = self.locals.get(&local) {
            let before = std::mem::replace(&mut self.binders[binder as usize].hides, true);
            self.changes.record(|| Change::Hides { binder, before });
        }
    }

    /// Whether the binder of `local` is a binding that hides a variable a
    /// loop in work writes (`mark_hiding`). O(1).
    pub(crate) fn hides(&self, local: Local) -> bool {
        self.locals
            .get(&local)
            .is_some_and(|&binder| self.binders[binder as usize].hides)
    }

    /// The local entered last stands for `origin` from here on: a write
    /// of a written variable stands for what the variable stands for, so
    /// its current value is found by its origin, whatever binding hides
    /// its name since. O(1).
    pub(crate) fn stands_for(&mut self, local: Local, origin: Local) {
        let Some(&binder) = self.locals.get(&local) else {
            return;
        };
        let at = self.binders[binder as usize].level as usize;
        if self.scope.get(at).map(|entry| entry.local) != Some(Value::Local(local)) {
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
    pub(crate) fn standing_for(&self, origin: Local) -> Option<(usize, Local)> {
        let at = *self.innermost_of.get(&origin)?;
        match self.scope[at].local {
            Value::Local(local) => Some((at, local)),
            _ => None,
        }
    }

    /// The mark the binder of a local writes, where it is in scope.
    pub(crate) fn mark_of_local(&self, local: Local) -> Option<Class> {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].mark)
    }

    /// Takes out of scope every binder past the outermost `depth`. O(1)
    /// for each.
    pub(crate) fn leave(&mut self, depth: usize) {
        while self.scope.len() > depth {
            let entry = self.scope.pop().expect("the scope is deeper");
            if let Some(name) = entry.name {
                match entry.hidden {
                    Some(hidden) => self.innermost.insert(name, hidden),
                    None => self.innermost.remove(name),
                };
            }
            if let Value::Local(local) = entry.local {
                let origin = self.origin_of(local);
                match entry.hidden_origin {
                    Some(hidden) => self.innermost_of.insert(origin, hidden),
                    None => self.innermost_of.remove(&origin),
                };
            }
        }
    }

    /// The scope as it is now, by its innermost binder.
    pub(crate) fn here(&self) -> Option<u32> {
        self.scope.last().map(|entry| entry.binder)
    }

    /// Where the walk stands now, the writer standing in `environment`.
    pub(crate) fn standing(&self, environment: Environment) -> Standing {
        Standing {
            scope: self.here(),
            environment,
            self_value: self.of_statement.self_value,
            self_type: self.of_statement.self_type,
            aliases: self.aliases,
        }
    }

    /// Makes the scope the one whose innermost binder is `top`: the
    /// binders down to the first the two scopes share are left, and those
    /// of the other entered again. O(the binders between the two).
    pub(crate) fn move_to(&mut self, top: Option<u32>) {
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
    pub(crate) fn find(&self, name: &str) -> Option<&ScopeEntry<'s>> {
        self.innermost.get(name).map(|index| &self.scope[*index])
    }

    /// How many binders stand outside the innermost binder of a name.
    pub(crate) fn find_depth(&self, name: &str) -> Option<usize> {
        self.innermost.get(name).copied()
    }

    /// The constructors of a `type`, where the member is one.
    pub(crate) fn constructors(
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
    pub(crate) fn home(&self, block: Option<&Arc<Block>>) -> Option<&'s Arc<Module>> {
        let program: &'s Program = self.program;
        program.home(Arc::as_ptr(block?) as usize)
    }

    /// Refuses a constructor of a `type` of another module that its
    /// module does not export (LUS1005). Every way the source writes a
    /// constructor comes here: a value built by `.name`, `.(...)`,
    /// `Type.name` and `Type.(...)`, a branch of a `match`, and a pattern
    /// of a binding or of a parameter. `block` is the address of the block
    /// of the type, none for the block in work. O(1).
    pub(crate) fn may_write(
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
        let (stands, outside) = self.alias_versions[self.aliases as usize].get(&name)?;
        match self.innermost.get(name) {
            Some(binder) if *binder as u32 >= *outside => None,
            _ => Some(stands),
        }
    }

    /// Binds a name of the block in work to what a path through a module
    /// ends in, from here to the end of the block.
    pub(crate) fn bind_alias(&mut self, name: &'s str, stands: &'s Stands) {
        let outside = self.scope.len() as u32;
        let version = self.alias_versions[self.aliases as usize].with(name, (stands, outside));
        self.alias_versions.push(version);
        self.aliases = self.alias_versions.len() as u32 - 1;
    }

    /// Declares a `type` of the block in work, with no constructor yet.
    pub(crate) fn declare_former(&mut self, former: Member) {
        self.own_types.insert(former, Vec::new());
        self.changes.record(|| Change::Former(former));
    }

    /// Declares a constructor of a `type` declared.
    pub(crate) fn declare_constructor(&mut self, former: Member, constructor: Constructor) {
        self.own_types
            .get_mut(&former)
            .expect("the type is there")
            .push(constructor);
        self.changes.record(|| Change::Constructor(former));
    }

    /// A local a member closes over is found at `level` from here.
    pub(crate) fn closed_at(&mut self, index: usize, level: luminus_rules::terms::BinderLevel) {
        let before = self.closed[index].level.replace(level);
        self.changes
            .record(|| Change::ClosedLevel { index, before });
    }

    /// Marks every field as an attempt begins. Each field is named, with
    /// how it comes back (the module's header, Giving up). O(the fields).
    fn mark(&mut self) -> Mark<'s> {
        let Self {
            // Unchanged inside an attempt: the statement changes only
            // where one starts, which no attempt spans, and a shape
            // admitted is one block for each shape, whoever admits it.
            lent: _,
            statement: _,
            statement_index: _,
            statements: _,
            names: _,
            program: _,
            admissions: _,
            // Numberings, which no answer reads as made by the attempt.
            alias_versions: _,
            binders: _,
            statements_made: _,
            places: _,
            sequences_ended: _,
            // What was read stays read, for the answer that leaves it.
            roles_read: _,
            // Memos of what is frozen, and indices checked against what
            // they index at every question.
            held: _,
            index: _,
            dependents: _,
            // Written where the statements of the block end, which no
            // attempt spans.
            cycles: _,
            // Comes back to where it stood (`move_to`), its maps with it.
            scope,
            innermost: _,
            innermost_of: _,
            aliases,
            roles_in_work,
            instances_in_work,
            instances_failed,
            premises,
            reading_role,
            own,
            own_types: _,
            fields,
            locals,
            changes,
            unknowns,
            logs,
            context,
            of_statement,
            closing,
            searching,
            finishing,
            conditions_asked,
            shapes,
            closed,
            local_members,
            reservations_open,
            meetings,
            heads,
            unreached,
        } = self;
        let OfStatement {
            ends_at,
            result_parameters,
            signature_holes,
            mentions_untyped,
            body,
            defining,
            // Set where the statement starts, bracketed on every path
            // (`elsewhere`, `walk/local.rs`), or read once of the source.
            budget: _,
            only_when_closed: _,
            self_value: _,
            self_function: _,
            self_type: _,
            self_label: _,
            self_closed: _,
            self_value_closed: _,
            uses: _,
            name_places: _,
        } = of_statement;
        Mark {
            aliases: *aliases,
            roles_in_work: roles_in_work.len(),
            instances_in_work: instances_in_work.len(),
            instances_failed: instances_failed.len(),
            premises: premises.mark(),
            reading_role: *reading_role,
            own: own.mark(),
            fields: fields.mark(),
            here: scope.last().map(|entry| entry.binder),
            locals: locals.mark(),
            unknowns: unknowns.mark(),
            logs: logs.mark(),
            context: context.mark(),
            ends_at: ends_at.mark(),
            result_parameters: *result_parameters,
            signature_holes: signature_holes.len(),
            mentions_untyped: mentions_untyped.clone(),
            body: *body,
            defining: *defining,
            closing: *closing,
            searching: *searching,
            finishing: *finishing,
            conditions_asked: conditions_asked.len(),
            shapes: shapes.len(),
            closed: closed.len(),
            local_members: local_members.len(),
            reservations_open: reservations_open.mark(),
            meetings: meetings.mark(),
            heads: heads.mark(),
            unreached: *unreached,
            changes: changes.mark(),
        }
    }

    /// Keeps what was changed since the mark.
    fn keep(&mut self, mark: Mark<'s>) {
        self.premises.commit();
        self.own.commit();
        self.fields.commit();
        self.locals.commit();
        self.unknowns.keep(mark.unknowns);
        self.logs.keep(mark.logs);
        self.context.keep(mark.context);
        self.of_statement.ends_at.commit();
        self.reservations_open.commit();
        self.meetings.commit();
        self.heads.commit();
        self.changes.commit();
    }

    /// Takes back what was changed since the mark, each field as `mark`
    /// says. O(what was changed since).
    fn back(&mut self, mark: Mark<'s>) {
        self.unknowns.give_up(mark.unknowns);
        self.logs.truncate(mark.logs);
        self.context.back(mark.context);
        self.meetings.back(mark.meetings);
        self.heads.back(mark.heads);
        self.premises.back(mark.premises);
        self.own.back(mark.own);
        self.fields.back(mark.fields);
        self.of_statement.ends_at.back(mark.ends_at);
        self.reservations_open.back(mark.reservations_open);
        // The scope as it stood, before the binders' records come back:
        // what is left is left by the origins it was entered under.
        self.move_to(mark.here);
        let (own_types, binders, closed) =
            (&mut self.own_types, &mut self.binders, &mut self.closed);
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
            Change::ClosedLevel { index, before } => {
                if let Some(closed) = closed.get_mut(index) {
                    closed.level = before;
                }
            }
        });
        self.locals.back(mark.locals);
        self.aliases = mark.aliases;
        self.roles_in_work.truncate(mark.roles_in_work);
        self.instances_in_work.truncate(mark.instances_in_work);
        self.instances_failed.truncate(mark.instances_failed);
        self.reading_role = mark.reading_role;
        self.of_statement.result_parameters = mark.result_parameters;
        self.of_statement
            .signature_holes
            .truncate(mark.signature_holes);
        self.of_statement.mentions_untyped = mark.mentions_untyped;
        self.of_statement.body = mark.body;
        self.of_statement.defining = mark.defining;
        self.closing = mark.closing;
        self.searching = mark.searching;
        self.finishing = mark.finishing;
        self.conditions_asked.truncate(mark.conditions_asked);
        self.shapes.truncate(mark.shapes);
        self.closed.truncate(mark.closed);
        self.local_members.truncate(mark.local_members);
        self.unreached = mark.unreached;
    }

    pub(crate) fn error(&mut self, code: Code, at: At, message: Message) -> Stop {
        let place = self.place(at);
        self.logs
            .diagnostics
            .push(Diagnostic::new(code, place, message));
        Stop::Reported
    }

    /// The error of a code of several sections, found by the rule of
    /// `section`.
    pub(crate) fn error_found_by(
        &mut self,
        code: Code,
        section: &str,
        at: At,
        message: Message,
    ) -> Stop {
        let place = self.place(at);
        self.logs
            .diagnostics
            .push(Diagnostic::new(code, place, message).found_by(section));
        Stop::Reported
    }
}

/// What an attempt answers: what it keeps, or what leaves it given up.
pub(crate) enum Tried<T, L> {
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
/// what reads it reads that it is gone. Implemented here alone, each for
/// a type that holds no value (`structure.rs`, `DECIDERS`), or one that
/// drops what holds a value as it leaves (`left`): a refusal leaves bare.
pub(crate) trait Leaves: Sized {
    /// What of it leaves an attempt given up.
    #[must_use]
    fn left(self) -> Self {
        self
    }
}

impl Leaves for () {}
impl Leaves for bool {}
impl Leaves for usize {}
impl Leaves for u32 {}
impl Leaves for String {}
impl Leaves for Unknown {}
impl Leaves for Message {}
impl Leaves for Code {}
impl Leaves for Budget {}
impl Leaves for crate::search::cases::ConstructorHead {}
impl Leaves for luminus_names::role_table::Role {}
impl Leaves for Member {}
impl Leaves for &Arc<Block> {}
impl Leaves for luminus_rules::No {}
impl<T: Leaves> Leaves for Option<T> {
    fn left(self) -> Self {
        self.map(Leaves::left)
    }
}
impl<T: Leaves> Leaves for Vec<T> {
    fn left(self) -> Self {
        self.into_iter().map(Leaves::left).collect()
    }
}
impl<A: Leaves, B: Leaves> Leaves for (A, B) {
    fn left(self) -> Self {
        (self.0.left(), self.1.left())
    }
}
impl Leaves for crate::search::deciders::GivenUp {}
impl Leaves for crate::search::deciders::Unproved {}
impl<R: Leaves> Leaves for crate::search::deciders::Unanswered<R> {
    fn left(self) -> Self {
        match self {
            Self::Refuted(refuted) => Self::Refuted(refuted.left()),
            other => other,
        }
    }
}
impl Leaves for crate::asking::unify::AtLast {}
impl Leaves for crate::walk::measure::Down {}
impl Leaves for crate::walk::measure::Step {}
impl Leaves for Stop {
    fn left(self) -> Self {
        match self {
            Self::Refusal(refusal) => Self::Refusal(refusal.bare()),
            Self::Reported => Self::Reported,
        }
    }
}
impl Leaves for Refusal {
    fn left(self) -> Self {
        self.bare()
    }
}
impl Leaves for Wrong {}
impl<T: Leaves, E: Leaves> Leaves for Result<T, E> {
    fn left(self) -> Self {
        self.map(Leaves::left).map_err(Leaves::left)
    }
}

/// Runs `body` as an attempt: what it does is kept where it answers
/// `Kept`, and taken back where it answers `GivenUp`, which is all that
/// leaves it (`Leaves`). A diagnostic reported keeps it; a refusal gives
/// it up (`stopped`). The one way the checker tries something it may
/// take back, but for the places `structure.rs` lists, which hold an
/// attempt open across a loop.
pub(crate) fn attempt<'s, T, L: Leaves>(
    check: &mut Checker<'s>,
    body: impl FnOnce(&mut Checker<'s>) -> Stopping<Tried<T, L>>,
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

/// Marks the state of the check, which holds where the writer stands
/// (`Check::checkpoint`), of the unknowns and of the logs, to come back
/// to.
pub(crate) fn begin_attempt<'s>(check: &mut Checker<'s>) -> Attempt<'s> {
    // What was given before the attempt wakes outside it.
    crate::state::unknowns::told(check);
    let checkpoint = check.checkpoint();
    Attempt {
        check: checkpoint,
        state: check.state.mark(),
    }
}

/// Keeps what was done since an attempt started.
pub(crate) fn keep<'s>(check: &mut Checker<'s>, attempt: Attempt<'s>) {
    // What the attempt made is an entry made inside it.
    unknowns(check);
    check.commit(attempt.check);
    check.state.keep(attempt.state);
}

/// Gives up what was done since an attempt started: the values made, the
/// unknowns solved, the comparisons woken, what was logged, and the
/// binders the writer opened since. So a rule that is a value, which a
/// driver that stopped dropped between two steps, leaves nothing open
/// past the attempt, as a statement that failed leaves nothing past
/// itself (`CheckerState::start`).
pub(crate) fn give_up<'s>(check: &mut Checker<'s>, attempt: Attempt<'s>) {
    // What the attempt made is an entry made inside it, given up with it.
    unknowns(check);
    check.state.back(attempt.state);
    check.rollback(attempt.check);
    // What the attempt read stays read, for the answer that leaves it;
    // an unknown it made is gone with it.
    let made = crate::state::checker::unknowns(check).len();
    check.keep_met_made_before(made);
}

/// Ends an attempt that a stop ended: one that reported its error is
/// kept, so the report stays with the definition that fails; one a rule
/// refused, which no place was blamed for yet, is given up. The stop.
pub(crate) fn stopped<'s>(check: &mut Checker<'s>, attempt: Attempt<'s>, stop: Stop) -> Stop {
    match stop {
        Stop::Reported => {
            keep(check, attempt);
            stop
        }
        Stop::Refusal(_) => {
            give_up(check, attempt);
            stop.left()
        }
    }
}

/// The place of a node, and of a token.
pub(crate) fn node(node: Node) -> At {
    At::Node(node)
}

pub(crate) fn token(token: Token) -> At {
    At::Token(token)
}

/// The message of a budget passed (LUS9002, `language/errors.md`,
/// Limits): what passed it, the budget, and how it is raised. Every
/// LUS9002 is written by this one text.
pub(crate) fn passed(what: &str, budget: Budget) -> Message {
    Message::new(
        "{what} passed the budget `{budget}` of the run; `--budget {budget}=N` raises it for the run and `#[budget(n)]` for one definition. This says nothing of the program",
    )
    .with("what", luminus_diagnostics::Value::Text(what.to_owned()))
    .with("budget", luminus_diagnostics::Value::Text(budget.name().to_owned()))
}

/// The budgets of one question of the driver of deciders, spent by the
/// goal asked and by every goal asked while it is: the questions proof
/// by cases asks (`Limits::splits`, `search/cases.rs`) and the operations of
/// every search of the arithmetic (`Limits::operations`, `search/decided.rs`).
#[derive(Clone, Copy)]
pub(crate) struct Searching {
    pub(crate) splits: u32,
    pub(crate) operations: u64,
}

impl Searching {
    /// One question of cases spent: whether one was left.
    pub(crate) fn split(&mut self) -> bool {
        let left = self.splits > 0;
        self.splits = self.splits.saturating_sub(1);
        left
    }
}

/// The address of a block, as `CheckerState::sees` is told it.
pub(crate) fn address(
    block: Option<&std::sync::Arc<luminus_rules::terms::Block>>,
) -> Option<usize> {
    block.map(|block| std::sync::Arc::as_ptr(block) as usize)
}

pub(crate) fn escaped(escape: Escape) -> Stop {
    match escape {
        Escape::Waits(unknown) => Stop::Refusal(Refusal::Stuck(unknown)),
        Escape::Wrong(wrong) => wrong.into(),
        Escape::OutOfScope | Escape::Occurs => luminus_rules::Wrong::Malformed.into(),
    }
}
