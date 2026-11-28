//! The elaborator at work over a block being written: the kernel's check
//! and the elaboration side by side, the scope, the unknowns and what
//! waits on them.
//!
//! **Lifetimes.** `Elaboration` lives for one block, and holds what lives
//! as long: the scope, what the block read and what it gives. What lives shorter is held apart, each
//! with its own way to end: the unknowns and their trail (`unknowns.rs`),
//! what the block appends, which an attempt drops (`logs.rs`), the parts
//! in work, which nest (`context.rs`), and what lives for one statement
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
//! it stood in (`walk.rs`), which may have closed. `move_to` leaves the
//! binders down to the first that both scopes share and enters again
//! those of the other, as a persistent array is rerooted (Conchon and
//! Filliâtre, "A persistent union-find data structure", 2007, after
//! Baker): O(the binders between the two scopes), and nothing where the
//! walk stood in a scope that is still open around this one.
//!
//! **The check beside.** The `Elaborator` holds the kernel's `Check`,
//! whose block in work is the `Writer`, and the `Elaboration`, side by
//! side, as Lean's `MetaM` holds its state over `CoreM`'s. A function of
//! the elaborator is given both; a function of the kernel the check
//! alone. The kernel runs no code of the elaborator: what the check does
//! around code of the elaborator is a bracket, a method of `Elaborator`
//! here that opens it, runs the code and closes it with what the code
//! answered, as `MetaM` closes `withNewMCtxDepth` in a `finally`.
//!
//! **Unknowns.** An unknown belongs to the scope it was made in, which
//! is the kernel's: the environment of its entry (`luminus_kernel`,
//! `entries.rs`). Whether a local is in that scope, or one scope goes on
//! from another, the kernel answers from the environments
//! (`Check::local_level`, `scope_within`). So making an unknown is O(1)
//! in time and in space whatever the scope, and writing a solution costs
//! the solution alone (`unify.rs`, `quote.rs`).
//!
//! **Giving up.** An attempt marks the kernel's checkpoint, the unknowns
//! (`unknowns.rs`) and the logs (`logs.rs`), and giving it up takes back
//! all three.
//!
//! **Walking elsewhere.** There is one way to walk elsewhere and come back
//! (`elsewhere`): it enters the other scope and the parts in work there,
//! and closes in the writer what the walk left open
//! (`TermBuilder::attach`), whatever the walk answers.

use std::sync::Arc;

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_kernel::{
    Budget, Check, Checkpoint, Environment, Local, MadeAs, Refinement, Refusal, Typed, Value, Wrong,
};
use luminus_structures::PersistentMap;
use luminus_syntax::{Node, Statement, Token};
use luminus_terms::{Block, Class, Member, Unknown};

use crate::context::Context;
use crate::logs::Logs;
use crate::names::{
    At, Constructor, Failure, Found, Module, NameRead, Names, Place, Program, Stands,
};
use crate::unknowns::{Purpose, UnknownEntry, Unknowns};
use luminus_structures::{Map, Set};

/// The elaborator at work over one block: the kernel's check of the
/// block in work and the elaborator's own state, side by side, which
/// `elaborate` (`definition.rs`) makes, walks the block with and takes
/// apart to freeze the check once the walk is done. A function of the
/// elaborator is given both; a function of the kernel is given the check
/// alone (`Deref`), and reaches nothing of the elaborator by its type. A bracket of the kernel that the
/// elaborator runs code of its own inside is a method here, which opens
/// it, runs the code and closes it with what the code answered, so it is
/// closed on every path.
pub(crate) struct Elaborator<'s> {
    pub(crate) check: Check<'s>,
    pub(crate) elaboration: Elaboration<'s>,
}

impl<'s> std::ops::Deref for Elaborator<'s> {
    type Target = Check<'s>;

    fn deref(&self) -> &Self::Target {
        &self.check
    }
}

impl std::ops::DerefMut for Elaborator<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.check
    }
}

impl<'s> Elaborator<'s> {
    /// Walks a part where the rule that takes it asked it
    /// (`Check::part_begins`).
    pub(crate) fn walked<E>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        let part = self.check.part_begins();
        let walked = walk(self);
        self.check.part_ends(part, walked)
    }

    /// Walks a part whose place a later rule decides
    /// (`Check::part_apart_begins`).
    pub(crate) fn walked_apart<E>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        let part = self.check.part_apart_begins();
        let walked = walk(self);
        self.check.part_ends(part, walked)
    }

    /// Walks what stands nowhere, a question a search asks
    /// (`Check::aside_begins`).
    pub(crate) fn aside<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> T {
        let aside = self.check.aside_begins();
        let answer = walk(self);
        self.check.aside_ends(aside, answer)
    }

    /// Walks a part the checker computes (`Check::computed_begins`).
    pub(crate) fn computed<E>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        let computing = self.check.computed_begins();
        let walked = walk(self);
        self.check.computed_ends(computing, walked)
    }

    /// The value of a part the checker computes, walked for its value
    /// alone: the part is given up once its value is read, so no record
    /// of its walk is left for no rule to place, wherever it is asked.
    pub(crate) fn computed_value<E: From<luminus_kernel::Wrong>>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed, E>,
    ) -> Result<Value, E> {
        let typed = self.computed(walk)?;
        let value = self.check.value(&typed);
        self.check.given_up(typed);
        Ok(value?)
    }

    /// Walks the value of a definition at the top level
    /// (`Check::definition_walk_begins`).
    pub(crate) fn definition_walked<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> T {
        let definition = self.check.definition_walk_begins();
        let answer = walk(self);
        self.check.definition_walk_ends(definition, answer)
    }

    /// Walks a part given to a name of `type_`
    /// (`Check::given_to_name_begins`).
    ///
    /// # Errors
    ///
    /// What the class of the type refuses, before anything is walked.
    pub(crate) fn given_to_name<T>(
        &mut self,
        type_: Value,
        walk: impl FnOnce(&mut Self) -> T,
    ) -> Result<T, Wrong> {
        let given = self.check.given_to_name_begins(type_)?;
        let answer = walk(self);
        Ok(self.check.given_to_name_ends(given, answer))
    }

    /// Walks a part where `later` marked it, with what was kept with it
    /// (`Check::resume_begins`): what the walk answers, and whether a call
    /// that is no term was typed in it.
    pub(crate) fn resume<K, T>(
        &mut self,
        later: &luminus_kernel::Later,
        kept: K,
        walk: impl FnOnce(&mut Self, K) -> T,
    ) -> (T, luminus_kernel::Verdict) {
        let resuming = self.check.resume_begins(later);
        let answer = walk(self, kept);
        self.check.resume_ends(resuming, answer)
    }

    /// Asks a question at last (`Check::at_last_begins`).
    pub(crate) fn at_last<T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> T {
        let at_last = self.check.at_last_begins();
        let answer = inside(self);
        self.check.at_last_ends(at_last, answer)
    }

    /// Asks of a pair as it was asked (`Check::as_asked_begins`).
    pub(crate) fn as_asked<T>(
        &mut self,
        pair: &luminus_kernel::Undecided,
        inside: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let asked = self.check.as_asked_begins(pair);
        let answer = inside(self);
        self.check.as_asked_ends(asked, answer)
    }

    /// What a question answers, and whether it is final
    /// (`Check::answered_begins`).
    pub(crate) fn answered<T>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> T,
    ) -> luminus_kernel::Answered<T> {
        let answering = self.check.answered_begins();
        let value = walk(self);
        self.check.answered_ends(answering, value)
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
        open: &mut luminus_kernel::Opens<'_, Self, E>,
        stop: &mut luminus_kernel::Stops<'_, Self, T, E>,
    ) -> Result<luminus_kernel::GoalHead<T>, E> {
        use luminus_kernel::{GoalHead, GoalRead};
        let mut reading = self.check.goal_reading(goal);
        loop {
            match self.check.goal_read(&mut reading)? {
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
    /// (`Check::stack`), so one bound holds over the kernel's walks and
    /// the elaborator's: `Limits::stack`.
    ///
    /// # Errors
    ///
    /// `Bound` where the stack may grow no more, and what `inside`
    /// refuses.
    pub(crate) fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        luminus_structures::deeper(self, |elaborating| elaborating.check.stack(), inside)
            .unwrap_or_else(|| Err(Wrong::Bound(Budget::Stack).into()))
    }
}

/// The elaborator's table of unknowns, and the one door to it: it first
/// makes the entry of each unknown the kernel made since
/// (`Check::take_made`), at its number, so no reader reads the table
/// short of what the kernel made. An entry made in the scope of another
/// is of the other's statement and place; any other is of where the walk
/// stands, at the place the kernel says. O(1) beside the entries made.
pub(crate) fn unknowns<'c, 's>(check: &'c mut Elaborator<'s>) -> &'c mut Unknowns<'s> {
    for made in check.take_made() {
        let environment = check.writer().environment_now();
        let run = &mut check.elaboration;
        let (in_statement, place, computed) = match made.as_ {
            MadeAs::Beside(other) => {
                let entry = run.unknowns.entry(other);
                (entry.in_statement, entry.place, entry.computed)
            }
            MadeAs::Here | MadeAs::Raised | MadeAs::Kind => {
                let place = Place::of_spot(made.spot).unwrap_or_else(|| run.place(run.standing_at));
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
    &mut check.elaboration.unknowns
}

/// A step that waits or waited, read beside the check: a step holds no
/// entry, so the entries the kernel made need not be taken first.
pub(crate) fn step<'c, 's>(
    check: &'c Elaborator<'s>,
    kept: u32,
) -> &'c crate::unknowns::Waiting<'s> {
    check.elaboration.unknowns.step(kept)
}

/// Starts a statement with nothing in scope and nothing waiting: what
/// the kernel made before is an entry of the statement before.
pub(crate) fn start<'s>(check: &mut Elaborator<'s>, statement: Statement<'s>, index: u32) {
    unknowns(check);
    // The binders a failed statement left open are given up.
    let writer = check.writer_mut();
    drop(writer.detach(0));
    writer.stand_in(luminus_kernel::Fresh::NEW, Environment::EMPTY);
    check.elaboration.start(statement, index);
}

/// How far the unknowns are solved, read beside the check
/// (`Unknowns::solved_so_far`), the entries the kernel made taken first.
pub(crate) fn solved_so_far(check: &mut Elaborator<'_>) -> Option<usize> {
    unknowns(check);
    let (run, writer) = (&check.elaboration, check.writer());
    run.unknowns
        .solved_so_far(writer, |unknown| check.entry_given_up(unknown))
}

/// Where an unknown stands: the scope of its entry, which is the
/// kernel's (`Check::entry_environment`), named by the innermost binder
/// of it the walk entered, and where it was made in its statement.
/// O(the frames walked to that binder).
pub(crate) fn standing_of(check: &mut Elaborator<'_>, unknown: Unknown) -> Standing {
    let in_statement = unknowns(check).entry(unknown).in_statement;
    let environment = check
        .entry_environment(unknown)
        .unwrap_or(Environment::EMPTY);
    let depth = check.scope_depth(unknown).unwrap_or(0);
    let scope = (0..depth).rev().find_map(|level| {
        let local = check.scope_local(unknown, level)?;
        check.elaboration.locals.get(&local).copied()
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
/// (`unify.rs`, `in_own_scope`); a walk kept to be taken up and a call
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

/// Where a walk stands, besides the binders of its scope: where it
/// stood, how many binders the writer stands under, and whether the
/// parts in work around it (the frames of the context, `context.rs`)
/// are its own or set aside. A walk taken up elsewhere and a
/// member written at the top of a block go there through `elsewhere`
/// alone, which brings all of it back on every path.
pub(crate) struct Surroundings {
    pub(crate) standing: Standing,
    pub(crate) depth: u32,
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
/// answers: the binders it left open in the writer are closed there
/// (`TermBuilder::attach`). O(the binders between the two scopes).
pub(crate) fn elsewhere<'s, T>(
    check: &mut Elaborator<'s>,
    to: Surroundings,
    walk: impl FnOnce(&mut Elaborator<'s>) -> T,
) -> T {
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    let from = (
        run.standing(writer.environment_now()),
        run.of_statement.result_parameters.take(),
    );
    let standing = to.standing;
    run.move_to(standing.scope);
    let detached = writer.detach(to.depth);
    writer.stand_in(luminus_kernel::Fresh::NEW, standing.environment);
    (run.of_statement.self_value, run.of_statement.self_type) =
        (standing.self_value, standing.self_type);
    run.aliases = standing.aliases;
    let parts = match to.parts {
        Parts::Kept => None,
        Parts::Apart => Some(std::mem::take(&mut run.context)),
    };
    let answer = walk(check);
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    if let Some(context) = parts {
        run.context = context;
    }
    writer.attach(detached);
    run.move_to(from.0.scope);
    writer.stand_in(luminus_kernel::Fresh::NEW, from.0.environment);
    (run.of_statement.self_value, run.of_statement.self_type) =
        (from.0.self_value, from.0.self_type);
    run.aliases = from.0.aliases;
    run.of_statement.result_parameters = from.1;
    answer
}

/// Why a part of a definition is not elaborated.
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

impl From<luminus_kernel::Mismatched> for Stop {
    fn from(mismatched: luminus_kernel::Mismatched) -> Self {
        Self::Refusal(mismatched.into())
    }
}

impl From<Wrong> for Stop {
    fn from(wrong: Wrong) -> Self {
        Self::Refusal(Refusal::Wrong(wrong))
    }
}

pub(crate) type Elab<T> = Result<T, Stop>;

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
    /// The local it stands for (`Elaboration::origin_of`).
    origin: Option<Local>,
    /// Whether it is a binding of the source that hides a variable a
    /// loop in work writes (`writes.rs`, `hiding`).
    hides: bool,
}

/// A comparison kept to the end of the block: it waited on the value of
/// a binding decided there (`Elaboration::late`).
pub(crate) struct LateComparison {
    pub(crate) found: Value,
    pub(crate) expected: Value,
    pub(crate) place: Place,
    pub(crate) refined: Option<Refinement>,
}

pub(crate) struct Attempt<'s> {
    kernel: Checkpoint<'s>,
    unknowns: crate::unknowns::Mark,
    logs: crate::logs::Mark,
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

/// The elaboration of one block (the module's header, Lifetimes).
pub(crate) struct Elaboration<'s> {
    pub(crate) statement: Statement<'s>,
    pub(crate) statement_index: u32,
    /// The statements of the file, which a fix may write in front of
    /// (`tags.rs`, the tag of a type of the file).
    pub(crate) statements: &'s [Statement<'s>],
    /// Where the walk last said it stands.
    pub(crate) standing_at: At,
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
    /// The names looked up in other modules, each once.
    names_read: Vec<NameRead>,
    names_seen: Set<(usize, &'s str)>,
    /// The roles read of other modules, each once.
    pub(crate) roles_read: Vec<crate::roles::Role>,
    /// What the block asked of what is outside it beside the reads of
    /// the rules and the names of other modules (`outside.rs`).
    pub(crate) asked: std::cell::RefCell<crate::outside::Asking>,
    /// The parts of members of other blocks the elaborator read itself,
    /// beside those the rules read.
    pub(crate) parts_read: std::cell::RefCell<Vec<crate::names::ReadOf>>,
    /// The roles the block in work plays, each once a statement declared
    /// it and it stood (`definition.rs`, `state_role`).
    pub(crate) roles_in_work: Vec<(crate::roles::Role, Member)>,
    /// The instances the block in work declares, by their slot, each once
    /// its statement declared it (`definition.rs`, `state_instance`).
    pub(crate) instances_in_work: Vec<(crate::names::Slot, Member)>,
    /// The names of the instances of the block in work whose type failed.
    pub(crate) instances_failed: Vec<(&'s str, u32)>,
    /// What the field of the instance at a former holds, once read
    /// (`operators.rs`, `Elaboration::held`): a memo of the run, which
    /// changes no answer.
    pub(crate) held: Map<(crate::names::Key, crate::operators::Held), Option<Held<'s>>>,
    /// Each premise of an instance the table gave, an unknown, with the
    /// unknown the instance was given to and the slot and the type of
    /// that one's goal: the chain of goals (`operators.rs`, `from_table`).
    pub(crate) premises:
        Map<luminus_terms::Unknown, (luminus_terms::Unknown, crate::names::Slot, Value)>,
    /// The role whose expected type the walk reads, where it reads one
    /// (`roles.rs`, `fits_expected`): its names are roles.
    pub(crate) reading_role: Option<crate::roles::Reading>,
    pub(crate) own: Map<&'s str, Own>,
    pub(crate) own_types: Map<Member, Vec<Constructor>>,
    /// Each `type` that nothing binds and mentions no other member of the
    /// block, its former and then its constructors, with the block of its
    /// shape the kernel admitted when it had its last constructor: it is
    /// set apart in that block when the block freezes (`local.rs`,
    /// `unbound_type`).
    pub(crate) shapes: Vec<(Vec<Member>, Arc<Block>)>,
    /// The kernel of the run, which admits the block of each shape as the
    /// `type` that is it is written (`local.rs`, `unbound_type`).
    pub(crate) kernel: &'s mut luminus_kernel::Kernel,
    /// Where each constructor of the block was written.
    pub(crate) fields: Map<Member, Written>,

    pub(crate) scope: Vec<ScopeEntry<'s>>,
    innermost: Map<&'s str, usize>,
    /// The innermost entry of each origin in scope.
    innermost_of: Map<Local, usize>,
    pub(crate) binders: Vec<BinderRecord<'s>>,
    pub(crate) statements_made: u32,
    pub(crate) locals: Map<Local, u32>,

    /// Read through `unknowns`, the one door to it.
    unknowns: Unknowns<'s>,
    /// What the block appends as it goes (`logs.rs`).
    pub(crate) logs: Logs,
    /// The parts in work around the walk (`context.rs`).
    pub(crate) context: Context<'s>,
    /// What lives for the statement in work.
    pub(crate) of_statement: OfStatement<'s>,
    /// Whether the closure of decided equality is asking the arithmetic
    /// of two numbers (`equality.rs`): that hole does not ask the closure
    /// again.
    pub(crate) closing: bool,
    /// What the outermost goal the driver asks may still spend, with
    /// every goal asked while it is: one budget for the whole question
    /// (`deciders.rs`); none where no goal is asked.
    pub(crate) searching: Option<Searching>,
    /// The definition in work ends (`unify.rs`, `finish`): what is still
    /// open now is open for good.
    pub(crate) finishing: bool,
    /// The calls whose rules' conditions are being decided
    /// (`conditional.rs`): a condition asked again under itself, through
    /// the hypotheses that read the same call, is not taken up.
    pub(crate) conditions_asked: Vec<Value>,

    /// The cycles of calls of the block (`termination.rs`).
    pub(crate) cycles: crate::termination::Cycles,
    /// Whether a judgement the kernel makes again refused the block once
    /// its statements were written (`definition.rs`, `judged`).
    pub(crate) refused_for_a_rule: bool,

    pub(crate) places: Vec<Place>,
    /// Where each site was written, for what its levels refuse.
    /// Which sequences written so far have ended, by their serial
    /// (`Writing::serial`), and what a statement reserved in front of a
    /// statement of one gave once its part was walked, for the sequence
    /// to hold when it ends (`front::settle`).
    pub(crate) sequences_ended: Vec<bool>,
    /// The locals the member being written closes over, which its first
    /// binders stand for, and the members the blocks bound by name
    /// (`local.rs`).
    pub(crate) closed: Vec<crate::local::Closed<'s>>,
    pub(crate) local_members: Vec<crate::local::LocalMember<'s>>,
    /// The statements reserved in front whose part is not walked yet,
    /// each with the serial of its sequence and the unknown that names
    /// it: a sequence that ends before one is settled leans on it.
    pub(crate) reservations_open: Vec<(u32, Unknown)>,
    /// The search's index of the log of the count (`tokens/index.rs`).
    pub(crate) index: crate::tokens::index::Index,
    /// The `match`es whose ends meet, in work or decided (`meetings.rs`).
    pub(crate) meetings: Vec<crate::meetings::Meeting<'s>>,
    /// The heads of the loops, in work or decided (`heads.rs`).
    pub(crate) heads: Vec<crate::heads::Head<'s>>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: an end there is reached by no value (`rows.rs`).
    pub(crate) unreached: u32,
    /// The locals of the scope by the locals their types name
    /// (`loops.rs`, `Dependents`).
    pub(crate) dependents: crate::loops::Dependents,
}

/// What lives for the statement in work: `start` makes it anew, so
/// nothing of it outlives its statement.
#[derive(Default)]
pub(crate) struct OfStatement<'s> {
    /// The part in work each block, `match` or loop ends, by its node
    /// (`writes.rs`, `hand_on`).
    pub(crate) ends_at: Map<Node, usize>,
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
    pub(crate) self_closed: Option<Vec<crate::signatures::Item>>,
    /// The binders `self` and the label are applied to first, inside a
    /// function a block binds that is a member of its own (`local.rs`).
    pub(crate) self_value_closed: Option<Vec<crate::signatures::Item>>,
    /// The name with no type that the definition in work mentions, and
    /// where it failed where that is another block.
    pub(crate) mentions_untyped: Option<(&'s str, Option<Failure>)>,
    /// What the statement in work does with its locals (`blocks.rs`,
    /// `uses`), read when first asked.
    pub(crate) uses: Option<crate::blocks::Uses<'s>>,
    /// The body of the function in work, while it is walked.
    pub(crate) body: Option<Node>,
    /// Where each name is written in the statement in work, by the place
    /// of its token, read when first asked (`writes.rs`, `read_after`).
    pub(crate) name_places: Option<crate::writes::NamePlaces<'s>>,
    /// The member whose body the statement in work gives.
    pub(crate) defining: Option<Member>,
}

impl<'s> Elaboration<'s> {
    pub(crate) fn new(
        (statements, statement): (&'s [Statement<'s>], Statement<'s>),
        (names, program): (&'s Names, &'s Program),
        kernel: &'s mut luminus_kernel::Kernel,
    ) -> Self {
        Self {
            kernel,
            program,
            statements,
            alias_versions: vec![PersistentMap::new()],
            aliases: 0,
            names_read: Vec::new(),
            names_seen: Set::default(),
            roles_read: Vec::new(),
            asked: std::cell::RefCell::default(),
            parts_read: std::cell::RefCell::default(),
            roles_in_work: Vec::new(),
            instances_in_work: Vec::new(),
            instances_failed: Vec::new(),
            held: Map::default(),
            premises: Map::default(),
            reading_role: None,
            statement,
            statement_index: 0,
            standing_at: At::Node(statement.root()),
            names,
            own: Map::default(),
            own_types: Map::default(),
            shapes: Vec::new(),
            fields: Map::default(),
            scope: Vec::new(),
            innermost: Map::default(),
            innermost_of: Map::default(),
            binders: Vec::new(),
            statements_made: 0,
            locals: Map::default(),
            unknowns: Unknowns::default(),
            logs: Logs::default(),
            context: Context::default(),
            of_statement: OfStatement::default(),
            closing: false,
            searching: None,
            finishing: false,
            conditions_asked: Vec::new(),
            cycles: crate::termination::Cycles::default(),
            refused_for_a_rule: false,
            places: Vec::new(),
            sequences_ended: Vec::new(),
            closed: Vec::new(),
            local_members: Vec::new(),
            reservations_open: Vec::new(),
            index: crate::tokens::index::Index::default(),
            meetings: Vec::new(),
            heads: Vec::new(),
            unreached: 0,
            dependents: crate::loops::Dependents::default(),
        }
    }

    pub(crate) fn place(&self, at: At) -> Place {
        Place {
            statement: self.statement_index,
            at,
        }
    }

    /// Starts a statement with nothing in scope and nothing waiting,
    /// once the entries the kernel made are taken (`start`).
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
    /// is entered once, under its name, where it is bound (`front.rs`,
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
    /// handed to a join point, a loop or a label (`loops.rs`, `Handed`):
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
            self.binders[binder as usize].hides = true;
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
        match self.scope[at].hidden_origin {
            Some(hidden) => self.innermost_of.insert(local, hidden),
            None => self.innermost_of.remove(&local),
        };
        self.binders[binder as usize].origin = Some(origin);
        self.scope[at].hidden_origin = self.innermost_of.insert(origin, at);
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
                crate::outside::Asking::ask(
                    &self.asked,
                    crate::outside::Asked::Constructors(Arc::clone(block), member),
                );
                crate::outside::constructors(self.names, self.program, block, member)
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
    ) -> Elab<()> {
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

    /// What a name stands for in another module, kept as a lookup the
    /// check of the block depended on.
    pub(crate) fn field(
        &mut self,
        module: &'s Arc<Module>,
        name: &'s str,
    ) -> (Found, Option<&'s Stands>) {
        let (found, stands) = module.field(name);
        if self.names_seen.insert((Arc::as_ptr(module) as usize, name)) {
            self.names_read.push(NameRead {
                module: Arc::clone(module),
                name: name.to_owned(),
                found,
            });
        }
        (found, stands)
    }

    pub(crate) fn names_read(&mut self) -> Vec<NameRead> {
        std::mem::take(&mut self.names_read)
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
impl Leaves for crate::cases::ConstructorHead {}
impl Leaves for crate::roles::Role {}
impl Leaves for Member {}
impl Leaves for &Arc<Block> {}
impl Leaves for luminus_kernel::No {}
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
impl Leaves for crate::deciders::GivenUp {}
impl Leaves for crate::deciders::Unproved {}
impl<R: Leaves> Leaves for crate::deciders::Unanswered<R> {
    fn left(self) -> Self {
        match self {
            Self::Refuted(refuted) => Self::Refuted(refuted.left()),
            other => other,
        }
    }
}
impl Leaves for crate::measure::Down {}
impl Leaves for crate::measure::Step {}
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
/// it up (`stopped`). The one way the elaborator tries something it may
/// take back, but for the places `structure.rs` lists, which hold an
/// attempt open across a loop.
pub(crate) fn attempt<'s, T, L: Leaves>(
    check: &mut Elaborator<'s>,
    body: impl FnOnce(&mut Elaborator<'s>) -> Elab<Tried<T, L>>,
) -> Elab<Tried<T, L>> {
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
pub(crate) fn begin_attempt<'s>(check: &mut Elaborator<'s>) -> Attempt<'s> {
    // What was given before the attempt wakes outside it.
    crate::unknowns::told(check);
    let kernel = check.checkpoint();
    let run = &mut check.elaboration;
    let unknowns = run.unknowns.mark();
    let logs = run.logs.mark();
    Attempt {
        kernel,
        unknowns,
        logs,
    }
}

/// Keeps what was done since an attempt started.
pub(crate) fn keep<'s>(check: &mut Elaborator<'s>, attempt: Attempt<'s>) {
    // What the attempt made is an entry made inside it.
    unknowns(check);
    check.commit(attempt.kernel);
    let run = &mut check.elaboration;
    run.unknowns.keep(attempt.unknowns);
    run.logs.keep(attempt.logs);
}

/// Gives up what was done since an attempt started: the values made, the
/// unknowns solved, the comparisons woken, what was logged, and the
/// binders the writer opened since. So a rule that is a value, which a
/// driver that stopped dropped between two steps, leaves nothing open
/// past the attempt, as a statement that failed leaves nothing past
/// itself (`Elaboration::start`).
pub(crate) fn give_up<'s>(check: &mut Elaborator<'s>, attempt: Attempt<'s>) {
    // What the attempt made is an entry made inside it, given up with it.
    unknowns(check);
    let run = &mut check.elaboration;
    run.unknowns.give_up(attempt.unknowns);
    run.logs.truncate(attempt.logs);
    check.rollback(attempt.kernel);
    // What the attempt read stays read, for the answer that leaves it;
    // an unknown it made is gone with it.
    let made = crate::elaboration::unknowns(check).len();
    check.keep_met_made_before(made);
}

/// Ends an attempt that a stop ended: one that reported its error is
/// kept, so the report stays with the definition that fails; one a rule
/// refused, which no place was blamed for yet, is given up. The stop.
fn stopped<'s>(check: &mut Elaborator<'s>, attempt: Attempt<'s>, stop: Stop) -> Stop {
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

/// Stands under a refinement to take up work left there, and gives back
/// the one to come back to.
pub(crate) fn stand_under(
    check: &mut Elaborator<'_>,
    refined: Option<Refinement>,
) -> Option<Refinement> {
    let from = check.refinement();
    check.refine_to(refined);
    from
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

/// The error of a rule that refused, at the place blamed: its code by the
/// rule, and what it waits on as a thing that cannot be inferred.
pub(crate) fn blame(check: &mut Elaborator<'_>, stop: Stop, at: At) -> Stop {
    let Stop::Refusal(refusal) = stop else {
        return stop;
    };
    let (code, section, message) = match refusal {
        // A rule that meets an unknown where the run can wait keeps its
        // step (`walk.rs`): before the definition ends, one that refused
        // instead is a fault of the compiler, whatever rule it was, and
        // only what is still open at the end cannot be inferred.
        Refusal::Stuck(_) if !check.elaboration.finishing => {
            return check.elaboration.error(
                Code::CompilerFault,
                at,
                Message::new(
                    "this reads what is not known yet, and the compiler did not wait for it: a fault of the compiler",
                ),
            );
        }
        Refusal::Stuck(unknown) => {
            let message = unknowns(check).get(unknown).map_or_else(
                || Message::new("nothing fixes what stands here"),
                |entry| crate::unify::open_message(&entry.role),
            );
            let section = unknowns(check)
                .get(unknown)
                .map_or("syntax.md#application", |entry| {
                    crate::unify::open_section(&entry.role)
                });
            return check
                .elaboration
                .error_found_by(Code::CannotInfer, section, at, message);
        }
        Refusal::Differs(Wrong::Mismatch, differ) => {
            return crate::printer::mismatch(
                check,
                differ.found,
                differ.expected,
                "theory.md#conversion-and-equality",
                at,
            );
        }
        Refusal::Differs(Wrong::Unfitted, differ) => {
            let found = crate::printer::printed(check, differ.found);
            let expected = crate::printer::printed(check, differ.expected);
            let message = Message::new(
                "the checker built a value whose argument is not of the type of its binder: expected `{expected}`, found `{found}`",
            )
            .with("expected", luminus_diagnostics::Value::Text(expected))
            .with("found", luminus_diagnostics::Value::Text(found));
            return check.elaboration.error(Code::CompilerFault, at, message);
        }
        Refusal::Wrong(wrong) | Refusal::Differs(wrong, _) => match wrong {
            Wrong::Bound(budget) => {
                return check.elaboration.error_found_by(
                    Code::BudgetPassed,
                    "errors.md#limits",
                    at,
                    passed("the check", budget),
                );
            }
            Wrong::Mismatch => (Code::TypeMismatch, "theory.md#conversion-and-equality", ""),
            Wrong::Unfitted => {
                return check.elaboration.error(
                    Code::CompilerFault,
                    at,
                    Message::new(
                        "the checker built a value whose argument is not of the type of its binder",
                    ),
                );
            }
            Wrong::NotRefuted => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker wrote a decided hole whose certificate does not refute what it reads",
            ),
            Wrong::Misplaced => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker gave a rule a part walked in another place",
            ),
            Wrong::PartDropped => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker walked a part that no rule took and none gave up",
            ),
            Wrong::LeftOpen => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker left a bracket of the rules open",
            ),
            Wrong::ConstantNotClosed => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker found a constant that is not closed",
            ),
            Wrong::Given(_) => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker gave an unknown a value it may not hold",
            ),
            Wrong::Unread => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker wrote a part of a proof its rule does not read",
            ),
            Wrong::Level => (Code::UniverseCycle, "theory.md#universes", ""),
            Wrong::NotAType => (
                Code::TypeMismatch,
                "theory.md#conversion-and-equality",
                "a type is expected here",
            ),
            Wrong::FunctionUnexpected => (
                Code::TypeMismatch,
                "theory.md#conversion-and-equality",
                "a function stands where no function is expected",
            ),
            Wrong::Kind => (
                Code::TypeMismatch,
                "theory.md#where-marks-are-written",
                "the function is not of the kind of its type",
            ),
            Wrong::Mark => (
                Code::TypeMismatch,
                "theory.md#where-marks-are-written",
                "a binder does not have the mark its type gives it",
            ),
            Wrong::KeyOutOfPlace => (
                Code::MarkDoesNotFit,
                "values.md#constants-and-keys",
                "a key stands among the binders of a definition at the top level or of a declared function, and its type names no binder before it that runs",
            ),
            Wrong::CopyFails(stopped) => crate::copies::error_of(stopped),
            Wrong::InstanceGrows => (
                Code::InstanceGrows,
                "values.md#constants-and-keys",
                "an argument of a key or a `Type` binder grows around its cycle of calls",
            ),
            Wrong::TupleUnexpected => (
                Code::TypeMismatch,
                "syntax.md#application",
                "a tuple stands where no tuple type is expected",
            ),
            Wrong::NotARecord => (
                Code::NoSuchField,
                "memory.md",
                "the type of this value has no fields to read",
            ),
            Wrong::NotAFunction => (Code::CallOfWhatIsNoFunction, "syntax.md#application", ""),
            Wrong::NoCell => (
                Code::NotAPlace,
                "memory.md",
                "an erased or `tracked` field has no cell, and so no address",
            ),
            Wrong::NotAFieldAddress => (
                Code::NoSuchField,
                "memory.md",
                "`field` of `outer` names the address of a field of a record, as `node.link.pointer`, and this is none",
            ),
            Wrong::ArgumentCount | Wrong::BinderCount | Wrong::FieldCount => {
                (Code::WrongNumberOfArguments, "syntax.md#application", "")
            }
            Wrong::NotAnInductive => (Code::MatchOnTypeWithoutConstructors, "syntax.md#match", ""),
            Wrong::BranchCount | Wrong::MissingBranch(_) => {
                (Code::ConstructorHasNoBranch, "syntax.md#match", "")
            }
            Wrong::NeverFits => (
                Code::TypeMismatch,
                "theory.md#conversion-and-equality",
                "no value of this type is of the constructor the pattern names",
            ),
            Wrong::SequenceUnexpected => (
                Code::CannotInfer,
                "syntax.md#application",
                "declare the type of the block",
            ),
            Wrong::Positivity => (Code::NotStrictlyPositive, "syntax.md#inductive-types", ""),
            Wrong::OfItsThreadStored => (Code::OfItsThreadStored, "concurrency.md#invariants", ""),
            Wrong::DoesNotFit => (Code::IntegerLiteralDoesNotFit, "values.md#literals", ""),
            Wrong::NoNumber => (
                Code::TypeMismatch,
                "values.md#literals",
                "a number stands where no number is expected",
            ),
            Wrong::ListUnexpected => (
                Code::TypeMismatch,
                "values.md#literals",
                "a list stands where no list is expected",
            ),
            Wrong::Fault(kind) => (
                crate::usage::code(kind),
                crate::usage::section(kind),
                crate::usage::text(kind),
            ),
            Wrong::Malformed
            | Wrong::HypothesisType
            | Wrong::KnownShape
            | Wrong::NoRule
            | Wrong::NotStatedAsRead
            | Wrong::ProofNotShown
            | Wrong::ActionNotStated
            | Wrong::ActionNotWitnessed
            | Wrong::NewValueInsideExpression
            | Wrong::RecordMatched
            | Wrong::Undeclared
            | Wrong::NotAdmitted
            | Wrong::Recursion
            | Wrong::MayNotEnd
            | Wrong::Position
            | Wrong::FormerType
            | Wrong::CellType
            | Wrong::Cut
            | Wrong::View
            | Wrong::Mend
            | Wrong::Tag
            | Wrong::ConstructorResult => {
                // What refused is the data of the message: no test reads
                // it, and whoever meets the fault starts from it.
                return check.elaboration.error_found_by(
                    Code::CompilerFault,
                    "errors.md#errors",
                    at,
                    Message::new("the checker wrote a term its own rules refuse: {refused}").with(
                        "refused",
                        luminus_diagnostics::Value::Text(format!("{wrong:?}")),
                    ),
                );
            }
        },
    };
    // A cycle of levels is said where the site of the level that cannot
    // stand was written.
    if code == Code::UniverseCycle
        && let Some(blamed) = check.level_blamed()
        && let Some(place) = check
            .sites_made()
            .iter()
            .find(|(site, _)| *site == blamed)
            .and_then(|(_, spot)| crate::names::Place::of_spot(*spot))
    {
        check
            .elaboration
            .logs
            .diagnostics
            .push(Diagnostic::new(code, place, Message::new(message)).found_by(section));
        return Stop::Reported;
    }
    check
        .elaboration
        .error_found_by(code, section, at, Message::new(message))
}

/// The budgets of one question of the driver of deciders, spent by the
/// goal asked and by every goal asked while it is: the questions proof
/// by cases asks (`Limits::splits`, `cases.rs`) and the operations of
/// every search of the arithmetic (`Limits::operations`, `decided.rs`).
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
