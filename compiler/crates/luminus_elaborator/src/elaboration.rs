//! Who runs the rules for a block being written: the builder, the scope,
//! the unknowns and what waits on them.
//!
//! **Lifetimes.** `Elaboration` lives for one block, and holds what lives
//! as long: the writer and what is aligned with it, the scope, what the
//! block read and what it gives. What lives shorter is held apart, each
//! with its own way to end: the unknowns and their trail (`unknowns.rs`),
//! what the block appends, which an attempt drops (`logs.rs`), the parts
//! in work, which nest (`context.rs`), and what lives for one statement
//! (`OfStatement`), which `start` makes anew.
//!
//! **Scope.** The names in scope are a stack of entries, one for each
//! binder open in the builder, and a map from a name to its innermost
//! entry, each entry keeping the one it hides. Entering a binder, leaving
//! one and finding a name are O(1). Every binder that was ever in scope
//! keeps a record: the binder outside it, and when it was opened and
//! closed, as two numbers of one clock. So the scopes of a statement are
//! a tree, of which the stack is one path, and a scope is named by its
//! innermost binder in O(1).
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
//! **The writer.** `Elaboration` is what the kernel's `Check` runs over
//! (`Ck`): it holds the kernel's `Writer`, the builder of the block and
//! the environment of the scope the next node stands in, and writes what
//! the rules write. The rest is what the walk keeps beside it.
//!
//! **Unknowns.** An unknown belongs to the scope it was made in, which it
//! does not copy: it holds the environment of that scope, a frame that
//! exists, and the time of the clock. Whether a variable is in the scope
//! of an unknown is then two comparisons: the variable was opened before
//! the unknown was made and not closed before. A binder entered again
//! keeps the span it was open before, one for each time, and they are
//! looked at only where the last does not answer. So making an unknown is
//! O(1) in time and in space whatever the scope, and writing a solution
//! costs the solution alone (`unify.rs`, `quote.rs`).
//!
//! **Giving up.** An attempt marks the kernel's checkpoint, the unknowns
//! (`unknowns.rs`) and the logs (`logs.rs`), and giving it up takes back
//! all three.
//!
//! **Walking elsewhere.** There is one way to walk elsewhere and come back
//! (`elsewhere`): it enters the other scope and the parts in work there,
//! and closes in the writer what the walk left open
//! (`TermBuilder::attach`), whatever the walk answers.

use std::cell::RefCell;
use std::sync::Arc;

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_kernel::{
    Budget, Check, Checkpoint, Conversion, Environment, KindQuestion, Local, Part, Refinement,
    Refusal, Rules, Run, Symbol, Value, Writer, Writes, Writing, Wrong,
};
use luminus_structures::PersistentMap;
use luminus_syntax::{Node, Statement, Token};
use luminus_terms::{Block, Class, Import, Kind, Member, Site, Target, Term, Unknown};

use crate::context::Context;
use crate::logs::Logs;
use crate::names::{
    At, Constructor, Failure, Found, Module, NameRead, Names, Place, Program, Stands,
};
use crate::unknowns::{Purpose, UnknownEntry, Unknowns, Waiting, Waits};
use luminus_structures::{Map, Set};

pub(crate) type Ck<'s> = Check<'s, Elaboration<'s>>;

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
    check: &mut Ck<'s>,
    to: Surroundings,
    walk: impl FnOnce(&mut Ck<'s>) -> T,
) -> T {
    let run = check.run_mut();
    let from = (run.standing(), run.of_statement.result_parameters.take());
    let standing = to.standing;
    run.move_to(standing.scope);
    let detached = run.writer.detach(to.depth);
    run.writer
        .stand_in(luminus_kernel::Fresh::NEW, standing.environment);
    (run.of_statement.self_value, run.of_statement.self_type) =
        (standing.self_value, standing.self_type);
    run.aliases = standing.aliases;
    let parts = match to.parts {
        Parts::Kept => None,
        Parts::Apart => Some(std::mem::take(&mut run.context)),
    };
    let answer = walk(check);
    let run = check.run_mut();
    if let Some(context) = parts {
        run.context = context;
    }
    run.writer.attach(detached);
    run.move_to(from.0.scope);
    run.writer
        .stand_in(luminus_kernel::Fresh::NEW, from.0.environment);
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
    Refusal(Refusal<Unknown>),
}

impl From<Refusal<Unknown>> for Stop {
    fn from(refusal: Refusal<Unknown>) -> Self {
        Self::Refusal(refusal)
    }
}

impl From<luminus_kernel::Mismatched<Unknown>> for Stop {
    fn from(mismatched: luminus_kernel::Mismatched<Unknown>) -> Self {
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
    pub(crate) local: Value<Unknown>,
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
    pub(crate) local: Value<Unknown>,
    /// The local it stands for (`Run::origin_of`).
    origin: Option<Local<Unknown>>,
    pub(crate) opened: u64,
    pub(crate) closed: Option<u64>,
    /// The last span it was open before this one, where it was entered
    /// again.
    earlier: Option<u32>,
}

/// A span a binder was open before it was entered again, and the span
/// before that one.
struct Span {
    opened: u64,
    closed: u64,
    earlier: Option<u32>,
}

/// A comparison kept to the end of the block: it waited on the value of
/// a binding decided there (`Elaboration::late`).
pub(crate) struct LateComparison {
    pub(crate) found: Value<Unknown>,
    pub(crate) expected: Value<Unknown>,
    pub(crate) place: Place,
    pub(crate) refined: Option<Refinement<Unknown>>,
}

pub(crate) struct Attempt<'s> {
    kernel: Checkpoint<'s, Unknown, Option<Place>>,
    unknowns: crate::unknowns::Mark,
    logs: crate::logs::Mark,
    /// How many inversions were met: those met since name values the
    /// attempt made.
    inversions: usize,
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
    /// The block written, and the environment of the scope the next
    /// node stands in.
    pub(crate) writer: Writer,
    pub(crate) statement: Statement<'s>,
    pub(crate) statement_index: u32,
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
    pub(crate) premises: Map<
        luminus_terms::Unknown,
        (
            luminus_terms::Unknown,
            crate::names::Slot,
            Value<luminus_terms::Unknown>,
        ),
    >,
    /// The role whose expected type the walk reads, where it reads one
    /// (`roles.rs`, `fits_expected`): its names are roles.
    pub(crate) reading_role: Option<crate::roles::Reading>,
    imported: Vec<(&'s Arc<Block>, Member)>,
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
    innermost_of: Map<Local<Unknown>, usize>,
    pub(crate) binders: Vec<BinderRecord<'s>>,
    spans: Vec<Span>,
    pub(crate) statements_made: u32,
    pub(crate) locals: Map<Local<Unknown>, u32>,

    clock: u64,

    pub(crate) unknowns: Unknowns<'s>,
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
    /// Each `match` on an unknown a comparison met against a value written
    /// with a constructor, with that value: what the comparison inverts
    /// once the rules give it back (`unify.rs`, `inverted`).
    pub(crate) inversions: Vec<(Unknown, Value<Unknown>, Value<Unknown>)>,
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
    pub(crate) conditions_asked: Vec<Value<Unknown>>,

    /// The cycles of calls of the block (`termination.rs`).
    pub(crate) cycles: crate::termination::Cycles,

    pub(crate) places: Vec<Place>,
    /// Where each site was written, for what its levels refuse.
    pub(crate) site_places: Vec<(Site, Place)>,
    /// The mention of the lemma of each rule of computation a comparison
    /// read, by the address of its block and its member.
    rule_mentions: Map<(usize, Member), Term>,

    reads: RefCell<Reads<'s>>,

    /// The refinement in force, as the rules last told the walk
    /// (`sync_refinement`).
    pub(crate) refined: Option<Refinement<Unknown>>,
    /// The two types the last comparison of a type found with a type
    /// expected found to differ, to name where a bare mismatch is blamed
    /// (`Run::fitted`); none once an attempt is given up.
    pub(crate) differ: Option<luminus_kernel::Differ<Unknown>>,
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
    /// The `match`es whose ends meet, in work or decided (`meetings.rs`).
    pub(crate) meetings: Vec<crate::meetings::Meeting<'s>>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: an end there is reached by no value (`rows.rs`).
    pub(crate) unreached: u32,
    /// The locals of the scope by the locals their types name
    /// (`loops.rs`, `Dependents`).
    pub(crate) dependents: crate::loops::Dependents,
    /// The members decided while the block is written: an action by its
    /// type, or an erased function, which is none.
    pub(crate) decided: Map<Member, bool>,
}

/// What lives for the statement in work: `start` makes it anew, so
/// nothing of it outlives its statement.
#[derive(Default)]
pub(crate) struct OfStatement<'s> {
    /// The part in work each block, `match` or loop ends, by its node
    /// (`loops.rs`, `hand_on`).
    pub(crate) ends_at: Map<Node, usize>,
    /// The `type` whose constructors are being written.
    pub(crate) forming: Option<Member>,
    /// Where the binders of the function type whose result is written
    /// next start in the scope: a bare name of that result names one.
    pub(crate) result_parameters: Option<usize>,
    /// Each `_` of the signatures in work that is a binder with no name:
    /// its node, the level of its binder and its variable.
    pub(crate) signature_holes: Vec<(Node, u32, Local<Unknown>)>,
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
    /// of its token, read when first asked (`loops.rs`, `read_after`).
    pub(crate) name_places: Option<crate::loops::NamePlaces<'s>>,
    /// The member whose body the statement in work gives.
    pub(crate) defining: Option<Member>,
}

#[derive(Default)]
struct Reads<'s> {
    seen: Set<(usize, Member, Part)>,
    order: Vec<(&'s Arc<Block>, Member, Part)>,
}

impl<'s> Elaboration<'s> {
    pub(crate) fn new(
        statement: Statement<'s>,
        (names, program): (&'s Names, &'s Program),
        kernel: &'s mut luminus_kernel::Kernel,
    ) -> Self {
        Self {
            kernel,
            program,
            alias_versions: vec![PersistentMap::new()],
            aliases: 0,
            names_read: Vec::new(),
            names_seen: Set::default(),
            roles_read: Vec::new(),
            roles_in_work: Vec::new(),
            instances_in_work: Vec::new(),
            instances_failed: Vec::new(),
            held: Map::default(),
            premises: Map::default(),
            reading_role: None,
            writer: Writer::new(),
            statement,
            statement_index: 0,
            standing_at: At::Node(statement.root()),
            names,
            imported: Vec::new(),
            own: Map::default(),
            own_types: Map::default(),
            shapes: Vec::new(),
            refined: None,
            differ: None,
            fields: Map::default(),
            scope: Vec::new(),
            innermost: Map::default(),
            innermost_of: Map::default(),
            binders: Vec::new(),
            spans: Vec::new(),
            statements_made: 0,
            locals: Map::default(),
            clock: 0,
            unknowns: Unknowns::default(),
            logs: Logs::default(),
            context: Context::default(),
            of_statement: OfStatement::default(),
            closing: false,
            inversions: Vec::new(),
            searching: None,
            finishing: false,
            conditions_asked: Vec::new(),
            cycles: crate::termination::Cycles::default(),
            places: Vec::new(),
            site_places: Vec::new(),
            rule_mentions: Map::default(),
            reads: RefCell::default(),
            sequences_ended: Vec::new(),
            closed: Vec::new(),
            local_members: Vec::new(),
            reservations_open: Vec::new(),
            meetings: Vec::new(),
            unreached: 0,
            dependents: crate::loops::Dependents::default(),
            decided: Map::default(),
        }
    }

    fn tick(&mut self) -> u64 {
        self.clock += 1;
        self.clock
    }

    pub(crate) fn place(&self, at: At) -> Place {
        Place {
            statement: self.statement_index,
            at,
        }
    }

    /// Starts a statement with nothing in scope and nothing waiting.
    pub(crate) fn start(&mut self, statement: Statement<'s>, index: u32) {
        self.statement = statement;
        self.statement_index = index;
        // The binders a failed statement left open are given up.
        drop(self.writer.detach(0));
        self.leave(0);
        self.alias_versions.truncate(1);
        self.aliases = 0;
        self.writer
            .stand_in(luminus_kernel::Fresh::NEW, Environment::EMPTY);
        self.unknowns.start();
        self.finishing = false;
        self.logs.kept_decisions.clear();
        self.logs.fueled.clear();
        self.logs.fuel_makers.clear();
        self.context = Context::default();
        self.of_statement = OfStatement::default();
    }

    /// Brings a binder into scope, the innermost. O(1).
    pub(crate) fn enter(&mut self, name: Option<&'s str>, local: Value<Unknown>) {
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
        local: Value<Unknown>,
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
        local: Value<Unknown>,
        mark: Option<Class>,
        origin: Local<Unknown>,
    ) {
        self.enter_for(name, local, mark, Some(origin));
    }

    fn enter_for(
        &mut self,
        name: Option<&'s str>,
        local: Value<Unknown>,
        mark: Option<Class>,
        origin: Option<Local<Unknown>>,
    ) {
        if let Value::Local(local) = local {
            assert!(
                self.locals
                    .get(&local)
                    .is_none_or(|&binder| self.binders[binder as usize].closed.is_some()),
                "a local is entered once while it is in scope"
            );
        }
        let opened = self.tick();
        let binder = self.binders.len() as u32;
        self.binders.push(BinderRecord {
            name,
            level: self.scope.len() as u32,
            mark,
            parent: self.scope.last().map(|entry| entry.binder),
            local,
            origin,
            opened,
            closed: None,
            earlier: None,
        });
        if let Value::Local(local) = local {
            self.locals.insert(local, binder);
        }
        self.push_entry(name, local, binder);
    }

    /// Pushes the entry of a binder, under its name and its origin.
    fn push_entry(&mut self, name: Option<&'s str>, local: Value<Unknown>, binder: u32) {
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
    pub(crate) fn named_local(&self, local: Local<Unknown>) -> &str {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].name)
            .or_else(|| self.logs.as_written.get(&local).map(String::as_str))
            .unwrap_or("_")
    }

    /// The name a local was bound by and its place in the scope, where
    /// its binder is in scope. O(1).
    pub(crate) fn bound_as(&self, local: Local<Unknown>) -> Option<(&'s str, usize)> {
        let record = &self.binders[*self.locals.get(&local)? as usize];
        let level = record.level as usize;
        let in_scope = self
            .scope
            .get(level)
            .is_some_and(|entry| entry.local == Value::Local(local));
        let name = record.name?;
        in_scope.then_some((name, level))
    }

    pub(crate) fn origin_of(&self, local: Local<Unknown>) -> Local<Unknown> {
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

    /// The innermost local in scope that stands for an origin, with its
    /// place in the scope. O(1).
    pub(crate) fn standing_for(&self, origin: Local<Unknown>) -> Option<(usize, Local<Unknown>)> {
        let at = *self.innermost_of.get(&origin)?;
        match self.scope[at].local {
            Value::Local(local) => Some((at, local)),
            _ => None,
        }
    }

    /// The mark the binder of a local writes, where it is in scope.
    pub(crate) fn mark_of_local(&self, local: Local<Unknown>) -> Option<Class> {
        self.locals
            .get(&local)
            .and_then(|&binder| self.binders[binder as usize].mark)
    }

    /// Takes out of scope every binder past the outermost `depth`. O(1)
    /// for each.
    pub(crate) fn leave(&mut self, depth: usize) {
        while self.scope.len() > depth {
            let closed = self.tick();
            let entry = self.scope.pop().expect("the scope is deeper");
            self.binders[entry.binder as usize].closed = Some(closed);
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

    /// Where the walk stands now.
    pub(crate) fn standing(&self) -> Standing {
        Standing {
            scope: self.here(),
            environment: self.writer.environment_now(),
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
            let opened = self.tick();
            let record = &mut self.binders[binder as usize];
            if let Some(closed) = record.closed.take() {
                self.spans.push(Span {
                    opened: record.opened,
                    closed,
                    earlier: record.earlier,
                });
                record.earlier = Some(self.spans.len() as u32 - 1);
            }
            record.opened = opened;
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

    /// Notes an unknown the writer made in the scope now: it is to be
    /// filled before its statement ends.
    fn noted(&mut self, unknown: Unknown, type_: Value<Unknown>, place: Place, role: Purpose) {
        let entry = self.entry(unknown, Some(type_), place, role);
        self.unknowns.push(entry, true);
    }

    /// The entry of an unknown made where the walk stands now.
    fn entry(
        &mut self,
        unknown: Unknown,
        type_: Option<Value<Unknown>>,
        place: Place,
        role: Purpose,
    ) -> UnknownEntry {
        UnknownEntry {
            unknown,
            role,
            type_,
            standing: self.standing(),
            made: self.tick(),
            place,
            dead: false,
            computed: false,
            refined: self.refined,
        }
    }

    /// Whether a binder is in the scope of an unknown.
    pub(crate) fn sees(&self, unknown: Unknown, binder: u32) -> bool {
        let made = self.unknowns.entry(unknown).made;
        let record = &self.binders[binder as usize];
        if record.opened < made {
            return record.closed.is_none_or(|closed| closed > made);
        }
        let mut earlier = record.earlier;
        while let Some(span) = earlier {
            let span = &self.spans[span as usize];
            if span.opened < made {
                return span.closed > made;
            }
            earlier = span.earlier;
        }
        false
    }

    /// Whether the scope of `inner` is that of `outer` or goes on from it.
    pub(crate) fn within(&self, outer: Unknown, inner: Unknown) -> bool {
        self.unknowns
            .entry(outer)
            .standing
            .scope
            .is_none_or(|top| self.sees(inner, top))
    }

    /// Whether the scope of an unknown is the scope as it is now, or one
    /// it goes on from.
    pub(crate) fn open(&self, unknown: Unknown) -> bool {
        self.unknowns
            .entry(unknown)
            .standing
            .scope
            .is_none_or(|top| self.binders[top as usize].closed.is_none())
    }

    /// What a mention of a member of another block names.
    pub(crate) fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target {
        let target = self.writer.import(block, member);
        if let Target::Imported(import) = target
            && import.index() == self.imported.len()
        {
            self.imported.push((block, member));
        }
        target
    }

    /// The constructors of a `type`, where the member is one.
    pub(crate) fn constructors(
        &self,
        block: Option<&Arc<Block>>,
        member: Member,
    ) -> Option<&[Constructor]> {
        match block {
            None => self.own_types.get(&member),
            Some(block) => {
                let address = Arc::as_ptr(block) as usize;
                let names = match self.program.home(address) {
                    Some(module) => &module.names,
                    None => self.names,
                };
                let key = (address, member);
                names.types.get(&key).or_else(|| {
                    // A shape of another module, which no module holds.
                    let module = self.program.shape(address)?;
                    module.names.types.get(&key)
                })
            }
        }
        .map(Vec::as_slice)
    }

    /// The mention of a member of another block that the block states
    /// it read beside its terms (`Block::rules`), once for each member,
    /// at a site of its own where that block has levels: it is typed at
    /// its levels where it is read. No term of a member writes the site,
    /// so it is no level a mention of this block reads (`luminus_terms`,
    /// `Levels`).
    pub(crate) fn stated_read(&mut self, block: &'s Arc<Block>, member: Member) -> Term {
        let key = (Arc::as_ptr(block) as usize, member);
        if let Some(mention) = self.rule_mentions.get(&key) {
            return *mention;
        }
        let target = self.import(block, member);
        let (mention, site) = self.writer.state_read(target, block.has_levels());
        if let Some(site) = site {
            self.site_made(site);
        }
        self.rule_mentions.insert(key, mention);
        mention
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
        Err(self.error(
            Code::NameNotPublic,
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

    pub(crate) fn reads(&self) -> Vec<(&'s Arc<Block>, Member, Part)> {
        self.reads.borrow().order.clone()
    }

    pub(crate) fn error(&mut self, code: Code, at: At, message: Message) -> Stop {
        let place = self.place(at);
        self.logs
            .diagnostics
            .push(Diagnostic::new(code, place, message));
        Stop::Reported
    }
}

impl<'s> Run<'s> for Elaboration<'s> {
    type Extensions = luminus_kernel::Extensions;
    type Unknown = Unknown;
    /// None before the first place is said.
    type Place = Option<Place>;
    type Root = Writer;
    type Writing = Writer;

    fn root(&self) -> &Writer {
        &self.writer
    }

    fn writing(&mut self) -> &mut Writer {
        &mut self.writer
    }

    fn level_of(&self, local: Local<Unknown>, seen_from: Option<Unknown>) -> Option<u32> {
        let binder = *self.locals.get(&local)?;
        let record = self.binders[binder as usize];
        let seen = match seen_from {
            None => record.closed.is_none(),
            Some(unknown) => self.sees(unknown, binder),
        };
        seen.then_some(record.level)
    }

    fn written_back(
        check: &mut Ck<'s>,
        value: Value<Unknown>,
        type_: Value<Unknown>,
        naming: &[(Local<Unknown>, u32)],
    ) -> Result<Term, Refusal<Unknown>> {
        check.stated_value(value, type_, naming)
    }

    fn unknown_type(&self, unknown: Unknown) -> Option<Value<Unknown>> {
        self.unknowns.get(unknown).and_then(|entry| entry.type_)
    }

    fn site_made(&mut self, site: Site) {
        self.site_places.push((site, self.place(self.standing_at)));
    }

    fn made(&mut self, unknown: Unknown, type_: Value<Unknown>) {
        let place = self.place(self.standing_at);
        let entry = self.entry(unknown, Some(type_), place, Purpose::Made);
        self.unknowns.push(entry, false);
    }

    fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.imported[import.index()]
    }

    fn solution(&self, unknown: Unknown) -> Option<Term> {
        self.writer.solution(unknown)
    }

    fn solved(&self) -> u64 {
        self.unknowns.solved()
    }

    fn acts(&self, member: Member) -> Option<bool> {
        self.decided.get(&member).copied()
    }

    fn whole(&self, member: Member) -> bool {
        self.cycles.whole(member)
    }

    fn former_whole(&self, member: Member) -> bool {
        self.of_statement.forming != Some(member)
    }

    fn fitted(check: &mut Ck<'s>, differ: Option<luminus_kernel::Differ<Unknown>>) {
        check.run_mut().differ = differ;
    }

    fn comparison_stuck(
        check: &mut Ck<'s>,
        found: Value<Unknown>,
        expected: Value<Unknown>,
        on: Unknown,
    ) -> Result<(), Refusal<Unknown>> {
        crate::unify::comparison_stuck(check, found, expected, on)
    }

    fn kind_unknown(&mut self) -> Option<Unknown> {
        let unknown = self.writer.kind_unknown();
        let place = self.place(self.standing_at);
        let entry = self.entry(unknown, None, place, Purpose::Kind);
        self.unknowns.push(entry, false);
        Some(unknown)
    }

    fn kind_found(&self, unknown: Unknown) -> Option<(Kind, bool)> {
        let kind = self.writer.kind_found(unknown)?;
        Some((kind, !self.unknowns.kind_least(unknown)))
    }

    fn kind_stands(&mut self, unknown: Unknown, kind: Kind, last: bool) {
        let before = self.kind_found(unknown);
        if before == Some((kind, last)) {
            return;
        }
        self.unknowns
            .kind_stands(&mut self.writer, unknown, kind, last, before);
    }

    fn kind_waits(&mut self, question: KindQuestion<Unknown>, on: Unknown) {
        let place = self.unknowns.entry(question.unknown()).place;
        let refined = self.refined;
        self.unknowns
            .wait_new(on, Waiting::new(Waits::Kind(question), place, refined));
    }

    fn rules(&self, head: Symbol) -> Option<&'s Rules> {
        let names: &'s Names = self.names;
        let program: &'s Program = self.program;
        // A head of the block in work or of the file is read by the
        // rules of the lemmas before this block; any other by those of
        // its module, which are all the rules on it.
        if head.block() == 0 || names.holds(head.block()) {
            (!names.rules.is_empty()).then_some(&names.rules)
        } else {
            program.rules(head)
        }
    }

    fn any_rules(&self) -> bool {
        !self.names.rules.is_empty() || self.names.rules_below()
    }

    fn stated(
        &mut self,
        stating: luminus_terms::Stating,
        named: Option<(&'s Arc<Block>, Member)>,
    ) -> Option<Term> {
        // The lemma of a rule names itself; any other read is of the member
        // of the role the rule asks for. The kernel reads what is stated
        // and nothing else.
        if let (luminus_terms::Stating::Rule, Some((block, member))) = (stating, named) {
            return Some(self.stated_read(block, member));
        }
        // The instance of a judgment at a former, from the table of
        // instances at the slot of the judgment's role and the former.
        if let (luminus_terms::Stating::Instance(judgment), Some((block, former))) =
            (stating, named)
        {
            let role = crate::roles::Role::of_judgment(judgment)?;
            let (trait_block, trait_member) = self.role(role)?;
            let slot = (
                (Arc::as_ptr(trait_block) as usize, trait_member),
                (Arc::as_ptr(block) as usize, former),
            );
            return match self.instance(slot) {
                crate::operators::InTable::Declared(Some(block), member) => {
                    Some(self.stated_read(block, member))
                }
                // An instance whose declaration failed may be the one:
                // what asks rests on it, as at the table's stage.
                crate::operators::InTable::RestsOn(name, failure) => {
                    crate::resolve::untyped(self, name, failure);
                    None
                }
                _ => None,
            };
        }
        // The instance of `View` at a former, from the table at the slot
        // of the role `View` and the former.
        if let (luminus_terms::Stating::View, Some((block, former))) = (stating, named) {
            let (trait_block, trait_member) = self.role(crate::roles::Role::View)?;
            let slot = (
                (Arc::as_ptr(trait_block) as usize, trait_member),
                (Arc::as_ptr(block) as usize, former),
            );
            return match self.instance(slot) {
                crate::operators::InTable::Declared(Some(block), member) => {
                    Some(self.stated_read(block, member))
                }
                _ => None,
            };
        }
        let role = self.stating_role(stating, named)?;
        let (block, member) = self.role(role)?;
        Some(self.stated_read(block, member))
    }

    fn decided(&self, leaned: crate::front::Leaned) -> Option<bool> {
        crate::front::decided(self.logs.reserved.map(), leaned, |member| self.acts(member))
    }

    fn leans(&mut self, leaned: crate::front::Leaned, place: Option<Place>) {
        let place = place.unwrap_or_else(|| self.place(self.standing_at));
        self.logs.leans.push((leaned, place));
    }

    fn read(&self, block: &'s Arc<Block>, member: Member, part: Part) {
        let mut reads = self.reads.borrow_mut();
        if reads
            .seen
            .insert((Arc::as_ptr(block) as usize, member, part))
        {
            reads.order.push((block, member, part));
        }
    }

    fn flexible(
        check: &mut Ck<'s>,
        unknown: Unknown,
        flexible: Value<Unknown>,
        other: Value<Unknown>,
    ) -> Result<Conversion<Unknown>, Wrong> {
        crate::unify::flexible(check, unknown, flexible, other)
    }

    fn content_of(
        check: &mut Ck<'s>,
        held: Value<Unknown>,
    ) -> Result<Option<Value<Unknown>>, Wrong> {
        role_applied(check, crate::roles::Role::Content, &[held])
    }

    fn cells_of(check: &mut Ck<'s>, held: Value<Unknown>) -> Result<Option<Value<Unknown>>, Wrong> {
        let Some(content) = Self::content_of(check, held)? else {
            return Ok(None);
        };
        role_applied(check, crate::roles::Role::List, &[content])
    }
}

/// The member that plays a role applied to values by the rule of a call,
/// for a rule that asks the run for it; none where the run plays no such
/// role. The binders these roles take are types, so nothing waits there.
fn role_applied(
    check: &mut Ck<'_>,
    role: crate::roles::Role,
    values: &[Value<Unknown>],
) -> Result<Option<Value<Unknown>>, Wrong> {
    let Some((block, member)) = check.run_mut().role(role) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    match check.applied(luminus_kernel::Callee::Member(target), values) {
        Ok((value, _)) => Ok(Some(value)),
        Err(Refusal::Wrong(wrong)) => Err(wrong),
        Err(Refusal::Stuck(_)) => Err(Wrong::Malformed),
    }
}

impl<'s> Writes<'s> for Elaboration<'s> {
    fn home(&self, unknown: Unknown) -> Environment {
        self.unknowns.entry(unknown).standing.environment
    }

    fn within(&self, outer: Unknown, inner: Unknown) -> bool {
        Elaboration::within(self, outer, inner)
    }

    fn open(&self, unknown: Unknown) -> bool {
        Elaboration::open(self, unknown)
    }

    fn made_beside(&mut self, unknown: Unknown, other: Unknown, type_: Value<Unknown>) {
        let entry = self.unknowns.entry(other);
        let entry = UnknownEntry {
            unknown,
            role: Purpose::Made,
            type_: Some(type_),
            standing: entry.standing,
            made: entry.made,
            place: entry.place,
            dead: false,
            computed: entry.computed,
            refined: self.refined,
        };
        self.unknowns.push(entry, false);
    }

    fn now_solved(&mut self, unknown: Unknown) {
        self.unknowns.woken(unknown);
    }

    fn made_here(&mut self, unknown: Unknown, type_: Value<Unknown>) {
        let place = self.place(self.standing_at);
        self.noted(unknown, type_, place, Purpose::Made);
    }

    fn stands_for(
        check: &mut Ck<'s>,
        written: Value<Unknown>,
        value: Value<Unknown>,
    ) -> Result<(), Refusal<Unknown>> {
        crate::unify::fits_or_waits(check, written, value)
    }

    fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target {
        Elaboration::import(self, block, member)
    }

    type Trial = Attempt<'s>;

    fn attempt(check: &mut Ck<'s>) -> Attempt<'s> {
        begin_attempt(check)
    }

    fn keep(check: &mut Ck<'s>, trial: Attempt<'s>) {
        keep(check, trial);
    }

    fn give_up(check: &mut Ck<'s>, trial: Attempt<'s>) {
        give_up(check, trial);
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
/// `Unknown` may leave: one the attempt made is dead, never released, so
/// what reads it reads that it is gone. Implemented here alone, each for
/// a type that holds no value (`structure.rs`, `DECIDERS`).
pub(crate) trait Leaves {}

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
impl<T: Leaves> Leaves for Option<T> {}
impl<T: Leaves> Leaves for Vec<T> {}
impl<A: Leaves, B: Leaves> Leaves for (A, B) {}
impl<U: Leaves> Leaves for Conversion<U> {}
impl Leaves for crate::deciders::GivenUp {}
impl Leaves for crate::deciders::Unproved {}
impl Leaves for crate::deciders::Unanswered {}
impl Leaves for crate::measure::Down {}
impl Leaves for crate::measure::Step {}
impl Leaves for Stop {}
impl Leaves for Refusal<Unknown> {}
impl Leaves for Wrong {}
impl<T: Leaves, E: Leaves> Leaves for Result<T, E> {}

/// Runs `body` as an attempt: what it does is kept where it answers
/// `Kept`, and taken back where it answers `GivenUp`, which is all that
/// leaves it (`Leaves`). A diagnostic reported keeps it; a refusal gives
/// it up (`stopped`). The one way the elaborator tries something it may
/// take back, but for the places `structure.rs` lists, which hold an
/// attempt open across a loop.
pub(crate) fn attempt<'s, T, L: Leaves>(
    check: &mut Ck<'s>,
    body: impl FnOnce(&mut Ck<'s>) -> Elab<Tried<T, L>>,
) -> Elab<Tried<T, L>> {
    let trial = begin_attempt(check);
    match body(check) {
        Ok(Tried::Kept(kept)) => {
            keep(check, trial);
            Ok(Tried::Kept(kept))
        }
        Ok(Tried::GivenUp(left)) => {
            give_up(check, trial);
            Ok(Tried::GivenUp(left))
        }
        Err(stop) => Err(stopped(check, trial, stop)),
    }
}

/// Marks the state of the check, of the unknowns and of the logs, to
/// come back to.
pub(crate) fn begin_attempt<'s>(check: &mut Ck<'s>) -> Attempt<'s> {
    let kernel = check.checkpoint();
    let run = check.run_mut();
    let unknowns = run.unknowns.mark();
    let logs = run.logs.mark();
    let inversions = run.inversions.len();
    Attempt {
        kernel,
        unknowns,
        logs,
        inversions,
    }
}

/// Keeps what was done since an attempt started.
pub(crate) fn keep<'s>(check: &mut Ck<'s>, attempt: Attempt<'s>) {
    check.commit(attempt.kernel);
    let run = check.run_mut();
    run.unknowns.keep(attempt.unknowns);
    run.logs.keep(attempt.logs);
}

/// Gives up what was done since an attempt started: the values made, the
/// unknowns solved, the comparisons woken, and what was logged.
pub(crate) fn give_up<'s>(check: &mut Ck<'s>, attempt: Attempt<'s>) {
    let run = check.run_mut();
    // Its values may be among those the attempt made.
    run.differ = None;
    run.unknowns.give_up(&mut run.writer, attempt.unknowns);
    run.logs.truncate(attempt.logs);
    run.inversions.truncate(attempt.inversions);
    check.rollback(attempt.kernel);
    // What the attempt read stays read, for the answer that leaves it;
    // an unknown it made is gone with it.
    let made = check.run().unknowns.len();
    check.keep_met(|unknown| unknown.index() < made);
}

/// Ends an attempt that a stop ended: one that reported its error is
/// kept, so the report stays with the definition that fails; one a rule
/// refused, which no place was blamed for yet, is given up. The stop.
fn stopped<'s>(check: &mut Ck<'s>, attempt: Attempt<'s>, stop: Stop) -> Stop {
    match stop {
        Stop::Reported => keep(check, attempt),
        Stop::Refusal(_) => give_up(check, attempt),
    }
    stop
}

/// The place of a node, and of a token.
pub(crate) fn node(node: Node) -> At {
    At::Node(node)
}

pub(crate) fn token(token: Token) -> At {
    At::Token(token)
}

/// Tells the walk the refinement in force: an unknown made from here on
/// is made under it.
pub(crate) fn sync_refinement(check: &mut Ck<'_>) {
    check.run_mut().refined = check.refinement();
}

/// Stands under a refinement to take up work left there, and gives back
/// the one to come back to.
pub(crate) fn stand_under(
    check: &mut Ck<'_>,
    refined: Option<Refinement<Unknown>>,
) -> Option<Refinement<Unknown>> {
    let from = check.refinement();
    check.refine_to(refined);
    sync_refinement(check);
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
pub(crate) fn blame(check: &mut Ck<'_>, stop: Stop, at: At) -> Stop {
    let Stop::Refusal(refusal) = stop else {
        return stop;
    };
    let (code, message) = match refusal {
        // A rule that meets an unknown where the run can wait keeps its
        // step (`walk.rs`): before the definition ends, one that refused
        // instead is a fault of the compiler, whatever rule it was, and
        // only what is still open at the end cannot be inferred.
        Refusal::Stuck(_) if !check.run().finishing => {
            return check.run_mut().error(
                Code::CompilerFault,
                at,
                Message::new(
                    "this reads what is not known yet, and the compiler did not wait for it: a fault of the compiler",
                ),
            );
        }
        Refusal::Stuck(unknown) => {
            let run = check.run_mut();
            let message = run.unknowns.get(unknown).map_or_else(
                || Message::new("nothing fixes what stands here"),
                |entry| crate::unify::open_message(&entry.role),
            );
            return run.error(Code::CannotInfer, at, message);
        }
        Refusal::Wrong(wrong) => match wrong {
            Wrong::Bound(budget) => {
                return check
                    .run_mut()
                    .error(Code::BudgetPassed, at, passed("the check", budget));
            }
            Wrong::Mismatch => {
                if let Some(differ) = check.run_mut().differ.take() {
                    return crate::printer::mismatch(check, differ.found, differ.expected, at);
                }
                (Code::TypeMismatch, "")
            }
            Wrong::Unfitted => {
                let Some(differ) = check.run_mut().differ.take() else {
                    return check.run_mut().error(
                        Code::CompilerFault,
                        at,
                        Message::new("the checker built a value whose argument is not of the type of its binder"),
                    );
                };
                let found = crate::printer::printed(check, differ.found);
                let expected = crate::printer::printed(check, differ.expected);
                let message = Message::new(
                    "the checker built a value whose argument is not of the type of its binder: expected `{expected}`, found `{found}`",
                )
                .with("expected", luminus_diagnostics::Value::Text(expected))
                .with("found", luminus_diagnostics::Value::Text(found));
                return check.run_mut().error(Code::CompilerFault, at, message);
            }
            Wrong::NotRefuted => (
                Code::CompilerFault,
                "the checker wrote a decided hole whose certificate does not refute what it reads",
            ),
            Wrong::Misplaced => (
                Code::CompilerFault,
                "the checker gave a rule a part walked in another place",
            ),
            Wrong::Unplaced => (
                Code::CompilerFault,
                "the checker walked a part apart and then neither gave it to a rule nor gave it up",
            ),
            Wrong::Unread => (
                Code::CompilerFault,
                "the checker wrote a part of a proof its rule does not read",
            ),
            Wrong::Level => (Code::UniverseCycle, ""),
            Wrong::NotAType => (Code::TypeMismatch, "a type is expected here"),
            Wrong::FunctionUnexpected => (
                Code::TypeMismatch,
                "a function stands where no function is expected",
            ),
            Wrong::Kind => (
                Code::TypeMismatch,
                "the function is not of the kind of its type",
            ),
            Wrong::Mark => (
                Code::TypeMismatch,
                "a binder does not have the mark its type gives it",
            ),
            Wrong::KeyOutOfPlace => (
                Code::MarkDoesNotFit,
                "a key stands among the binders of a definition at the top level or of a declared function, and its type names no binder before it that runs",
            ),
            Wrong::CopyFails => (
                Code::ConstantIsStuck,
                "a copy this definition demands does not give what it owes at its values",
            ),
            Wrong::InstanceGrows => (
                Code::InstanceGrows,
                "an argument of a key or a `Type` binder grows around its cycle of calls",
            ),
            Wrong::TupleUnexpected => (
                Code::TypeMismatch,
                "a tuple stands where no tuple type is expected",
            ),
            Wrong::NotARecord => (
                Code::NoSuchField,
                "the type of this value has no fields to read",
            ),
            Wrong::NotAFunction => (Code::CallOfWhatIsNoFunction, ""),
            Wrong::NoCell => (
                Code::NotAPlace,
                "an erased or `tracked` field has no cell, and so no address",
            ),
            Wrong::NotAFieldAddress => (
                Code::NoSuchField,
                "`field` of `outer` names the address of a field of a record, as `node.link.pointer`, and this is none",
            ),
            Wrong::ArgumentCount | Wrong::BinderCount | Wrong::FieldCount => {
                (Code::WrongNumberOfArguments, "")
            }
            Wrong::NotAnInductive => (Code::MatchOnTypeWithoutConstructors, ""),
            Wrong::BranchCount | Wrong::MissingBranch => (Code::ConstructorHasNoBranch, ""),
            Wrong::NeverFits => (
                Code::TypeMismatch,
                "no value of this type is of the constructor the pattern names",
            ),
            Wrong::SequenceUnexpected => (Code::CannotInfer, "declare the type of the block"),
            Wrong::Positivity => (Code::NotStrictlyPositive, ""),
            Wrong::OfItsThreadStored => (Code::OfItsThreadStored, ""),
            Wrong::DoesNotFit => (Code::IntegerLiteralDoesNotFit, ""),
            Wrong::NoNumber => (
                Code::TypeMismatch,
                "a number stands where no number is expected",
            ),
            Wrong::ListUnexpected => (
                Code::TypeMismatch,
                "a list stands where no list is expected",
            ),
            Wrong::Fault(kind) => (crate::usage::code(kind), crate::usage::text(kind)),
            Wrong::Malformed
            | Wrong::HypothesisType
            | Wrong::KnownShape
            | Wrong::NoRule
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
            | Wrong::Mend
            | Wrong::ConstructorResult => (
                Code::CompilerFault,
                "the checker wrote a term its own rules refuse",
            ),
        },
    };
    check.run_mut().error(code, at, Message::new(message))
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
