//! Who runs the rules for a block being written: the builder, the scope,
//! the unknowns and what waits on them.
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
//! **Giving up.** A comparison that is tried under a checkpoint and given
//! up takes back the unknowns solved since and the lists woken since, from
//! a trail: O(1) for each.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_kernel::{
    Check, Checkpoint, Conversion, Environment, KindQuestion, Local, Part, Reason, Refinement,
    Refusal, Rule, Rules, Run, Symbol, Value, Writer, Writes, Writing, Wrong,
};
use luminus_structures::{PersistentMap, WordBuildHasher};
use luminus_syntax::{Node, Statement, Token};
use luminus_terms::{Block, Class, Import, Kind, Member, Read, Site, Target, Term, Unknown};

use crate::front::Front;
use crate::names::{
    At, Constructor, Found, Module, NameRead, Names, NotChecked, Place, Program, Stands,
};
use crate::walk::Walk;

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
/// parts in work around it (what is bound in front, the loops, the
/// ends) are its own or set aside. A walk taken up elsewhere and a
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
    let from = (run.standing(), run.result_parameters.take());
    let standing = to.standing;
    run.move_to(standing.scope);
    let detached = run.writer.detach(to.depth);
    run.writer
        .stand_in(luminus_kernel::Fresh::NEW, standing.environment);
    (run.self_value, run.self_type) = (standing.self_value, standing.self_type);
    run.aliases = standing.aliases;
    let parts = match to.parts {
        Parts::Kept => None,
        Parts::Apart => Some((
            std::mem::take(&mut run.fronts),
            std::mem::take(&mut run.loops),
            std::mem::take(&mut run.ends),
        )),
    };
    let answer = walk(check);
    let run = check.run_mut();
    if let Some((fronts, loops, ends)) = parts {
        (run.fronts, run.loops, run.ends) = (fronts, loops, ends);
    }
    run.writer.attach(detached);
    run.move_to(from.0.scope);
    run.writer
        .stand_in(luminus_kernel::Fresh::NEW, from.0.environment);
    (run.self_value, run.self_type) = (from.0.self_value, from.0.self_type);
    run.aliases = from.0.aliases;
    run.result_parameters = from.1;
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

/// What an unknown stands for: which stage of the end of its statement
/// fills it, and what is said where nothing does.
#[derive(Clone, Debug)]
pub(crate) enum Role {
    /// The value of a binding the end of the block decides
    /// (`front::decided_late`): no comparison solves it.
    Late,
    /// A `_` of the source. `owed` is the mark and the type of the binder
    /// it is given to, where how that binder holds a value waited on an
    /// unknown: it must not run.
    Hole {
        owed: Option<(Option<Class>, Value<Unknown>)>,
    },
    /// A binder a call leaves out, with its default as a value at that
    /// call. `owed` is as for a hole.
    Binder {
        name: Option<String>,
        default: Option<Value<Unknown>>,
        owed: Option<(Option<Class>, Value<Unknown>)>,
    },
    /// A token a call leaves out, or a `_` given to one: no comparison
    /// solves it, and the search fills it. `later` is where it stands,
    /// where the token found is used.
    Token {
        name: Option<String>,
        later: luminus_kernel::Later<Unknown, Option<Place>>,
    },
    /// One the checker made on the way: the type of a `_`, an unknown of
    /// a shallower scope that another was solved to, a type that is
    /// written later.
    Made,
    /// The term of a part of the source whose walk waits (`walk.rs`).
    Part,
    /// The kind of a function type that is not found yet: no term
    /// mentions it, and the rule that finds kinds answers for it
    /// (`luminus_kernel`, `count.rs`, `kind_of`).
    Kind,
}

pub(crate) struct UnknownEntry {
    pub(crate) unknown: Unknown,
    pub(crate) role: Role,
    /// Its type; none for the kind of a function type, which is no
    /// value.
    pub(crate) type_: Option<Value<Unknown>>,
    /// Where it was made.
    pub(crate) standing: Standing,
    pub(crate) made: u64,
    pub(crate) place: Place,
    /// The first of the comparisons that wait on it.
    pub(crate) waiting: Option<u32>,
    /// It was made by a comparison that was given up.
    pub(crate) dead: bool,
    /// The refinement in force where it was made: a branch entered since
    /// does not solve it with what only that branch knows.
    pub(crate) refined: Option<Refinement<Unknown>>,
}

/// What waits on an unknown, and is taken up when the unknown is solved.
/// A comparison kept to the end of the block: it waited on the value of
/// a binding decided there (`Elaboration::late`).
pub(crate) struct LateComparison {
    pub(crate) found: Value<Unknown>,
    pub(crate) expected: Value<Unknown>,
    pub(crate) place: Place,
    pub(crate) refined: Option<Refinement<Unknown>>,
}

pub(crate) struct Waiting<'s> {
    pub(crate) what: Waits<'s>,
    pub(crate) place: Place,
    /// The refinement in force where it was left: it is taken up under
    /// it.
    pub(crate) refined: Option<Refinement<Unknown>>,
    /// The next one waiting on the same unknown.
    pub(crate) next: Option<u32>,
}

pub(crate) enum Waits<'s> {
    /// A comparison of a type found with the type expected.
    Comparison {
        found: Value<Unknown>,
        expected: Value<Unknown>,
    },
    /// A part of the source whose walk goes on once a type is known.
    Walk(Box<Walk<'s>>),
    /// The kind of a function type, asked again once a class it reads
    /// is known.
    Kind(KindQuestion<Unknown>),
    /// A hole of decided arithmetic, decided again once a hypothesis of
    /// its scope can be read (`decided.rs`, `Asked::Waiting`).
    Decision(Unknown),
    /// Nothing: it was answered, or taken up.
    Done,
}

enum Undo<'s> {
    Solved(Unknown),
    /// A step that waited, answered since, with what it was.
    Settled(u32, Waits<'s>),
    /// The kind an unknown stood for before it was told another.
    Kind(Unknown, Option<(Kind, bool)>),
    Woke(Unknown, Option<u32>),
    Made(Unknown),
}

pub(crate) struct Attempt {
    kernel: Checkpoint,
    trail: usize,
    ready: usize,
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

pub(crate) struct Elaboration<'s> {
    /// The block written, and the environment of the scope the next
    /// node stands in.
    pub(crate) writer: Writer,
    /// How many times an unknown was solved or its solution taken back.
    solved: u64,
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
    names_seen: HashSet<(usize, &'s str)>,
    imported: Vec<(&'s Arc<Block>, Member)>,
    pub(crate) own: HashMap<&'s str, Own>,
    pub(crate) own_types: HashMap<Member, Vec<Constructor>>,
    /// Where each constructor of the block was written.
    pub(crate) fields: HashMap<Member, Written>,

    pub(crate) scope: Vec<ScopeEntry<'s>>,
    /// The cells of the locals with an address in scope, by their
    /// address, which their name stands for (`cells.rs`).
    pub(crate) cells: HashMap<Local<Unknown>, crate::cells::Cell>,
    /// The addresses an access was thawed at for a call that gives it
    /// back, to be frozen again after the statement, with where
    /// (`tokens.rs`, `refrozen`).
    pub(crate) thawed: Vec<(Value<Unknown>, luminus_syntax::Node)>,
    /// The calls whose arguments are walked, innermost last: which of
    /// their binders are given last and what the search found for them
    /// (`tokens.rs`).
    pub(crate) calls: Vec<crate::tokens::CallInWork>,
    /// The fields written of locals with no address (`records.rs`).
    pub(crate) written_fields: Vec<crate::records::Written>,
    /// The statements of the blocks in work whose local has its address
    /// taken after it in its block (`cells.rs`, `address_taken`).
    pub(crate) address_taken: std::collections::HashSet<luminus_syntax::Node>,
    innermost: HashMap<&'s str, usize>,
    /// The innermost entry of each origin in scope.
    innermost_of: HashMap<Local<Unknown>, usize, WordBuildHasher>,
    pub(crate) binders: Vec<BinderRecord<'s>>,
    spans: Vec<Span>,
    /// The statements of blocks whose value is being walked, innermost
    /// last, each by a number of its own.
    pub(crate) statements_open: Vec<u32>,
    pub(crate) statements_made: u32,
    pub(crate) locals: HashMap<Local<Unknown>, u32, WordBuildHasher>,
    /// The part as written that each local bound in front with no name
    /// was bound for, which a message names it by (`front.rs`,
    /// `bound_local`).
    pub(crate) as_written: HashMap<Local<Unknown>, String, WordBuildHasher>,

    clock: u64,

    pub(crate) unknowns: Vec<UnknownEntry>,
    /// The unknowns and the walks that wait which no end of a statement
    /// has looked at yet, in the order they were made: a statement looks
    /// at those made since it began, and takes them off.
    pub(crate) unsettled: Vec<u32>,
    pub(crate) unsettled_walks: Vec<u32>,
    /// Each hole of decided arithmetic that waits on a hypothesis of its
    /// scope, with what it is decided again from (`decided.rs`, `Kept`).
    pub(crate) kept_decisions: HashMap<Unknown, crate::decided::Kept, WordBuildHasher>,
    /// Whether the closure of decided equality is asking the arithmetic
    /// of two numbers (`equality.rs`): that hole does not ask the closure
    /// again.
    pub(crate) closing: bool,
    /// Where the binders of the function type whose result is written
    /// next start in the scope: a bare name of that result names one.
    pub(crate) result_parameters: Option<usize>,
    /// Each `_` of the signatures in work that is a binder with no name:
    /// its node, the level of its binder and its variable.
    pub(crate) signature_holes: Vec<(Node, u32, Local<Unknown>)>,
    pub(crate) waiting: Vec<Waiting<'s>>,
    pub(crate) ready: Vec<u32>,
    trail: Vec<Undo<'s>>,
    attempts: u32,

    /// The cycles of calls of the block (`termination.rs`).
    pub(crate) cycles: crate::termination::Cycles,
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
    /// The name with no type that the definition in work mentions.
    pub(crate) mentions_untyped: Option<&'s str>,

    pub(crate) diagnostics: Vec<Diagnostic<Place>>,
    pub(crate) not_checked: Vec<NotChecked>,
    /// The externals of the block that cross to C (`crossing.rs`).
    pub(crate) symbols: Vec<crate::names::ExternalSymbol>,
    pub(crate) places: Vec<Place>,
    /// Where each site was written, for what its levels refuse.
    pub(crate) site_places: Vec<(Site, Place)>,
    /// The mention of the lemma of each rule of computation a comparison
    /// read, by the address of its block and its member.
    rule_mentions: HashMap<(usize, Member), Term>,

    reads: RefCell<Reads<'s>>,

    /// The refinement in force, as the rules last told the walk
    /// (`sync_refinement`).
    pub(crate) refined: Option<Refinement<Unknown>>,
    /// The type expected of each block being walked, innermost last;
    /// none where nothing is expected of it yet.
    pub(crate) block_types: Vec<Option<Value<Unknown>>>,
    /// Where a part that gives a new value is bound, innermost last
    /// (`front.rs`).
    pub(crate) fronts: Vec<Front<'s>>,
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
    /// The binders `Self` is applied to first, inside a `type` a block
    /// binds.
    pub(crate) self_closed: Option<Vec<crate::expression::Item>>,
    pub(crate) held_late: Vec<(u32, luminus_kernel::Verdict, Vec<crate::front::Leaned>)>,
    /// The statements reserved in front whose part is not walked yet,
    /// each with the serial of its sequence and the unknown that names
    /// it: a sequence that ends before one is settled leans on it.
    pub(crate) reservations_open: Vec<(u32, Unknown)>,
    /// What the part of each statement reserved in front gave once it
    /// was walked, for whatever leaned on the statement
    /// (`front::decided`).
    pub(crate) reserved:
        HashMap<Unknown, (luminus_kernel::Verdict, Vec<crate::front::Leaned>), WordBuildHasher>,
    /// The names each part of the statement in work writes and does not
    /// bind (`blocks.rs`, `writes`), read when first asked.
    pub(crate) writes: Option<std::collections::HashMap<Node, Vec<crate::blocks::Written<'s>>>>,
    /// The parts in work whose ends give what they write
    /// (`loops.rs`), innermost last.
    pub(crate) ends: Vec<crate::loops::Ends<'s>>,
    /// The `match`es whose ends meet, in work or decided (`meetings.rs`).
    pub(crate) meetings: Vec<crate::meetings::Meeting<'s>>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: an end there is reached by no value (`rows.rs`).
    pub(crate) unreached: u32,
    /// The loops in work, innermost last.
    pub(crate) loops: Vec<crate::loops::InWork<'s>>,
    /// The body of the function in work, while it is walked.
    pub(crate) body: Option<Node>,
    /// Where each name is written in the statement in work, by the place
    /// of its token, read when first asked (`loops.rs`, `read_after`).
    pub(crate) name_places: Option<crate::loops::NamePlaces<'s>>,
    /// The functions written in a body that call themselves, in work,
    /// innermost last.
    pub(crate) selves: Vec<crate::loops::Recursive<'s>>,
    /// The fuels of the join points whose bodies are in work
    /// (`measure.rs`).
    pub(crate) fuels: Vec<crate::measure::Fuel>,
    /// Each join point of the definition that has a fuel, with the
    /// position of its fuel binder.
    pub(crate) fueled: Vec<(Local<Unknown>, usize)>,
    /// What the entry of a join point with a fuel passes, at the measure
    /// of the values it calls with: `every_natural_is_accessible`, or the
    /// fuel of an order of measures (`measure.rs`).
    pub(crate) fuel_makers: Vec<(Local<Unknown>, Value<Unknown>)>,
    /// The hypotheses of the scope, by the head of their type
    /// (`unify.rs`, `hypothesis`).
    pub(crate) hypotheses: crate::unify::Hypotheses,
    /// The locals of the scope by the locals their types name
    /// (`loops.rs`, `Dependents`).
    pub(crate) dependents: crate::loops::Dependents,
    /// The unknowns that stand for a kind which is the least so far: it
    /// reads a `type` of the block that lacks constructors, and is
    /// final when the block ends.
    kinds_least: std::collections::HashSet<Unknown, WordBuildHasher>,
    /// The `type` whose constructors are being written.
    pub(crate) forming: Option<Member>,
    /// The types whose class was asked of a rule while another type of
    /// the block lacked constructors, each with the statement and the
    /// place of its name: they are asked again when the block ends.
    pub(crate) formers_owed: Vec<(Member, u32, At)>,
    /// The members decided while the block is written: an action by its
    /// type, or an erased function, which is none.
    pub(crate) decided: HashMap<Member, bool, WordBuildHasher>,
    /// The reasons found for the members that have their bodies.
    pub(crate) reasons: Vec<(Member, Reason)>,
    /// The functions the statement in work wrote as members of their
    /// own, each with its type and its term: they are given their bodies
    /// when the statement stands (`expression.rs`, `lifted`).
    pub(crate) lifted: Vec<(Member, luminus_kernel::Typed<Unknown>)>,
    /// The definitions of the statement in work that may be names the
    /// rules know: each is stated once its cycle of calls is closed,
    /// since what the rules ask of one is asked of its body
    /// (`definition.rs`, `state_known`).
    pub(crate) known_owed: Vec<(&'s str, Member)>,
    /// The places that are refused where a member is an action.
    pub(crate) leans: Vec<(crate::front::Leaned, Place)>,
    /// The bindings that stand for a call only where the members they
    /// lean on are no actions.
    /// The bindings whose values wait for the end of the block, which
    /// decides the members their calls lean on (`front::decided_late`).
    pub(crate) late: Vec<luminus_kernel::Late>,
    /// The comparisons that wait on one of those values at the end of
    /// their statement, asked again when the block ends: what was
    /// compared, where, and the refinement it stood under.
    pub(crate) late_comparisons: Vec<LateComparison>,
    /// The member whose body the statement in work gives.
    pub(crate) defining: Option<Member>,
}

#[derive(Default)]
struct Reads<'s> {
    seen: HashSet<(usize, Member, Part), WordBuildHasher>,
    order: Vec<(&'s Arc<Block>, Member, Part)>,
}

impl<'s> Elaboration<'s> {
    pub(crate) fn new(statement: Statement<'s>, names: &'s Names, program: &'s Program) -> Self {
        Self {
            program,
            alias_versions: vec![PersistentMap::new()],
            aliases: 0,
            names_read: Vec::new(),
            names_seen: HashSet::new(),
            writer: Writer::new(),
            solved: 0,
            statement,
            statement_index: 0,
            standing_at: At::Node(statement.root()),
            names,
            imported: Vec::new(),
            own: HashMap::new(),
            own_types: HashMap::new(),
            refined: None,
            block_types: Vec::new(),
            fields: HashMap::new(),
            scope: Vec::new(),
            cells: HashMap::new(),
            thawed: Vec::new(),
            calls: Vec::new(),
            written_fields: Vec::new(),
            address_taken: std::collections::HashSet::new(),
            innermost: HashMap::new(),
            innermost_of: HashMap::default(),
            binders: Vec::new(),
            spans: Vec::new(),
            statements_open: Vec::new(),
            statements_made: 0,
            locals: HashMap::default(),
            as_written: HashMap::default(),
            clock: 0,
            unknowns: Vec::new(),
            unsettled: Vec::new(),
            unsettled_walks: Vec::new(),
            kept_decisions: HashMap::default(),
            closing: false,
            result_parameters: None,
            signature_holes: Vec::new(),
            waiting: Vec::new(),
            ready: Vec::new(),
            trail: Vec::new(),
            attempts: 0,
            cycles: crate::termination::Cycles::default(),
            self_value: None,
            self_function: None,
            self_label: None,
            self_type: None,
            mentions_untyped: None,
            diagnostics: Vec::new(),
            not_checked: Vec::new(),
            symbols: Vec::new(),
            places: Vec::new(),
            site_places: Vec::new(),
            rule_mentions: HashMap::new(),
            reads: RefCell::default(),
            fronts: Vec::new(),
            sequences_ended: Vec::new(),
            closed: Vec::new(),
            local_members: Vec::new(),
            self_closed: None,
            held_late: Vec::new(),
            reservations_open: Vec::new(),
            reserved: HashMap::default(),
            writes: None,
            ends: Vec::new(),
            meetings: Vec::new(),
            unreached: 0,
            loops: Vec::new(),
            body: None,
            name_places: None,
            selves: Vec::new(),
            fuels: Vec::new(),
            fueled: Vec::new(),
            fuel_makers: Vec::new(),
            hypotheses: crate::unify::Hypotheses::default(),
            dependents: crate::loops::Dependents::default(),
            kinds_least: std::collections::HashSet::default(),
            forming: None,
            formers_owed: Vec::new(),
            decided: HashMap::default(),
            reasons: Vec::new(),
            lifted: Vec::new(),
            known_owed: Vec::new(),
            leans: Vec::new(),
            late: Vec::new(),
            late_comparisons: Vec::new(),
            defining: None,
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
        self.forming = None;
        // The binders a failed statement left open are given up.
        drop(self.writer.detach(0));
        self.leave(0);
        self.alias_versions.truncate(1);
        self.aliases = 0;
        self.writer
            .stand_in(luminus_kernel::Fresh::NEW, Environment::EMPTY);
        self.unsettled.clear();
        self.unsettled_walks.clear();
        self.kept_decisions.clear();
        self.statements_open.clear();
        self.result_parameters = None;
        self.signature_holes.clear();
        self.waiting.clear();
        self.ready.clear();
        self.trail.clear();
        self.attempts = 0;
        self.self_value = None;
        self.self_function = None;
        self.self_type = None;
        self.self_label = None;
        self.mentions_untyped = None;
        self.fronts.clear();
        self.writes = None;
        self.ends.clear();
        self.loops.clear();
        self.body = None;
        self.name_places = None;
        self.selves.clear();
        self.fuels.clear();
        self.fueled.clear();
        self.fuel_makers.clear();
        self.defining = None;
        self.block_types.clear();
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
            .or_else(|| self.as_written.get(&local).map(String::as_str))
            .unwrap_or("_")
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
    pub(crate) fn indexed_standing(&self, indexed: &[u32]) -> usize {
        let mut kept = indexed.len().min(self.scope.len());
        while kept > 0 && self.scope[kept - 1].binder != indexed[kept - 1] {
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
            self_value: self.self_value,
            self_type: self.self_type,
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
    fn noted(&mut self, unknown: Unknown, type_: Value<Unknown>, place: Place, role: Role) {
        let made = self.tick();
        self.unsettled.push(self.unknowns.len() as u32);
        self.unknowns.push(UnknownEntry {
            unknown,
            role,
            type_: Some(type_),
            standing: self.standing(),
            made,
            place,
            waiting: None,
            dead: false,
            refined: self.refined,
        });
        // An attempt given up takes back the unknowns made inside it.
        if self.attempts > 0 {
            self.trail.push(Undo::Made(unknown));
        }
    }

    /// Whether a binder is in the scope of an unknown.
    pub(crate) fn sees(&self, unknown: Unknown, binder: u32) -> bool {
        let made = self.unknowns[unknown.index()].made;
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
        self.unknowns[outer.index()]
            .standing
            .scope
            .is_none_or(|top| self.sees(inner, top))
    }

    /// Whether the scope of an unknown is the scope as it is now, or one
    /// it goes on from.
    pub(crate) fn open(&self, unknown: Unknown) -> bool {
        self.unknowns[unknown.index()]
            .standing
            .scope
            .is_none_or(|top| self.binders[top as usize].closed.is_none())
    }

    /// Wakes what waits on an unknown the writer solved.
    fn woken(&mut self, unknown: Unknown) {
        self.solved += 1;
        let mut next = self.unknowns[unknown.index()].waiting.take();
        if self.attempts > 0 {
            self.trail.push(Undo::Solved(unknown));
            self.trail.push(Undo::Woke(unknown, next));
        }
        while let Some(waiting) = next {
            self.ready.push(waiting);
            next = self.waiting[waiting as usize].next;
        }
    }

    /// Keeps a comparison until an unknown is solved.
    pub(crate) fn wait(&mut self, unknown: Unknown, waiting: u32) {
        let entry = &mut self.unknowns[unknown.index()];
        self.waiting[waiting as usize].next = entry.waiting.replace(waiting);
    }

    /// Marks a step that waited as answered, and gives back what it was.
    /// An attempt given up makes it wait again, as it takes back what the
    /// answer solved: a step answered only inside the attempt is not
    /// lost.
    pub(crate) fn settle(&mut self, kept: u32) -> Waits<'s> {
        let what = std::mem::replace(&mut self.waiting[kept as usize].what, Waits::Done);
        if self.attempts > 0 {
            // A walk taken up is consumed where it is taken up.
            let again = match &what {
                Waits::Comparison { found, expected } => Some(Waits::Comparison {
                    found: *found,
                    expected: *expected,
                }),
                Waits::Kind(question) => Some(Waits::Kind(question.clone())),
                Waits::Decision(hole) => Some(Waits::Decision(*hole)),
                Waits::Walk(_) | Waits::Done => None,
            };
            if let Some(again) = again {
                self.trail.push(Undo::Settled(kept, again));
            }
        }
        what
    }

    fn undo(&mut self, attempt: &Attempt) {
        for undo in self.trail.drain(attempt.trail..).rev() {
            match undo {
                Undo::Solved(unknown) => {
                    self.writer.unsolve(unknown);
                    self.solved += 1;
                }
                Undo::Kind(unknown, before) => {
                    self.writer.find_kind(unknown, before.map(|(kind, _)| kind));
                    match before {
                        Some((_, false)) => self.kinds_least.insert(unknown),
                        _ => self.kinds_least.remove(&unknown),
                    };
                    self.solved += 1;
                }
                Undo::Woke(unknown, waiting) => self.unknowns[unknown.index()].waiting = waiting,
                Undo::Made(unknown) => self.unknowns[unknown.index()].dead = true,
                Undo::Settled(kept, what) => self.waiting[kept as usize].what = what,
            }
        }
        self.ready.truncate(attempt.ready);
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
                names.types.get(&(address, member))
            }
        }
        .map(Vec::as_slice)
    }

    /// The mention of a member of another block that the block states
    /// it read beside its terms (`Block::rules`), once for each member.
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

    /// What a name the language itself stands for is in a module of the
    /// library, whether or not the module exports it, kept as a lookup
    /// as `field` keeps one.
    pub(crate) fn known_field(
        &mut self,
        module: &'s Arc<Module>,
        name: &'s str,
    ) -> Option<&'s Stands> {
        let (found, _) = self.field(module, name);
        match found {
            Found::Absent => None,
            Found::Public | Found::Private => module.known_field(name),
        }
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
        self.diagnostics.push(Diagnostic::new(code, place, message));
        Stop::Reported
    }
}

impl<'s> Run<'s> for Elaboration<'s> {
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
        self.unknowns
            .get(unknown.index())
            .and_then(|entry| entry.type_)
    }

    fn site_made(&mut self, site: Site) {
        self.site_places.push((site, self.place(self.standing_at)));
    }

    fn made(&mut self, unknown: Unknown, type_: Value<Unknown>) {
        let made = self.tick();
        self.unknowns.push(UnknownEntry {
            unknown,
            role: Role::Made,
            type_: Some(type_),
            standing: self.standing(),
            made,
            place: self.place(self.standing_at),
            waiting: None,
            dead: false,
            refined: self.refined,
        });
    }

    fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.imported[import.index()]
    }

    fn solution(&self, unknown: Unknown) -> Option<Term> {
        self.writer.solution(unknown)
    }

    fn solved(&self) -> u64 {
        self.solved
    }

    fn acts(&self, member: Member) -> Option<bool> {
        self.decided.get(&member).copied()
    }

    fn whole(&self, member: Member) -> bool {
        self.cycles.whole(member)
    }

    fn former_whole(&self, member: Member) -> bool {
        self.forming != Some(member)
    }

    fn comparison_stuck(
        check: &mut Ck<'s>,
        found: Value<Unknown>,
        expected: Value<Unknown>,
        on: Unknown,
    ) -> Result<(), Refusal<Unknown>> {
        crate::unify::comparison_waits(check, found, expected, on);
        Ok(())
    }

    fn kind_unknown(&mut self) -> Option<Unknown> {
        let made = self.tick();
        let unknown = self.writer.kind_unknown();
        self.unknowns.push(UnknownEntry {
            unknown,
            role: Role::Kind,
            type_: None,
            standing: self.standing(),
            made,
            place: self.place(self.standing_at),
            waiting: None,
            dead: false,
            refined: self.refined,
        });
        if self.attempts > 0 {
            self.trail.push(Undo::Made(unknown));
        }
        Some(unknown)
    }

    fn kind_found(&self, unknown: Unknown) -> Option<(Kind, bool)> {
        let kind = self.writer.kind_found(unknown)?;
        Some((kind, !self.kinds_least.contains(&unknown)))
    }

    fn kind_stands(&mut self, unknown: Unknown, kind: Kind, last: bool) {
        let before = self.kind_found(unknown);
        if before == Some((kind, last)) {
            return;
        }
        self.writer.find_kind(unknown, Some(kind));
        if last {
            self.kinds_least.remove(&unknown);
        } else {
            self.kinds_least.insert(unknown);
        }
        // What waited on the kind goes on, as on an unknown solved.
        self.solved += 1;
        let mut next = self.unknowns[unknown.index()].waiting.take();
        if self.attempts > 0 {
            self.trail.push(Undo::Kind(unknown, before));
            self.trail.push(Undo::Woke(unknown, next));
        }
        while let Some(waiting) = next {
            self.ready.push(waiting);
            next = self.waiting[waiting as usize].next;
        }
    }

    fn kind_waits(&mut self, question: KindQuestion<Unknown>, on: Unknown) {
        let place = self.unknowns[question.unknown().index()].place;
        self.waiting.push(Waiting {
            what: Waits::Kind(question),
            place,
            refined: self.refined,
            next: None,
        });
        self.wait(on, self.waiting.len() as u32 - 1);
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

    fn rule_read(&mut self, rule: &'s Arc<Rule>) -> Option<Term> {
        let (lemma, member) = rule.lemma();
        let key = (Arc::as_ptr(lemma) as usize, member);
        if let Some(mention) = self.rule_mentions.get(&key) {
            return Some(*mention);
        }
        // The block mentions the lemma, at a site of its own where the
        // lemma's block has levels, and states the mention: the kernel
        // reads the rules stated and no other.
        let target = self.import(lemma, member);
        let (mention, site) = self.writer.state_read(target, lemma.has_levels());
        if let Some(site) = site {
            self.site_made(site);
        }
        self.rule_mentions.insert(key, mention);
        Some(mention)
    }

    fn number_read(&mut self, fixed: &'s Arc<Block>, former: Member, signed: bool) -> Option<Term> {
        // `natural` or `integer` of the library: of the file where it is
        // the one that declares them, of the modules always in scope
        // otherwise, whatever they export.
        let name = if signed {
            crate::library::Name::IntegerOf
        } else {
            crate::library::Name::NaturalOf
        };
        let (block, member) = self.library_member(name, None)?;
        // It is the member stated to read the number of this type.
        let stated = match block.known(member)? {
            luminus_terms::Known::Computed(luminus_terms::Computed::NaturalOf {
                fixed, ..
            }) if !signed => fixed,
            luminus_terms::Known::Computed(luminus_terms::Computed::IntegerOf {
                fixed, ..
            }) if signed => fixed,
            _ => return None,
        };
        let (of, stated) = match stated {
            Target::Own(stated) => (block, stated),
            Target::Imported(import) => block.imported(import),
        };
        if !Arc::ptr_eq(of, fixed) || stated != former {
            return None;
        }
        Some(self.stated_read(block, member))
    }

    fn literal_of_bits(&mut self, of: &'s Arc<Block>, bits_of: Member) -> Option<Term> {
        // `from_bits` of the module of `bits_of`, whatever it exports.
        let home = Arc::as_ptr(of) as usize;
        let (block, member) = self.library_member_in(crate::library::Name::FromBits, home)?;
        let luminus_terms::Known::FromBits { bits_of: stated } = block.known(member)? else {
            return None;
        };
        let (named, stated) = match stated {
            Target::Own(stated) => (block, stated),
            Target::Imported(import) => block.imported(import),
        };
        if !Arc::ptr_eq(named, of) || stated != bits_of {
            return None;
        }
        Some(self.stated_read(block, member))
    }

    fn rep_word(
        &mut self,
        of: &'s Arc<Block>,
        rep: Member,
        word: luminus_terms::RepWord,
    ) -> Option<Term> {
        use crate::library::Name;
        let name = match word {
            luminus_terms::RepWord::Cells => Name::RepCells,
            luminus_terms::RepWord::Integer => Name::FixedIntegerBytes,
            luminus_terms::RepWord::Address => Name::AddressRep,
        };
        let (block, member) =
            self.library_member_of(crate::names::LibraryModule::Bytes, name, None)?;
        let luminus_terms::Known::RepWord {
            word: stated,
            rep: named,
        } = block.known(member)?
        else {
            return None;
        };
        let (named_block, named) = match named {
            Target::Own(named) => (block, named),
            Target::Imported(import) => block.imported(import),
        };
        if stated != word || !Arc::ptr_eq(named_block, of) || named != rep {
            return None;
        }
        Some(self.stated_read(block, member))
    }

    fn fraction(&mut self, of: Option<&'s Arc<Block>>, former: Member) -> Option<Term> {
        let of = of?;
        let names = [
            crate::library::Name::PartFraction,
            crate::library::Name::RationalFraction,
        ];
        names.into_iter().find_map(|name| {
            let (block, member) = self.library_member_in(name, Arc::as_ptr(of) as usize)?;
            let luminus_terms::Known::Fraction { of: stated, .. } = block.known(member)? else {
                return None;
            };
            let (stated_block, stated) = match stated {
                Target::Own(stated) => (block, stated),
                Target::Imported(import) => block.imported(import),
            };
            (Arc::ptr_eq(stated_block, of) && stated == former)
                .then(|| self.stated_read(block, member))
        })
    }

    fn fraction_law(
        &mut self,
        of: Option<&'s Arc<Block>>,
        fraction: Member,
        kind: luminus_kernel::LawKind,
    ) -> Option<luminus_terms::FractionLaw> {
        use crate::library::Name;
        let of = of?;
        let names: &[Name] = match kind {
            luminus_kernel::LawKind::BottomPositive => {
                &[Name::PartBottomIsPositive, Name::RationalBottomIsPositive]
            }
            luminus_kernel::LawKind::TopPositive => &[Name::PartTopIsPositive],
            luminus_kernel::LawKind::KeepsRatio => &[
                Name::PartFractionKeepsRatio,
                Name::RationalFractionKeepsRatio,
            ],
            luminus_kernel::LawKind::OneSpelling => &[
                Name::PartsOfEqualCrossProductsAreEqual,
                Name::RationalsOfEqualCrossProductsAreEqual,
            ],
        };
        names.iter().find_map(|name| {
            let (block, member) = self.library_member_in(*name, Arc::as_ptr(of) as usize)?;
            let luminus_terms::Known::FractionLaw { law, of: stated } = block.known(member)? else {
                return None;
            };
            let (stated_block, stated) = match stated {
                Target::Own(stated) => (block, stated),
                Target::Imported(import) => block.imported(import),
            };
            if !(Arc::ptr_eq(stated_block, of)
                && stated == fraction
                && luminus_kernel::LawKind::of(law) == kind)
            {
                return None;
            }
            self.stated_read(block, member);
            Some(law)
        })
    }

    fn decided(&self, leaned: crate::front::Leaned) -> Option<bool> {
        crate::front::decided(&self.reserved, leaned, |member| self.acts(member))
    }

    fn leans(&mut self, leaned: crate::front::Leaned, place: Option<Place>) {
        let place = place.unwrap_or_else(|| self.place(self.standing_at));
        self.leans.push((leaned, place));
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
        let now = check.run().statement_index;
        let Some((block, member)) = check
            .run_mut()
            .library_member(crate::library::Name::Content, Some(now))
        else {
            return Ok(None);
        };
        let content = check.run_mut().import(block, member);
        check.member_at(content, &[held]).map(Some)
    }
}

impl<'s> Writes<'s> for Elaboration<'s> {
    fn home(&self, unknown: Unknown) -> Environment {
        self.unknowns[unknown.index()].standing.environment
    }

    fn within(&self, outer: Unknown, inner: Unknown) -> bool {
        Elaboration::within(self, outer, inner)
    }

    fn open(&self, unknown: Unknown) -> bool {
        Elaboration::open(self, unknown)
    }

    fn made_beside(&mut self, unknown: Unknown, other: Unknown, type_: Value<Unknown>) {
        let entry = &self.unknowns[other.index()];
        let (standing, made, place) = (entry.standing, entry.made, entry.place);
        self.unknowns.push(UnknownEntry {
            unknown,
            role: Role::Made,
            type_: Some(type_),
            standing,
            made,
            place,
            waiting: None,
            dead: false,
            refined: self.refined,
        });
        if self.attempts > 0 {
            self.trail.push(Undo::Made(unknown));
        }
    }

    fn now_solved(&mut self, unknown: Unknown) {
        self.woken(unknown);
    }

    fn made_here(&mut self, unknown: Unknown, type_: Value<Unknown>) {
        let place = self.place(self.standing_at);
        self.noted(unknown, type_, place, Role::Made);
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

    type Trial = Attempt;

    fn attempt(check: &mut Ck<'s>) -> Attempt {
        attempt(check)
    }

    fn keep(check: &mut Ck<'s>, trial: Attempt) {
        keep(check, trial);
    }

    fn give_up(check: &mut Ck<'s>, trial: Attempt) {
        give_up(check, trial);
    }
}

/// Marks the state of the check and of the unknowns, to come back to.
pub(crate) fn attempt(check: &mut Ck<'_>) -> Attempt {
    let kernel = check.checkpoint();
    let run = check.run_mut();
    run.attempts += 1;
    Attempt {
        kernel,
        trail: run.trail.len(),
        ready: run.ready.len(),
    }
}

/// Keeps what was done since an attempt started.
pub(crate) fn keep(check: &mut Ck<'_>, attempt: Attempt) {
    check.commit(attempt.kernel);
    let run = check.run_mut();
    run.attempts -= 1;
    if run.attempts == 0 {
        run.trail.clear();
    }
}

/// Gives up what was done since an attempt started: the values made, the
/// unknowns solved and the comparisons woken.
pub(crate) fn give_up(check: &mut Ck<'_>, attempt: Attempt) {
    check.run_mut().undo(&attempt);
    check.rollback(attempt.kernel);
    let run = check.run_mut();
    run.attempts -= 1;
    if run.attempts == 0 {
        run.trail.clear();
    }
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

/// The error of a rule that refused, at the place blamed: its code by the
/// rule, and what it waits on as a thing that cannot be inferred.
pub(crate) fn blame(check: &mut Ck<'_>, stop: Stop, at: At) -> Stop {
    let Stop::Refusal(refusal) = stop else {
        return stop;
    };
    let (code, message) = match refusal {
        Refusal::Stuck(_) => (Code::CannotInfer, ""),
        Refusal::Wrong(wrong) => match wrong {
            Wrong::Bound => (
                Code::BudgetPassed,
                "the check passed its bound of stack or of steps",
            ),
            Wrong::Mismatch => (Code::TypeMismatch, ""),
            Wrong::NotRefuted => (
                Code::CompilerFault,
                "the checker wrote a decided hole whose certificate does not refute what it reads",
            ),
            Wrong::Misplaced => (
                Code::CompilerFault,
                "the checker gave a rule a part walked in another place",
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
