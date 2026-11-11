//! Who runs the rules for a block being written: the builder, the scope,
//! the unknowns and what waits on them.
//!
//! **Scope.** The names in scope are a stack of entries, one for each
//! binder open in the builder, and a map from a name to its innermost
//! entry, each entry keeping the one it hides. Entering a binder, leaving
//! one and finding a name are O(1). Every binder that was ever in scope
//! keeps a record of when it was opened and closed, as two numbers of one
//! clock.
//!
//! **Unknowns.** An unknown belongs to the scope it was made in, which it
//! does not copy: it holds the environment of that scope, a frame that
//! exists, and the time of the clock. Whether a variable is in the scope
//! of an unknown is then two comparisons: the variable was opened before
//! the unknown was made and not closed before. So making an unknown is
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
    Check, Checkpoint, Conversion, Environment, Local, Part, Refusal, Run, Value, Wrong,
};
use luminus_structures::WordBuildHasher;
use luminus_syntax::{Node, Statement, Token};
use luminus_terms::{
    Binder, Block, Branch, Class, Import, Member, Target, Term, TermBuilder, Unknown, Variable,
};

use crate::names::{At, Constructor, Names, NotChecked, Place};

pub(crate) type Ck<'s> = Check<'s, Elaboration<'s>>;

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
}

/// When a binder was in scope, and where.
#[derive(Clone, Copy)]
pub(crate) struct BinderRecord<'s> {
    pub(crate) name: Option<&'s str>,
    /// How many binders stood outside it.
    pub(crate) level: u32,
    /// The mark its binder writes, where it is a binder of a function.
    pub(crate) mark: Option<Class>,
    pub(crate) opened: u64,
    pub(crate) closed: Option<u64>,
}

/// What an unknown stands for: which stage of the end of its statement
/// fills it, and what is said where nothing does.
#[derive(Clone, Debug)]
pub(crate) enum Role {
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
    /// solves it, and the search fills it.
    Token { name: Option<String> },
    /// One the checker made on the way: the type of a `_`, an unknown of
    /// a shallower scope that another was solved to, a type or a part
    /// that is written later.
    Made,
}

pub(crate) struct UnknownEntry {
    pub(crate) unknown: Unknown,
    pub(crate) role: Role,
    pub(crate) type_: Value<Unknown>,
    /// The environment of the scope it was made in.
    pub(crate) home: Environment,
    pub(crate) made: u64,
    /// The innermost binder of its scope.
    pub(crate) top: Option<u32>,
    pub(crate) place: Place,
    /// The first of the comparisons that wait on it.
    pub(crate) waiting: Option<u32>,
    /// It was made by a comparison that was given up.
    pub(crate) dead: bool,
}

/// A comparison that waits on an unknown.
pub(crate) struct Waiting {
    pub(crate) found: Value<Unknown>,
    pub(crate) expected: Value<Unknown>,
    pub(crate) place: Place,
    /// The next one waiting on the same unknown.
    pub(crate) next: Option<u32>,
    pub(crate) done: bool,
}

enum Undo {
    Solved(Unknown),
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

pub(crate) struct Elaboration<'s> {
    pub(crate) builder: TermBuilder,
    pub(crate) statement: Statement<'s>,
    pub(crate) statement_index: u32,
    pub(crate) names: &'s Names,
    imported: Vec<(&'s Arc<Block>, Member)>,
    pub(crate) own: HashMap<&'s str, Own>,
    pub(crate) own_types: HashMap<Member, Vec<Constructor>>,

    pub(crate) scope: Vec<ScopeEntry<'s>>,
    innermost: HashMap<&'s str, usize>,
    pub(crate) binders: Vec<BinderRecord<'s>>,
    pub(crate) locals: HashMap<Local<Unknown>, u32, WordBuildHasher>,
    pub(crate) environment: Environment,
    clock: u64,

    pub(crate) unknowns: Vec<UnknownEntry>,
    /// How many unknowns the end of a statement has looked at.
    pub(crate) settled: usize,
    /// Where the binders of the function type whose result is written
    /// next start in the scope: a bare name of that result names one.
    pub(crate) result_parameters: Option<usize>,
    pub(crate) waiting: Vec<Waiting>,
    pub(crate) ready: Vec<u32>,
    trail: Vec<Undo>,
    attempts: u32,

    /// The member `self` names, inside the function of a definition.
    pub(crate) self_value: Option<Member>,
    /// The member `Self` names, inside a `type`.
    pub(crate) self_type: Option<Member>,
    /// The name with no type that the definition in work mentions.
    pub(crate) mentions_untyped: Option<&'s str>,

    pub(crate) diagnostics: Vec<Diagnostic<Place>>,
    pub(crate) not_checked: Vec<NotChecked>,
    pub(crate) places: Vec<Place>,

    reads: RefCell<Reads<'s>>,

    /// What the parts of a rule in work wrote, taken by the rule's caller.
    pub(crate) written_binders: Vec<(Variable, Binder)>,
    pub(crate) written_terms: Vec<Term>,
    pub(crate) written_branches: Vec<Option<Branch>>,
    pub(crate) written_names: Vec<Option<&'s str>>,
}

#[derive(Default)]
struct Reads<'s> {
    seen: HashSet<(usize, Member, Part), WordBuildHasher>,
    order: Vec<(&'s Arc<Block>, Member, Part)>,
}

impl<'s> Elaboration<'s> {
    pub(crate) fn new(statement: Statement<'s>, names: &'s Names) -> Self {
        Self {
            builder: TermBuilder::new(),
            statement,
            statement_index: 0,
            names,
            imported: Vec::new(),
            own: HashMap::new(),
            own_types: HashMap::new(),
            scope: Vec::new(),
            innermost: HashMap::new(),
            binders: Vec::new(),
            locals: HashMap::default(),
            environment: Environment::EMPTY,
            clock: 0,
            unknowns: Vec::new(),
            settled: 0,
            result_parameters: None,
            waiting: Vec::new(),
            ready: Vec::new(),
            trail: Vec::new(),
            attempts: 0,
            self_value: None,
            self_type: None,
            mentions_untyped: None,
            diagnostics: Vec::new(),
            not_checked: Vec::new(),
            places: Vec::new(),
            reads: RefCell::default(),
            written_binders: Vec::new(),
            written_terms: Vec::new(),
            written_branches: Vec::new(),
            written_names: Vec::new(),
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
        drop(self.builder.detach(0));
        self.leave(0);
        self.environment = Environment::EMPTY;
        self.settled = self.unknowns.len();
        self.result_parameters = None;
        self.waiting.clear();
        self.ready.clear();
        self.trail.clear();
        self.attempts = 0;
        self.self_value = None;
        self.self_type = None;
        self.mentions_untyped = None;
        self.written_binders.clear();
        self.written_terms.clear();
        self.written_branches.clear();
        self.written_names.clear();
    }

    /// Brings a binder into scope, the innermost. O(1).
    pub(crate) fn enter(&mut self, name: Option<&'s str>, local: Value<Unknown>) {
        self.enter_marked(name, local, None);
    }

    /// Brings a binder of a function into scope, with the mark it writes.
    pub(crate) fn enter_marked(
        &mut self,
        name: Option<&'s str>,
        local: Value<Unknown>,
        mark: Option<Class>,
    ) {
        let opened = self.tick();
        let binder = self.binders.len() as u32;
        self.binders.push(BinderRecord {
            name,
            level: self.scope.len() as u32,
            mark,
            opened,
            closed: None,
        });
        if let Value::Local(local) = local {
            self.locals.insert(local, binder);
        }
        let hidden = name.and_then(|name| self.innermost.insert(name, self.scope.len()));
        self.scope.push(ScopeEntry {
            name,
            local,
            binder,
            hidden,
        });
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

    /// A new unknown of the scope as it is now, read in the environment
    /// as it is now. O(1).
    pub(crate) fn unknown(
        &mut self,
        type_: Value<Unknown>,
        place: Place,
        role: Role,
    ) -> (Unknown, Term) {
        let made = self.tick();
        let (unknown, term) = self.builder.unknown();
        self.unknowns.push(UnknownEntry {
            unknown,
            role,
            type_,
            home: self.environment,
            made,
            top: self.scope.last().map(|entry| entry.binder),
            place,
            waiting: None,
            dead: false,
        });
        (unknown, term)
    }

    /// A new unknown of the scope of another, of a type.
    pub(crate) fn unknown_beside(&mut self, other: Unknown, type_: Value<Unknown>) -> Unknown {
        let entry = &self.unknowns[other.index()];
        let (home, made, top, place) = (entry.home, entry.made, entry.top, entry.place);
        let depth = self.builder.unknown_depth(other);
        let detached = self.builder.detach(depth);
        let (unknown, _) = self.builder.unknown();
        self.builder.attach(detached);
        self.unknowns.push(UnknownEntry {
            unknown,
            role: Role::Made,
            type_,
            home,
            made,
            top,
            place,
            waiting: None,
            dead: false,
        });
        if self.attempts > 0 {
            self.trail.push(Undo::Made(unknown));
        }
        unknown
    }

    /// Whether a binder is in the scope of an unknown.
    pub(crate) fn sees(&self, unknown: Unknown, binder: u32) -> bool {
        let made = self.unknowns[unknown.index()].made;
        let record = self.binders[binder as usize];
        record.opened < made && record.closed.is_none_or(|closed| closed > made)
    }

    /// Whether the scope of `inner` is that of `outer` or goes on from it.
    pub(crate) fn within(&self, outer: Unknown, inner: Unknown) -> bool {
        self.unknowns[outer.index()]
            .top
            .is_none_or(|top| self.sees(inner, top))
    }

    /// Whether the scope of an unknown is the scope as it is now, or one
    /// it goes on from.
    pub(crate) fn open(&self, unknown: Unknown) -> bool {
        self.unknowns[unknown.index()]
            .top
            .is_none_or(|top| self.binders[top as usize].closed.is_none())
    }

    /// Solves an unknown and wakes what waits on it.
    pub(crate) fn solve(&mut self, unknown: Unknown, solution: Term) {
        self.builder.solve(unknown, solution);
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

    fn undo(&mut self, attempt: &Attempt) {
        for undo in self.trail.drain(attempt.trail..).rev() {
            match undo {
                Undo::Solved(unknown) => self.builder.unsolve(unknown),
                Undo::Woke(unknown, waiting) => self.unknowns[unknown.index()].waiting = waiting,
                Undo::Made(unknown) => self.unknowns[unknown.index()].dead = true,
            }
        }
        self.ready.truncate(attempt.ready);
    }

    /// What a mention of a member of another block names.
    pub(crate) fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target {
        let target = self.builder.import(block, member);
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
            Some(block) => self.names.types.get(&(Arc::as_ptr(block) as usize, member)),
        }
        .map(Vec::as_slice)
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
    type Root = TermBuilder;

    fn root(&self) -> &TermBuilder {
        &self.builder
    }

    fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.imported[import.index()]
    }

    fn solution(&self, unknown: Unknown) -> Option<Term> {
        self.builder.solution(unknown)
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
                "the check passed its bound of depth or of steps",
            ),
            Wrong::Mismatch => (Code::TypeMismatch, ""),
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
            Wrong::TupleUnexpected => (
                Code::TypeMismatch,
                "a tuple stands where no tuple type is expected",
            ),
            Wrong::NotARecord => (
                Code::NoSuchField,
                "the type of this value has no fields to read",
            ),
            Wrong::NotAFunction => (Code::CallOfWhatIsNoFunction, ""),
            Wrong::ArgumentCount | Wrong::BinderCount | Wrong::FieldCount => {
                (Code::WrongNumberOfArguments, "")
            }
            Wrong::NotAnInductive => (Code::MatchOnTypeWithoutConstructors, ""),
            Wrong::BranchCount | Wrong::MissingBranch => (Code::ConstructorHasNoBranch, ""),
            Wrong::Fault(kind) => (crate::usage::code(kind), crate::usage::text(kind)),
            Wrong::Malformed
            | Wrong::RecordMatched
            | Wrong::Undeclared
            | Wrong::NotAdmitted
            | Wrong::FormerType
            | Wrong::ConstructorResult => (
                Code::CompilerFault,
                "the checker wrote a term its own rules refuse",
            ),
        },
    };
    check.run_mut().error(code, at, Message::new(message))
}
