//! The count of uses (`language/theory.md`, Classes; `language/syntax.md`,
//! `match`, Usage): a value of a type used once is used exactly once on
//! every path, and an erased value is used nowhere a value must exist.
//!
//! **A state that a use changes.** Each local held `linear` or `tracked`
//! has one slot: not used, or used at a place; a record used by its
//! fields has a slot for each field a path names. A use fills the slot,
//! and a second use is refused where it stands, with the place of the
//! first. Nothing is summed and no set of uses is kept for a term, so a
//! use costs O(1) whatever the number of locals in scope. This is the
//! input and output context of linear logic programming (Cervesato, Hodas
//! and Pfenning, "Efficient resource management for linear logic proof
//! search", 2000) and the move paths of rustc's borrow checker, not the
//! list of uses that Idris 2 counts at each binder (`Core/LinearCheck.idr`,
//! `count`: a scan of the list for each binder).
//!
//! **A log, then one replay.** The rules of typing do not count. Each
//! writes what it knows as an event: the position it gives a part before
//! it asks its driver for the part, a local it binds, a use, the start and
//! the end of a branch. `Check::settle` replays the log of a member when
//! the member is whole. The class of a type may wait on an unknown while
//! an elaborator walks (`id(_, x)` walks `x` before its binder has a
//! type), so no count is right before then; the kernel's run and an
//! elaborator's write the same log and replay it by the same code. A
//! position known to be erased when it is written logs nothing inside it:
//! an erased term is typed and never counted.
//!
//! **Positions.** A use counts by where it stands: nowhere where it is
//! erased, once where it runs or is tracked, and as a copy where it flows
//! into a binder held `free`. The result of a function is a use that
//! counts once, and so is each field of a tuple written there. An
//! argument for a binder held `ghost` and the value of a name written
//! `ghost` are erased. A name, or a result, held `ghost` by the class of
//! its type alone is not: nothing is counted of the value that flows into
//! it, and a call there runs and counts its own arguments. The rules keep
//! the positions entered, so that a driver can ask where a `_` it reads
//! stands (`Check::standing`). A part a
//! rule looks at, the function of a call, the scrutinee of a `match`, a
//! value opened by a pattern or read by a field, is a subject: its driver
//! asks for a `Subject` before it walks the part, and the rule says what
//! the subject is once it knows.
//!
//! **Records.** A field read of a local is a use of that field alone,
//! and the slot of the local splits. A pattern that opens a local uses
//! nothing of it: each name it binds is that field of the local's slot,
//! and a field it leaves out stays in the local, so the scope of the
//! local answers for every field. A `match` on a value of several
//! constructors is one use of the value, and its fields are new slots.
//! Where a branch used a record bound before its `match` by its fields,
//! each field held once among them, the record counts used whole there,
//! so it agrees with a branch that used it whole (`whole_by_fields`). In
//! the branch `.C` of a `match` on a local, the local is `.C` of the
//! fields the branch binds, so a path through it is a path through the
//! field, one slot with the name the pattern gives it
//! (`through_refined`).
//!
//! **Where paths meet.** A branch runs on a trail of the slots it filled.
//! At its end each is stamped with the number of its `match` and counted,
//! and emptied again; a slot that not every branch filled is the error
//! "used by one branch and not another", and the others are filled once
//! more for what follows. The cost is the uses the branches write,
//! whatever the number of branches and of locals in scope; a bit set for
//! each branch, as rustc's dataflow keeps, costs the locals times the
//! branches. A `match` with no branch never returns: what the path leaves
//! unused there is excused, and nothing else is. So does a path that holds
//! a value of a type no constructor of which can be built (rule 5 of
//! Rules, `built.rs`): from where such a value is bound, a field of a
//! branch, a binder or a value bound in front, all but that value, which
//! is held at its class, so that one dropped is still refused; and at an
//! end whose value is of such a type.
//!
//! **A part walked later.** An elaborator may walk a part after what
//! follows it, where the part waited on an unknown. The log then holds an
//! event where the part stands, and the events of its walk further on
//! under a head that says how many they are: the replay goes to them
//! from the first and passes over them at the second, so the log is still
//! replayed once, in the order of the source.
//!
//! **What a path used.** Beside the log, each use is kept by its local,
//! with the event it stands at, and the `match`es whose branches are being
//! walked keep where each branch began: a use stands on the path to what
//! is walked now unless it is in an earlier branch of one of them. So
//! whoever searches what is left of a value used once asks it in O(the
//! uses of that local) (`Check::spent`), with no replay. A use the replay
//! finds erased is taken as one: the answer steers a search, which the
//! replay checks.
//!
//! **What runs.** The log also holds what rule 6 of Rules reads of where
//! a part stands (`action.rs`): each reason a mention or a call gives the
//! member in work to be an action, kept by the replay where code runs,
//! and each call that is no term, refused by the replay where nothing
//! does. How many such calls were typed and are not bound yet is a count
//! the rules compare with a mark (`Raised`): a statement that binds its
//! value, a function that holds its body and a driver that binds a part in
//! front of its statement each read what was raised since their mark.
//!
//! Time: O(1) for each event, beside the class of a type (`class.rs`) and,
//! for a record used by its fields, its fields once where its scope ends.
//! Space: one event for each part written in a counted position, one slot
//! for each local bound there, and one for each field a path names.

use std::collections::HashMap;

use luminus_structures::WordBuildHasher;
use luminus_terms::{Class, Kind, Kinded, Member};

use crate::rules::action::{FunctionMark, Leaned, Ran, Reason, Verdict};
use crate::rules::check::Check;
use crate::rules::class::{Answered, Held};
use crate::rules::evaluate::Kinding;
use crate::rules::run::{KindQuestion, Refusal, Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::typing::Telescope;
use crate::rules::value::ClosureNode;
use crate::rules::value::{Holding, Local, Origin, Value};

/// Why the classes or the count refuse.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FaultKind {
    /// A value used once is used again; `other` is the first use.
    UsedTwice,
    /// A value used once is not used on the path that ends at `other`.
    NeverUsed,
    /// A value used once is used by a branch and not by the one that ends
    /// at `other`.
    BranchesDisagree,
    /// A value used once flows into a binder held `free`.
    Copied,
    /// A field is read of a value that has no name, whose other fields
    /// are used once and are left with it.
    PartLeft,
    /// An erased value is used where a value must exist.
    ErasedUsed,
    /// A token is given where a value must exist in the program.
    TokenWhereValueRuns,
    /// A lambda that runs mentions a variable of the program around it.
    Captured,
    /// An erased function is mentioned where it would run.
    ErasedFunctionRuns,
    /// A `match` that runs looks at a value that is not in the program,
    /// whose type has several constructors.
    NothingToLookAt,
    /// A call that is no term stands where nothing runs: in an erased
    /// position, at the top level, or, for an action that runs, in a
    /// tracked function.
    NoTermWhereNothingRuns,
    /// A binder its function's type calls through is given a function
    /// value that is not known, or one that runs an action.
    CalledThroughNotKnown,
    /// A binder its function's type calls through is given what may not
    /// end (`holds.rs`): the type would run it.
    CalledThroughMayNotEnd,
    /// A mark the type cannot have, or one inside a type that changes
    /// its class.
    MarkDoesNotFit,
    /// A field of a constructor of a proposition is no proposition, is
    /// not fixed by the indices, and is of no type known to be objective
    /// (`proposition.rs`).
    FieldNotObjective,
    /// Data is taken out of a proof: a `match` whose type is no
    /// proposition on a proof that more than its indices tell apart, or a
    /// field of a proof read that is no proposition.
    DataOutOfProof,
    /// A `match` whose type is no proposition reads the value of a class
    /// of a quotient.
    QuotientRead,
    /// `tracked` on a type known to be `free`, which means `ghost`.
    TrackedOnFree,
    /// A binder of a `ghost function` of a type known to be used once
    /// that writes no mark: the call does not take it.
    CountedInGhostFunction,
    /// A type does not belong to the marked sort asked of it.
    ClassDoesNotBelong,
    /// A declared type writes bare `Type`.
    BareType,
    /// A value at the top level of a class used once.
    DeclaredValueNothingGives,
    /// A default on a binder that runs, or a default given for a token.
    DefaultWhereItRuns,
    /// A class waits on an unknown.
    Waits,
    /// A part the checker computes, the argument of a key or the value of
    /// a constant, mentions a variable of the program
    /// (`language/values.md`, What is closed); `local` is the variable.
    NotClosed,
    /// A part the checker computes does not come to a value form
    /// (`language/values.md`, Computing); `stuck` says what stopped it.
    Stuck,
    /// A value the checker computes holds an address or a token of its
    /// memory, which stands only in what the checker runs
    /// (`language/values.md`, The checker's memory).
    CheckerMemoryEscapes,
    /// A constant written on a path the checker does not decide: in a
    /// branch on a value of the program, or in the body of a loop that
    /// runs (`language/values.md`, Constants that change).
    UndecidedPath,
    /// A binder in the program, or a result, holds a function type with
    /// a key or a binder chosen at compile time, which has no value in
    /// the program (`language/values.md`, What is chosen at compile
    /// time).
    ChosenInProgram,
    /// The function of a join point uses a value used once of the scope
    /// around it, which goes in as an argument (`join.rs`).
    JoinCaptured,
    /// The name of a join point stands where code runs as no function
    /// of a call: it is no value (`language/values.md`, `loop`).
    JoinNotCalled,
    /// What may not end, an `unbounded` loop or a mention of a
    /// definition that may not end, stands where nothing runs or in a
    /// tracked function (`language/syntax.md`, Termination).
    MayNotEndErased,
    /// A value that holds the mark of a cell in the frame is taken where
    /// it is no mark of `end_cell` and no value a statement opens: the
    /// mark would leave the frame (`language/memory.md`, A local with an
    /// address).
    FrameMarkOutOfPlace,
    /// `held` stands on a value that is no name held in the program: the
    /// value is not known filled (`language/memory.md`, Arrays, in hand).
    NotInHand,
}

impl FaultKind {
    /// Whether the fault is told and the program stands.
    #[must_use]
    pub fn is_warning(self) -> bool {
        matches!(self, Self::TrackedOnFree | Self::CountedInGhostFunction)
    }
}

/// One refusal of the classes or of the count.
#[derive(Clone, Debug)]
pub struct Fault<U, P> {
    pub kind: FaultKind,
    /// The local it is about, where it is about one.
    pub local: Option<Local<U>>,
    /// The fields from the local to the part it is about.
    pub path: Vec<u32>,
    pub place: P,
    /// The first use, or where the path ends.
    pub other: Option<P>,
    /// What a part the checker computes stopped at, for `Stuck`.
    pub stuck: Option<StuckAt<U>>,
    /// The type of the value the fault is about, where the rule had it:
    /// the scrutinee of a `match` that runs on a value out of the program.
    pub type_: Option<Value<U>>,
}

/// What stops the computation of a part the checker computes.
#[derive(Clone, Copy, Debug)]
pub enum StuckAt<U> {
    /// A variable that is no key of the definition in work.
    Local(Local<U>),
    /// A call of a member that does not unfold there: a declared one
    /// with no equation, one that may not end or is an action, or one
    /// whose cycle is not whole. It holds the call, for whoever names it.
    Call(Value<U>),
    /// An unknown that is not solved.
    Unknown,
    /// A branch on a value of the program: the value of the constant
    /// was written on a path the checker does not decide (LUS2034).
    Path(Local<U>),
    /// An address or a token of the checker's memory (LUS2035).
    Allocated,
}

/// A part a rule is given after its driver walked it. The driver asks for
/// one before it walks the part. It is neither `Copy` nor `Send`, as a
/// part is not: a closure a rule calls cannot hold one asked outside the
/// region the closure writes in, as the statements bound in front are.
#[derive(Debug)]
#[must_use]
pub struct Subject(Option<u32>, Raised, std::marker::PhantomData<*const ()>);

/// Where a statement of the sequence in work began: the event that marks
/// it in the log, where something is counted (`Check::statement_depth`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatementDepth(Option<u32>);

/// A subject kept across the closures of a rule that takes it later,
/// with the part it stands for (`Typed::kept`): whoever keeps one is
/// listed (`luminus_cli/tests/structure.rs`, `DECIDERS`).
#[derive(Debug)]
#[must_use]
pub struct KeptSubject(Option<u32>, Raised);

impl KeptSubject {
    /// The subject, for the rule that takes it.
    pub fn subject(self) -> Subject {
        Subject(self.0, self.1, std::marker::PhantomData)
    }
}

impl Subject {
    /// The subject kept across the closures of a rule that takes it later.
    pub fn kept(self) -> KeptSubject {
        KeptSubject(self.0, self.1)
    }

    /// Where the walk of the part began: the subject was asked before it.
    pub fn began(&self) -> Began {
        Began(Entry(self.0), self.1)
    }
}

/// Where the walk of a part began in the log, and the calls that are no
/// term typed before it, asked before the part is walked
/// (`Check::began`, `Subject::began`): a statement that binds the part
/// in front of the one in work is closed where what was walked since is
/// (`Writes::bind_in_front`), as the kernel reads that statement.
#[derive(Clone, Copy, Debug)]
#[must_use]
pub struct Began(Entry, Raised);

impl Began {
    /// The calls that are no term typed before the part was walked.
    pub fn raised(&self) -> Raised {
        self.1
    }

    pub(crate) fn entry(&self) -> Entry {
        self.0
    }
}

/// What a sequence holds of the calls bound in front of its statements:
/// one verdict joined over them, and the members not decided yet it
/// leans on.
#[derive(Clone, Debug)]
pub struct Holds<U> {
    verdict: Verdict,
    members: Vec<Leaned<U>>,
}

impl<U> Default for Holds<U> {
    fn default() -> Self {
        Self {
            verdict: Verdict::Term,
            members: Vec::new(),
        }
    }
}

impl<U: Copy> Holds<U> {
    /// Joins what one more part bound in front holds.
    pub fn join(&mut self, verdict: Verdict, members: &[Leaned<U>]) {
        self.verdict = self.verdict.max(verdict);
        if verdict == Verdict::Undecided {
            self.members.extend_from_slice(members);
        }
    }
}

/// How many calls that are no term were typed and are not bound yet, and
/// how many members not decided yet the calls typed lean on: a mark to
/// compare with later.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Raised {
    new: u32,
    undecided: u32,
}

/// Where a part is walked: where nothing is counted, or in the counted
/// position of that serial. A rule takes a part only in the position it
/// entered for it (`typed.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Position {
    Erased,
    Counted(u32),
}

/// A part a driver walks later than where it stands: where its events
/// go in the log, and where it stood. A driver that reads a source asks
/// for one where a part waits on an unknown, and walks the part inside
/// `Check::resume` once it can.
#[derive(Clone, Copy, Debug)]
#[must_use]
pub struct Later<U, P> {
    /// The event that stands for the part; none where it is erased.
    splice: Option<u32>,
    erased: u32,
    /// The serial of the position it stood in, so that a part kept with
    /// it is taken where it was walked.
    serial: u32,
    standing: Standing<U>,
    place: P,
    /// The `match`es whose branches were being walked where it stood, by
    /// its place among `Count::paths`: the path to it, which a search
    /// answered later reads (`Check::as_at`).
    path: u32,
}

impl<U, P> Later<U, P> {
    /// Whether the part stands in the log at or after `event`: inside a
    /// part or a statement that began there. A part that is erased stands
    /// nowhere.
    #[must_use]
    pub fn stands_from(&self, event: Option<u32>) -> bool {
        match (self.splice, event) {
            (Some(splice), Some(event)) => splice >= event,
            (Some(_), None) => true,
            (None, _) => false,
        }
    }
}

impl Began {
    /// The event the walk of the part began at; none where it is erased.
    #[must_use]
    pub fn event(&self) -> Option<u32> {
        self.0.0
    }
}

impl StatementDepth {
    /// The event the statement began at; none where it is erased.
    #[must_use]
    pub fn event(&self) -> Option<u32> {
        self.0
    }
}

/// What a subject is, once its rule knows.
#[derive(Clone, Copy, Debug)]
pub(crate) enum SubjectKind<U> {
    /// The function of a call.
    Callee,
    /// A value a field is read of: its type, and the number, the type
    /// and the mark of the field.
    Project {
        whole: Value<U>,
        field: u32,
        type_: Value<U>,
        mark: Option<Class>,
    },
    /// A value taken apart by a `match`, of a type of so many
    /// constructors that fit, a default branch counting as all those it
    /// stands for. `environment` is that of the `match`: where rule 5
    /// asks how many fit and can be built, the replay asks each
    /// constructor there (`fitting`).
    Taken {
        type_: Value<U>,
        constructors: u32,
        environment: Option<crate::rules::value::Environment>,
    },
    /// A record a pattern opens.
    Opened { type_: Value<U> },
    /// A value given to a binder of a type found from the value.
    Held {
        type_: Value<U>,
        mark: Option<Class>,
    },
    /// The value of a definition at the top level whose type was found
    /// from it, which the checker computes where it is of class `free`.
    Computed {
        type_: Value<U>,
        value: Option<Value<U>>,
    },
}

/// What a rule owes of a class, asked again at the replay where it waits.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Obligation<U> {
    Fits {
        mark: Class,
        type_: Value<U>,
    },
    /// A mark inside a type, or at the head of a result, holds a value
    /// as the class of its type does: it changes nothing, and leaves no
    /// trace in the term (`language/theory.md`, Where marks are
    /// written). Only an elaborator owes it.
    Unchanged {
        mark: Class,
        type_: Value<U>,
    },
    Belongs {
        type_: Value<U>,
        sort: Class,
    },
    /// A binder in the program of a function type that runs, or its
    /// result, holds no function type with what is chosen at compile
    /// time (`language/values.md`, What is chosen at compile time).
    Unchosen {
        mark: Option<Class>,
        type_: Value<U>,
    },
    /// A binder written `linear` holds a value that is in the program.
    InProgram {
        type_: Value<U>,
    },
    /// A binder of a `ghost function` that writes no mark is of no type
    /// known to be used once.
    NotCounted {
        type_: Value<U>,
    },
    /// A binder that writes a default does not run, and where it gives
    /// one is no token.
    Defaulted {
        mark: Option<Class>,
        type_: Value<U>,
        given: bool,
    },
    /// What a binder the type of the callee calls through is given holds
    /// no action (`language/values.md`, Keys): asked where the argument
    /// is known, an instance the end of its statement fills among them.
    CalledThrough {
        value: Value<U>,
    },
    /// The same of a field of a constructor that writes a default, where
    /// the type the constructor gives is not `ghost`: the constructor of
    /// a `ghost` type is an erased callee, any binder of which may write
    /// one.
    DefaultedField {
        result: Value<U>,
        mark: Option<Class>,
        type_: Value<U>,
        given: bool,
    },
}

/// What a part is given to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Given {
    /// A binder of a function, of a constructor or of a former: where the
    /// binder is held `ghost` the argument is erased.
    Binder,
    /// A binder of a tracked function, held as the field of a value held
    /// `tracked` (`language/theory.md`, Three kinds of function): a
    /// `free` one at `ghost`, so its argument is erased from any caller,
    /// and a `linear` one `tracked`.
    TrackedBinder,
    /// A binder of a constructor or of a former: building a value runs
    /// nothing, and the name of a definition given there is held, not
    /// mentioned where it runs.
    Built,
    /// A field of a tuple, which counts once where the tuple is a result.
    Field,
    /// A name of a sequence, or of a definition. The value of a name
    /// written `ghost` is erased. Where the name is held `ghost` by the
    /// class of its type alone, nothing is counted of the value that
    /// flows into it, and a call there still runs, as a `match` there
    /// on a value in the program does (`language/theory.md`, Counting).
    Name,
}

/// Where a `_` stands, for whoever makes an unknown of it.
#[derive(Clone, Copy, Debug)]
pub enum Standing<U> {
    /// Where nothing is counted.
    Erased,
    /// Given to a binder, a field or a name of this type and mark,
    /// inside a value held at `inside`: a part a value is built of is
    /// held as the value holds it (`language/theory.md`, The class), and
    /// any other is held alone, at `Linear`.
    Held {
        type_: Value<U>,
        mark: Option<Class>,
        inside: Held,
    },
    /// The result of a function, of this type.
    Result { type_: Value<U> },
    /// Given to a name whose type is found from the value, so that
    /// nothing says yet how it is held.
    Untyped,
    /// Computed by the checker, of this type: the argument of a key, the
    /// value of a constant, or that of a definition at the top level.
    Constant { type_: Value<U> },
}

/// Which parts the checker computes of a constant standing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Computes {
    /// Whatever its class: a key, a constant.
    Always,
    /// Where its type is of class `free`: the value of a definition at
    /// the top level (`language/syntax.md`, Definitions).
    WhereFree,
}

#[derive(Clone, Copy, Debug)]
enum Event<U, P> {
    /// A subject no rule took.
    Nothing,
    /// The position of a part given to a binder of this type and mark.
    EnterHeld {
        type_: Value<U>,
        mark: Option<Class>,
        to: Given,
    },
    /// The position of the body of a function, of this result type.
    EnterResult {
        type_: Value<U>,
    },
    /// A part the checker computes, of this type: what it computes to
    /// is given once the part is walked.
    EnterConstant {
        type_: Value<U>,
        value: Option<Value<U>>,
        computes: Computes,
        place: P,
    },
    EnterSubject {
        kind: SubjectKind<U>,
        /// How a value taken apart is held, once the replay knows.
        held: Option<Held>,
        /// The slot of a record that is opened, where it is a local or a
        /// field of one: its fields stay in it.
        opened: Option<u32>,
        place: P,
    },
    Leave,
    Bind {
        local: Local<U>,
        mark: Option<Class>,
        /// The subject the local is a field of, and the number of the
        /// field.
        inside: Option<u32>,
        field: u32,
        /// For a binding of a sequence, the event that entered the
        /// position of its value: the binding is closed where the value
        /// is.
        value: Option<u32>,
        place: P,
    },
    Use {
        local: Local<U>,
        place: P,
    },
    /// A statement of a sequence begins here: the replay keeps how many
    /// positions stand here.
    Begins,
    /// What may not end stands here.
    MayNotEnd {
        place: P,
    },
    /// The events up to the next `EndFront` are a statement bound in
    /// front of the statement in work, which began at the event `began`:
    /// they stand where it began.
    Front {
        began: u32,
    },
    EndFront,
    /// A mention of an erased function.
    ErasedMention {
        place: P,
    },
    Call {
        erased: bool,
        /// Whether the checker runs the callee: the call stands on a path
        /// it decides.
        checked: bool,
        /// Whether the call is no term.
        no_term: bool,
        /// Whether what is called is an action that runs.
        runs_action: bool,
        place: P,
    },
    /// A reason the member in work is an action, where this runs.
    Reason(Reason),
    /// The start and the end of a function that is a member of its own:
    /// what its body runs is a reason of that member.
    Member(Member),
    EndMember,
    /// A call that is a term only where none of those members, kept at
    /// that range, is an action.
    Leans {
        start: u32,
        end: u32,
        place: P,
    },
    Function {
        kind: Kinded<U>,
        framed: Framed,
    },
    EndFunction {
        place: P,
    },
    /// The branches of a `match` on the subject of that event, of that
    /// value, where one was taken apart.
    Branches {
        subject: Option<(u32, Value<U>)>,
    },
    Branch,
    /// The branch in work is of a constructor that does not fit: it is
    /// walked where code runs, and never returns, since no value reaches
    /// it. What it leaves owes nothing and joins no other branch.
    Unreached,
    /// The function of a join point ended: where no path of its body
    /// got to its end, a call of it never returns.
    JoinEnds {
        local: Local<U>,
    },
    /// A call of a join point, which never returns where its body
    /// never got to its end (`language/values.md`, `loop`, a loop with
    /// no exit).
    JoinCalled {
        local: Local<U>,
    },
    /// The branch in work is the default branch of the `match` on the
    /// subject of that event: it does not take the value apart, so the
    /// use the `match` made of it is the branch's to make
    /// (`language/syntax.md`, Usage).
    GivenBack {
        subject: u32,
    },
    /// A variable a branch learns the value of: it is defined from here
    /// to the end of the branch (`value.rs`, Refinements).
    Refine {
        local: Local<U>,
        value: Value<U>,
    },
    EndBranch {
        place: P,
    },
    EndBranches,
    Oblige(Obligation<U>, P),
    /// A part walked later: its events are those from `start` to `end`,
    /// replayed here. Both are zero until it is walked.
    Splice {
        start: u32,
        end: u32,
    },
    /// The head of the events of a part walked later, `count` of them:
    /// they are replayed where their part stands, and passed over here.
    Spliced {
        count: u32,
    },
}

/// The first event of the walk of the value of a statement, where one is
/// logged: the position the statement entered for its value, or where a
/// part walked before its statement was known began (`Began`). The name
/// is closed where the events from there are.
#[derive(Clone, Copy, Debug)]
#[must_use]
pub struct Entry(Option<u32>);

/// The events of a part that was walked before its place was known
/// (`Check::apart`, `Check::stands`).
#[derive(Clone, Copy, Debug)]
pub struct Apart {
    start: u32,
    end: u32,
}

/// The log of the count of one member, as the rules write it.
pub(crate) struct Count<U, P> {
    events: Vec<Event<U, P>>,
    /// How many positions known to be erased stand around what is typed
    /// now. Nothing is logged inside one.
    pub(crate) erased: u32,
    /// The place the rules blame.
    pub(crate) place: P,
    faults: Vec<Fault<U, P>>,
    /// The positions entered that are not known to be erased, innermost
    /// last: where a `_` written now would stand, and the serial of each,
    /// which the stamp of a typed term reads (`Position`).
    flows: Vec<(Standing<U>, u32)>,
    /// Each statement bound in front in work, innermost last
    /// (`in_front`): the event its statement began at, and its own
    /// `Event::Front`. The positions entered between the two are set
    /// aside while it is written.
    fronts: Vec<(u32, u32)>,
    /// How many positions were entered: the serial of the next.
    serials: u32,
    /// Where the value of the definition in work stands, while it is
    /// walked: how many positions stand around it, and how many erased
    /// ones.
    definition: Option<(usize, u32)>,
    /// The first event of the fields the branch entered last binds, and
    /// how many it binds, for its driver to say where each stands
    /// (`field_stands_at`).
    branch_fields: (u32, u32),
    /// The results of functions that are the value of a definition, by
    /// the serial of their flow: they hold what is written in them
    /// (`holds.rs`).
    held: std::collections::HashSet<u32>,
    /// How many calls that are no term were typed and are not bound.
    pub(crate) new_values: u32,
    /// The members not decided yet that the calls typed and not bound
    /// lean on.
    pub(crate) undecided: Vec<Leaned<U>>,
    /// The members not decided yet that a call or a mention leaned on,
    /// for the events and the functions that name a range of them.
    pub(crate) leans: Vec<Leaned<U>>,
    /// How many reasons that hold whatever is decided were logged.
    pub(crate) acted: u32,
    /// How many tracked functions stand around what is typed now.
    pub(crate) tracked: u32,
    /// How many bodies of functions the checker runs are open around the
    /// position: nothing there is compiled.
    pub(crate) checked: u32,

    /// Where the log stood when a part given to a constructor or to a
    /// tuple started.
    built_at: Option<usize>,
    /// For each member written inside the part in work (`member_begins`),
    /// whether the part was whole where it began.
    whole_around: Vec<bool>,
    /// The reasons the replay found where code runs, each with the
    /// member it is a reason of where that is not the member in work.
    reasons: Vec<(Option<Member>, Reason)>,
    /// Whether declarations are in work that are not whole: the class of
    /// a `type` is not known before its last constructor, so what is owed
    /// of a class is asked at the replay.
    declaring: bool,
    /// The function types whose kind was found while a `type` they read
    /// lacked constructors, each with the kind it was written with. They
    /// outlive the statement: the block asks them again when it ends.
    owed_kinds: Vec<OwedKind<U>>,
    /// The kinds a rule branched on that were the least so far.
    /// What a rule owes of a class that read a `type` that lacked
    /// constructors, asked again when the block ends.
    owed: Vec<(Obligation<U>, P)>,
    /// Each use logged, by its local: the event of the use and the event
    /// it stands at, which differ for a part walked later (`resume`), for
    /// whoever asks whether a path used a value (`Check::spent`).
    uses: std::collections::HashMap<Local<U>, Vec<(u32, u32)>, luminus_structures::WordBuildHasher>,
    /// The `Splice` of each part walked apart or later, by the first event
    /// of its walk: a use there stands where the part does, inside the
    /// subjects around the splice (`spent`).
    splices: std::collections::HashMap<u32, u32, luminus_structures::WordBuildHasher>,
    /// Where a part walked later stands while it is walked: the uses
    /// logged then stand there.
    standing_at: Option<u32>,
    /// The `match`es whose branches are being walked, outermost first:
    /// the event that began each, and that of each of its branches.
    open_branches: Vec<(u32, Vec<u32>)>,
    /// The `match`es open where each part walked later stood, as
    /// `open_branches` was there (`Later::path`).
    paths: Vec<Vec<(u32, Vec<u32>)>>,
    /// Where a search answered later stands: the event before which its
    /// path ends, and the `match`es open there (`Check::as_at`).
    reading_at: Option<(u32, u32)>,
}

/// A function type that states no kind, read while a `type` of the block
/// was not whole: the mark and the type of each binder, the result, the
/// kind it was written with and where it stands.
#[derive(Clone, Debug)]
pub(crate) struct OwedKind<U> {
    question: KindQuestion<U>,
    /// The kind found so far: the least, and then what each turn of
    /// `kinds_owed` raised it to.
    now: Kind,
}

impl<U, P: Default> Count<U, P> {
    pub(crate) fn new() -> Self {
        Self {
            events: Vec::new(),
            erased: 0,
            place: P::default(),
            faults: Vec::new(),
            flows: Vec::new(),
            fronts: Vec::new(),
            serials: 0,
            definition: None,
            branch_fields: (0, 0),
            held: std::collections::HashSet::new(),
            new_values: 0,
            undecided: Vec::new(),
            leans: Vec::new(),
            acted: 0,
            tracked: 0,
            checked: 0,
            built_at: None,
            whole_around: Vec::new(),
            reasons: Vec::new(),
            declaring: false,
            owed_kinds: Vec::new(),
            owed: Vec::new(),
            uses: std::collections::HashMap::default(),
            splices: std::collections::HashMap::default(),
            standing_at: None,
            open_branches: Vec::new(),
            paths: Vec::new(),
            reading_at: None,
        }
    }

    pub(crate) fn written(&self) -> usize {
        self.events.len()
    }

    pub(crate) fn truncate(&mut self, written: usize) {
        self.events.truncate(written);
        let written = written as u32;
        for uses in self.uses.values_mut() {
            uses.retain(|&(event, _)| event < written);
        }
        self.splices
            .retain(|&start, &mut splice| start < written && splice < written);
        self.open_branches.retain(|(began, _)| *began < written);
        for (_, branches) in &mut self.open_branches {
            branches.retain(|&branch| branch < written);
        }
    }
}

/// Where a use stands, at the replay.
#[derive(Clone, Copy, Debug)]
enum At<U> {
    Erased,
    /// It runs, or is tracked: a token stands only where it is tracked.
    Once {
        tracked: bool,
    },
    /// It flows into a binder held `free`.
    Copied,
    /// It is the result of a function.
    Result,
    /// It flows into a name, or is a result, of a type that is neither in
    /// the program nor used once: nothing is counted of what flows there,
    /// and a call there still runs and counts its own arguments, as a
    /// `match` there on a value in the program takes it apart.
    Unheld,
    Callee,
    Project {
        whole: Value<U>,
        field: u32,
        type_: Value<U>,
        mark: Option<Class>,
        /// Whether what the field is read of is a local, or a field of
        /// one.
        named: bool,
    },
    /// The subject of that event is taken apart.
    Taken {
        event: u32,
    },
    /// The subject of that event is opened by a pattern.
    Opened {
        event: u32,
    },
    /// The checker computes what flows here: nothing is counted, and a
    /// local bound before the outermost constant standing is used only
    /// where it is closed.
    Checked,
}

/// A position the replay stands in: where a use stands, the event that
/// entered it, and how many open parts the replay had met before it.
#[derive(Clone, Copy, Debug)]
struct Entered<U> {
    at: At<U>,
    event: u32,
    opens: u32,
}

/// What a `match` counted at a slot: its number, how many of its branches
/// used the slot, and where one did.
type Counted<P> = (u32, u32, Option<P>);

/// The slot of a local, or of a field of one.
struct Node<P> {
    used: Option<P>,
    field: u32,
    parent: Option<u32>,
    first_child: Option<u32>,
    next: Option<u32>,
    /// The slot of the local it is a part of.
    slot: u32,
    /// The `match` whose branches were last counted here, how many of
    /// them used it, and where one did.
    stamp: u32,
    agree: u32,
    joined: Option<P>,
}

struct Slot<U, P> {
    local: Local<U>,
    held: Held,
    /// Whether it ended the path it was bound on: its type has no
    /// constructor that can be built, and it is the one value the end of
    /// that path does not excuse.
    ends: bool,
    /// Whether it is no variable of the program (`language/values.md`,
    /// What is closed), so a part the checker computes may mention it.
    closed: bool,
    /// How many functions stood around its binder.
    depth: u32,
    node: u32,
    place: P,
}

/// What a function the rules walk is to its count.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Framed {
    /// A function that closes over what is erased alone.
    Function,
    /// The function of a join point that a statement binds, a loop or a
    /// function in a body that calls itself (`join.rs`): code of the one
    /// around it, which runs as many times as the program decides.
    Loop,
    /// The rest of a sequence a label opened, its body: code of the one
    /// around it, which runs once on each path that reaches it.
    Label,
}

/// The path in work, inside the innermost function that is no join point
/// (`language/values.md`, Constants that change): the checker does not
/// decide it in the body of a loop that runs, nor in a branch of a
/// `match` it cannot decide, among those from `joins` on. In a function
/// the checker runs it decides every path.
#[derive(Clone, Copy, Default)]
struct Path {
    looping: bool,
    joins: usize,
    in_checker: bool,
}

struct FunctionFrame {
    tracked: bool,
    /// Whether the checker runs it: what its body runs makes nothing
    /// around it an action.
    checked: bool,
    /// Whether the checker runs it or a function around it: every path
    /// in it is one the checker decides.
    in_checker: bool,
    /// The path around it, given back where it ends.
    path: Path,
    /// Whether it is the function of a join point, which closes over
    /// nothing: its body reads what is around it where it runs.
    join: bool,
    /// The constant standing around the function: its body is code that
    /// runs, where a call is compiled again.
    constant: Option<Computing>,
    bound: usize,
    never_returns: bool,
}

struct Join<U, P> {
    number: u32,
    /// The subject the `match` takes apart, by its event, its value, and
    /// whether it was closed where the branches began, before a branch
    /// refined it: whether the checker decides the branch is asked of
    /// them where something asks the path (`Check::path_decided`).
    subject: Option<(u32, Value<U>, bool)>,
    trail: usize,
    /// The slots made before it: a slot made inside is of one branch.
    slots: usize,
    bound: usize,
    /// The branches that return, so far.
    returning: u32,
    /// The slots its branches filled, each with what the `match` around
    /// it had counted there, which stands again where this one ends.
    touched: Vec<(u32, Counted<P>)>,
    never_returns: bool,
    /// Where the first branch that returns ends.
    first_end: Option<P>,
    /// The slot of the scrutinee that the default branch in work was
    /// given back, with where the `match` had used it.
    given_back: Option<(u32, P)>,
    /// The refinement in force where the branch in work began.
    refined: Option<crate::rules::value::Refinement<U>>,
}

/// The outermost constant standing in work, as the replay entered it.
#[derive(Clone, Copy)]
struct Computing {
    event: u32,
    /// The first slot bound inside it.
    first: u32,
    /// How many faults and how many calls that are no term were met
    /// before it: a part refused already is not asked what it computes
    /// to, since one error says it.
    faults: usize,
    new_values: u32,
}

struct Replay<U, P> {
    slots: Vec<Slot<U, P>>,
    of_local: HashMap<Local<U>, u32, WordBuildHasher>,
    nodes: Vec<Node<P>>,
    positions: Vec<Entered<U>>,
    /// For each statement bound in front being replayed, the positions
    /// it stands outside of, given back at its end.
    fronts: Vec<Vec<Entered<U>>>,
    /// How many positions stood where each statement began, by the event
    /// that marks it.
    begun: std::collections::HashMap<u32, u32, WordBuildHasher>,
    /// How many open parts were met: uses of a local that is not closed
    /// and calls that are no term. A part is closed where none was met
    /// while it was walked.
    opens: u32,
    /// Whether the part entered at an event was closed, for the
    /// statements that bind its value or its fields.
    closed_parts: HashMap<u32, bool, WordBuildHasher>,
    /// How many open parts were met before each event replayed: a part
    /// whose walk began at an event is closed where none was met since.
    opens_at: Vec<u32>,
    /// The outermost constant standing in work.
    constant: Option<Computing>,
    /// How many calls that are no term were met.
    new_values: u32,
    /// The subjects, by their event, that are a constant: a `match` on
    /// one is decided in each copy, whatever the class of its type.
    decided: std::collections::HashSet<u32, WordBuildHasher>,
    functions: Vec<FunctionFrame>,
    /// The position among `functions` of each that is no join point,
    /// innermost last: a value the program holds is not read inside
    /// one.
    closures: Vec<u32>,
    joins: Vec<Join<U, P>>,
    join_number: u32,
    /// The slots filled since the innermost `match` started.
    trail: Vec<u32>,
    /// The slots of the locals in scope that are checked where their
    /// scope ends.
    bound: Vec<u32>,
    /// Whether control never gets past this point of the path.
    never_returns: bool,
    /// The path in work, for whether the checker decides it.
    path: Path,
    /// The members whose functions stand around this point.
    members: Vec<Member>,
    /// The slot each subject that was taken apart filled, by its event.
    taken: HashMap<u32, u32, WordBuildHasher>,
    /// A `match` on a value out of the program where a value nothing
    /// keeps flows, until its branches end: how many `match`es stood
    /// around it, and where it stands. It runs nothing where its
    /// branches run nothing, and is refused where one runs.
    ghost_match: Option<(usize, P)>,
    /// Whether no path of the function that ended last got to its end.
    function_never_returned: bool,
    /// The join points no path of whose function gets to its end.
    never_ending: std::collections::HashSet<Local<U>, WordBuildHasher>,
}

impl<U: Copy + Eq + std::hash::Hash, P: Copy> Replay<U, P> {
    fn new(events: usize) -> Self {
        Self {
            slots: Vec::new(),
            of_local: HashMap::default(),
            nodes: Vec::new(),
            positions: Vec::new(),
            fronts: Vec::new(),
            begun: std::collections::HashMap::default(),
            opens: 0,
            closed_parts: HashMap::default(),
            opens_at: vec![0; events],
            constant: None,
            new_values: 0,
            decided: std::collections::HashSet::default(),
            functions: Vec::new(),
            closures: Vec::new(),
            joins: Vec::new(),
            join_number: 0,
            trail: Vec::new(),
            bound: Vec::new(),
            never_returns: false,
            path: Path::default(),
            members: Vec::new(),
            taken: HashMap::default(),
            ghost_match: None,
            function_never_returned: false,
            never_ending: std::collections::HashSet::default(),
        }
    }

    /// Says that what stands here runs: a `match` on a value out of the
    /// program around it, where a value nothing keeps flows, looks at a
    /// value that is not there. The answer is where that `match` stands.
    fn runs_here(&mut self) -> Option<P> {
        match self.ghost_match {
            Some((depth, place)) if self.joins.len() > depth => {
                self.ghost_match = None;
                Some(place)
            }
            _ => None,
        }
    }

    /// The position a value flows to: the innermost that is no reading of
    /// a field.
    fn flow(&self) -> At<U> {
        self.positions
            .iter()
            .rev()
            .map(|entered| entered.at)
            .find(|at| !matches!(at, At::Project { .. }))
            .unwrap_or(At::Once { tracked: false })
    }

    /// Enters the position of the part an event entered.
    fn enter(&mut self, at: At<U>, event: usize) {
        self.positions.push(Entered {
            at,
            event: event as u32,
            opens: self.opens,
        });
    }

    /// Whether the part entered at an event, or whose walk began there,
    /// was closed: where it is still walked, so far.
    fn closed(&self, event: u32) -> bool {
        if let Some(closed) = self.closed_parts.get(&event) {
            return *closed;
        }
        match self
            .positions
            .iter()
            .rev()
            .find(|entered| entered.event == event)
        {
            Some(entered) => entered.opens == self.opens,
            None => self
                .opens_at
                .get(event as usize)
                .is_some_and(|opens| *opens == self.opens),
        }
    }

    /// Leaves the innermost position, and keeps whether its part was
    /// closed.
    fn leave(&mut self) -> Option<Entered<U>> {
        let entered = self.positions.pop()?;
        self.closed_parts
            .insert(entered.event, entered.opens == self.opens);
        Some(entered)
    }

    fn erased(&self) -> bool {
        matches!(self.flow(), At::Erased)
    }

    /// Whether what stands here is code that runs: no position where
    /// nothing is counted or where the checker computes.
    fn runs(&self) -> bool {
        !matches!(self.flow(), At::Erased | At::Checked)
    }

    fn tracked(&self) -> bool {
        self.functions.last().is_some_and(|frame| frame.tracked)
    }

    fn checked(&self) -> bool {
        self.functions.last().is_some_and(|frame| frame.checked)
    }

    fn node(&mut self, slot: u32, parent: Option<u32>, field: u32) -> u32 {
        self.nodes.push(Node {
            used: None,
            field,
            parent,
            first_child: None,
            next: None,
            slot,
            stamp: 0,
            agree: 0,
            joined: None,
        });
        self.nodes.len() as u32 - 1
    }

    fn child(&self, node: u32, field: u32) -> Option<u32> {
        let mut at = self.nodes[node as usize].first_child;
        while let Some(child) = at {
            if self.nodes[child as usize].field == field {
                return Some(child);
            }
            at = self.nodes[child as usize].next;
        }
        None
    }

    /// The first use found in the parts of a node, in the order of the
    /// parts and each before its own: a walk with a stack of its own, so
    /// a path of many fields nests nothing. O(the nodes under it).
    fn used_below(&self, node: u32) -> Option<P> {
        let mut pending = vec![self.nodes[node as usize].first_child];
        while let Some(at) = pending.pop() {
            let Some(child) = at else {
                continue;
            };
            let found = self.nodes[child as usize].used;
            if found.is_some() {
                return found;
            }
            pending.push(self.nodes[child as usize].next);
            pending.push(self.nodes[child as usize].first_child);
        }
        None
    }

    /// The slot of a field of a slot, made where no path named it yet.
    fn part(&mut self, node: u32, field: u32) -> u32 {
        if let Some(child) = self.child(node, field) {
            return child;
        }
        let slot = self.nodes[node as usize].slot;
        let child = self.node(slot, Some(node), field);
        self.nodes[child as usize].next = self.nodes[node as usize].first_child;
        self.nodes[node as usize].first_child = Some(child);
        child
    }

    /// The slot a path reaches from the slot of a local.
    fn locate(&mut self, slot: u32, path: &[u32]) -> u32 {
        let mut node = self.slots[slot as usize].node;
        for &field in path {
            node = self.part(node, field);
        }
        node
    }

    /// Fills the slot of a local at a path. The answer is the earlier use
    /// that forbids it: of the slot, or of a whole it is a part of.
    fn consume(&mut self, slot: u32, path: &[u32], place: P) -> Option<P> {
        let node = self.locate(slot, path);
        let mut whole = Some(node);
        while let Some(at) = whole {
            if let Some(first) = self.nodes[at as usize].used {
                return Some(first);
            }
            whole = self.nodes[at as usize].parent;
        }
        // A whole used after a part of it is refused, and is used all the
        // same: no path is then said to lack the parts left.
        let part = self.used_below(node);
        self.nodes[node as usize].used = Some(place);
        if !self.joins.is_empty() {
            self.trail.push(node);
        }
        part
    }

    /// The fields from a local to a node.
    fn path_of(&self, mut node: u32) -> Vec<u32> {
        let mut path = Vec::new();
        while let Some(parent) = self.nodes[node as usize].parent {
            path.push(self.nodes[node as usize].field);
            node = parent;
        }
        path.reverse();
        path
    }
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// What a replay refuses, for whoever runs the rules.
pub type Faults<'s, R> = Vec<Fault<<R as Run<'s>>::Unknown, <R as Run<'s>>::Place>>;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Says where what the driver walks next stands in the source: the
    /// place a use, a binder or the end of a path is blamed at.
    /// A mark written inside a type, or at the head of a result, on
    /// `type_`: refused where it changes the class, judged at the replay
    /// where the class waits.
    ///
    /// # Errors
    ///
    /// What the class refuses.
    pub fn mark_inside(&mut self, mark: Class, type_: Value<R::Unknown>) -> Result<(), Wrong> {
        self.oblige(Obligation::Unchanged { mark, type_ })
    }

    pub fn at(&mut self, place: R::Place) {
        self.count.place = place;
    }

    /// Announces a part that a rule will be given once it is walked: the
    /// function of a call, the scrutinee of a `match`, a value a pattern
    /// opens or a field is read of. A subject no rule takes is nothing.
    pub fn subject(&mut self) -> Subject {
        let raised = self.raised();
        if self.count.erased > 0 {
            return Subject(None, raised, std::marker::PhantomData);
        }
        self.count.events.push(Event::Nothing);
        Subject(
            Some(self.count.events.len() as u32 - 1),
            raised,
            std::marker::PhantomData,
        )
    }

    /// How many calls that are no term are typed and not bound: a mark
    /// for `verdict_since` and `bound_since`. O(1).
    #[must_use]
    pub fn raised(&self) -> Raised {
        Raised {
            new: self.count.new_values,
            undecided: self.count.undecided.len() as u32,
        }
    }

    /// Whether what was typed since a mark holds a call that is no term
    /// and is not bound: it gives a new value, it does where a member not
    /// decided yet is an action, or it is a term. O(1).
    #[must_use]
    pub fn verdict_since(&self, mark: Raised) -> Verdict {
        if self.count.new_values > mark.new {
            Verdict::NoTerm
        } else if self.count.undecided.len() as u32 > mark.undecided {
            Verdict::Undecided
        } else {
            Verdict::Term
        }
    }

    /// The members not decided yet that the calls typed since a mark
    /// lean on.
    #[must_use]
    pub fn undecided_since(&self, mark: Raised) -> &[Leaned<R::Unknown>] {
        &self.count.undecided[mark.undecided as usize..]
    }

    /// Says that the calls typed since a mark are bound: a statement in
    /// front of the one in work names what they give, or a function
    /// holds them in its body. O(1).
    pub fn bound_since(&mut self, mark: Raised) {
        self.count.new_values = mark.new;
        self.count.undecided.truncate(mark.undecided as usize);
    }

    /// Refuses a subject that gives a new value: a value a rule looks at
    /// has a name (`language/syntax.md`, Blocks).
    pub(crate) fn names_its_value(&self, subject: &Subject) -> Result<(), Wrong> {
        match self.verdict_since(subject.1) {
            Verdict::NoTerm => Err(Wrong::NewValueInsideExpression),
            Verdict::Term | Verdict::Undecided => Ok(()),
        }
    }

    fn log(&mut self, event: Event<R::Unknown, R::Place>) {
        if self.count.erased == 0 {
            self.count.events.push(event);
        }
    }

    fn fault(
        &mut self,
        kind: FaultKind,
        local: Option<Local<R::Unknown>>,
        other: Option<R::Place>,
    ) {
        let place = self.count.place;
        self.count.faults.push(Fault {
            kind,
            local,
            path: Vec::new(),
            place,
            other,
            stuck: None,
            type_: None,
        });
    }

    /// What the subject was, said by the rule that was given it.
    pub(crate) fn take_subject(
        &mut self,
        subject: &Subject,
        kind: SubjectKind<R::Unknown>,
    ) -> Option<u32> {
        let event = subject.0?;
        if self.count.erased > 0 {
            return None;
        }
        // A statement in front stands where its statement began, so a
        // position entered after that and before it is set aside while it
        // is written (`Event::Front`): one taken inside it would leave the
        // rest of the statement in a position it does not stand in.
        assert!(
            self.count
                .fronts
                .last()
                .is_none_or(|&(began, front)| event < began || event > front),
            "a subject entered before a statement in front is taken inside it"
        );
        self.count.events[event as usize] = Event::EnterSubject {
            kind,
            held: None,
            opened: None,
            place: self.count.place,
        };
        self.count.events.push(Event::Leave);
        Some(event)
    }

    /// The rule of the value of a definition: nothing runs at the top
    /// level, and the checker computes the value of a definition of
    /// class `free` (`language/syntax.md`, Definitions).
    ///
    /// # Errors
    ///
    /// What `class_of` and `value` refuse.
    pub fn definition<E: From<Refusal<R::Unknown>>>(
        &mut self,
        type_: Value<R::Unknown>,
        value: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let entry = self.enter_constant(type_, Computes::WhereFree);
        let mark = self.raised();
        let value = self.definition_walked(value);
        if let Ok(value) = &value
            && let Ok(computed) = self.value(value)
        {
            self.constant_ends(entry, computed, type_);
        }
        self.leave();
        self.nothing_runs_since(mark);
        value
    }

    /// Walks the value of a definition at the top level, where a
    /// function may have keys (`language/values.md`, What is chosen at
    /// compile time).
    pub fn definition_walked<T>(&mut self, walk: impl FnOnce(&mut Self) -> T + Send) -> T {
        let around = self
            .count
            .definition
            .replace((self.count.flows.len(), self.count.erased));
        let walked = walk(self);
        self.count.definition = around;
        walked
    }

    /// Whether the part walked now is the whole value of the definition
    /// in work. O(1).
    pub(crate) fn at_value_of_definition(&self) -> bool {
        self.count.definition == Some((self.count.flows.len(), self.count.erased))
    }

    /// Whether what is taken now is held by the definition in work
    /// (`holds.rs`): its value, or the result of the function that is
    /// its value, and what a branch or the end of a sequence there
    /// gives, which enter no position of their own. O(1).
    pub(crate) fn held_here(&self) -> bool {
        if self.count.erased > 0 || self.count.tracked > 0 {
            return false;
        }
        self.at_value_of_definition()
            || self
                .count
                .flows
                .last()
                .is_some_and(|(_, serial)| self.count.held.contains(serial))
    }

    /// Marks the positions entered so far, for `hold_here`. O(1).
    pub(crate) fn positions_entered(&self) -> u32 {
        self.count.serials
    }

    /// Says that the position entered since `mark`, the result of the
    /// function that is the value of the definition, holds what is
    /// written in it; nothing where none was entered, as for an erased
    /// one. O(1).
    pub(crate) fn hold_here(&mut self, mark: u32) {
        if self.count.erased == 0
            && let Some(&(_, serial)) = self.count.flows.last()
            && serial > mark
        {
            self.count.held.insert(serial);
        }
    }

    /// Nothing runs at the top level: a call that is no term in the value
    /// of a definition is refused (`language/syntax.md`, Definitions).
    fn nothing_runs_since(&mut self, mark: Raised) {
        match self.verdict_since(mark) {
            Verdict::NoTerm => self.fault(FaultKind::NoTermWhereNothingRuns, None, None),
            Verdict::Undecided => {
                let place = self.count.place;
                for member in self.undecided_since(mark).to_vec() {
                    self.run.leans(member, place);
                }
            }
            Verdict::Term => {}
        }
        self.bound_since(mark);
    }

    /// The same rule where the type was found from the value: the driver
    /// walked the value as `subject`, inside `definition_walked`.
    pub fn defined(&mut self, subject: &Subject, typed: &Typed<R::Unknown>) {
        let type_ = typed.type_();
        let value = self.value(typed).ok();
        self.take_subject(subject, SubjectKind::Computed { type_, value });
        self.nothing_runs_since(subject.1);
    }

    /// Enters a position where nothing is counted.
    /// Whether a local was bound where uses are counted: a write to it
    /// where nothing is counted changes nothing after it
    /// (`language/syntax.md`, Blocks).
    /// Whether a local is a name the program holds where code runs: a
    /// value in hand (`language/memory.md`, Arrays), which `held` fills.
    ///
    /// # Errors
    ///
    /// What reading the class of its type refuses.
    pub fn in_hand(&mut self, local: Local<R::Unknown>) -> Result<bool, Refusal<R::Unknown>> {
        let (Origin::Bound(Holding::Held {
            mark,
            tracked: false,
        })
        | Origin::Field {
            holding:
                Holding::Held {
                    mark,
                    tracked: false,
                },
            ..
        }) = self.state.region.locals[local.0].origin
        else {
            return Ok(false);
        };
        let type_ = self.state.region.locals[local.0].type_;
        Ok(matches!(
            self.held(mark, type_, crate::rules::class::Held::Linear)?,
            crate::rules::class::Held::Free | crate::rules::class::Held::Linear
        ))
    }

    #[must_use]
    pub fn bound_where_counted(&self, local: Local<R::Unknown>) -> bool {
        matches!(
            self.state.region.locals[local.0].origin,
            Origin::Bound(Holding::Held { .. })
                | Origin::Field {
                    holding: Holding::Held { .. },
                    ..
                }
                | Origin::Join { .. }
        )
    }

    pub(crate) fn enter_erased(&mut self) {
        self.count.erased += 1;
    }

    /// Enters the position of a part given to a binder.
    pub(crate) fn enter_held(
        &mut self,
        type_: Value<R::Unknown>,
        mark: Option<Class>,
        to: Given,
    ) -> Result<(), Wrong> {
        if self.count.erased == 0 {
            let erases = to != Given::Name || mark == Some(Class::Ghost);
            let inside = self.held_inside(to)?;
            match self.held(mark, type_, inside) {
                Ok(Held::Ghost) if erases => {}
                Ok(_) | Err(Refusal::Stuck(_)) => {
                    self.count.events.push(Event::EnterHeld { type_, mark, to });
                    self.flow(Standing::Held {
                        type_,
                        mark,
                        inside,
                    });
                    return Ok(());
                }
                Err(Refusal::Wrong(wrong)) => return Err(wrong),
            }
        }
        self.count.erased += 1;
        Ok(())
    }

    /// How the value a part given `to` is a part of is held: a part a
    /// value is built of, or a field of a tuple, is held inside the value
    /// it builds, which a field held `tracked` holds so; any other part is
    /// held alone. In a tracked function every part but an argument of a
    /// callee is held as the field of a value held `tracked`, and so is
    /// an argument of a tracked callee. The replay reads the same off its position
    /// (`held_position`).
    fn held_inside(&mut self, to: Given) -> Result<Held, Wrong> {
        // Everything a tracked function holds is held as the field of a
        // value held `tracked`, and so is a binder of one.
        if to == Given::TrackedBinder || (self.count.tracked > 0 && to != Given::Binder) {
            return Ok(Held::Tracked);
        }
        match to {
            Given::TrackedBinder => return Ok(Held::Tracked),
            Given::Built | Given::Field => {}
            Given::Binder | Given::Name => return Ok(Held::Linear),
        }
        let Some(&(
            Standing::Held {
                type_,
                mark,
                inside,
            },
            _,
        )) = self.count.flows.last()
        else {
            return Ok(Held::Linear);
        };
        Ok(match self.held(mark, type_, inside) {
            Ok(Held::Tracked) => Held::Tracked,
            Ok(_) | Err(Refusal::Stuck(_)) => Held::Linear,
            Err(Refusal::Wrong(wrong)) => return Err(wrong),
        })
    }

    /// Enters the position of the body of a function.
    pub(crate) fn enter_result(&mut self, type_: Value<R::Unknown>) {
        if self.count.erased == 0 {
            self.count.events.push(Event::EnterResult { type_ });
            self.flow(Standing::Result { type_ });
        } else {
            self.count.erased += 1;
        }
    }

    /// Where a `_` written now would stand.
    #[must_use]
    pub fn standing(&self) -> Standing<R::Unknown> {
        if self.count.erased > 0 {
            return Standing::Erased;
        }
        self.count
            .flows
            .last()
            .map_or(Standing::Untyped, |(standing, _)| *standing)
    }

    /// Whether what is typed here is part of what the checker computes:
    /// a constant standing is around it, inside the function it is in,
    /// erased positions between them included. O(the positions entered
    /// since).
    #[must_use]
    pub fn computed_here(&self) -> bool {
        for (standing, _) in self.count.flows.iter().rev() {
            match standing {
                Standing::Constant { .. } => return true,
                Standing::Result { .. } => return false,
                Standing::Erased | Standing::Held { .. } | Standing::Untyped => {}
            }
        }
        false
    }

    /// Enters a position that is not known to be erased.
    fn flow(&mut self, standing: Standing<R::Unknown>) {
        self.count.serials += 1;
        let serial = self.count.serials;
        self.count.flows.push((standing, serial));
    }

    /// The position what is walked now stands in, for the stamp of a
    /// typed term. O(1).
    pub(crate) fn position(&self) -> Position {
        if self.count.erased > 0 {
            return Position::Erased;
        }
        Position::Counted(self.count.flows.last().map_or(0, |(_, serial)| *serial))
    }

    /// Enters the value of a name whose type is found from the value,
    /// and leaves it: the answer of the first is given to the second.
    pub(crate) fn enter_untyped(&mut self) -> bool {
        let counted = self.count.erased == 0;
        if counted {
            self.flow(Standing::Untyped);
        }
        counted
    }

    pub(crate) fn leave_untyped(&mut self, counted: bool) {
        if counted {
            self.count.flows.pop();
        }
    }

    /// Walks a part given to a name of `type_`: where a driver binds the
    /// part in front of the statement in work, it stands as the value of
    /// that statement does (`Check::bind_type`), whatever position the
    /// statement in work stands in. O(1) beside the walk.
    ///
    /// # Errors
    ///
    /// What the class of the type refuses.
    pub fn given_to_name<T>(
        &mut self,
        type_: Value<R::Unknown>,
        walk: impl FnOnce(&mut Self) -> T,
    ) -> Result<T, Wrong> {
        self.enter_held(type_, None, crate::rules::count::Given::Name)?;
        let walked = walk(self);
        self.leave();
        Ok(walked)
    }

    /// Marks where a part stands that is walked later. O(1).
    pub fn later(&mut self) -> Later<R::Unknown, R::Place> {
        let splice = (self.count.erased == 0).then(|| {
            self.count.events.push(Event::Splice { start: 0, end: 0 });
            self.count.events.len() as u32 - 1
        });
        self.count.paths.push(self.count.open_branches.clone());
        Later {
            splice,
            erased: self.count.erased,
            serial: self.count.flows.last().map_or(0, |(_, serial)| *serial),
            standing: self.standing(),
            place: self.count.place,
            path: self.count.paths.len() as u32 - 1,
        }
    }

    /// Reads the path where `later` stood while `read` runs: `spent` and
    /// `opened_into_names` answer of the uses before it, on the path to
    /// it, as a search answered later than where it stood asks. O(1).
    pub fn as_at<T>(
        &mut self,
        later: &Later<R::Unknown, R::Place>,
        read: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let Some(splice) = later.splice else {
            return read(self);
        };
        let outer = self.count.reading_at.replace((splice, later.path));
        let answer = read(self);
        self.count.reading_at = outer;
        answer
    }

    /// The `match`es open on the path being read, and the event before
    /// which it ends.
    fn path_read(&self) -> (Option<u32>, &[(u32, Vec<u32>)]) {
        match self.count.reading_at {
            Some((splice, path)) => (
                Some(splice),
                self.count
                    .paths
                    .get(path as usize)
                    .map_or(&[][..], Vec::as_slice),
            ),
            None => (None, &self.count.open_branches),
        }
    }

    /// A token whoever searches found for a binder a call left out,
    /// where `later` marked the binder: `walk` walks the part found
    /// there, a local or a field of one, which is used there as a part
    /// written there would be. O(1) beside the walk.
    pub fn found_at<T>(
        &mut self,
        later: &Later<R::Unknown, R::Place>,
        walk: impl FnOnce(&mut Self) -> T + Send,
    ) -> T {
        self.resume(later, (), |check, ()| walk(check)).0
    }

    /// Walks a part where `later` marked it: the events of the walk are
    /// replayed there, and the walk stands as the part stood. The answer
    /// is that of the walk, and whether a call that is no term was typed
    /// in it, which is not told the statement around this call. O(1)
    /// beside the walk. What was walked before and kept with `later`
    /// is handed to the walk as `kept`: it was made in the position
    /// `later` stands the walk in again.
    pub fn resume<K, T>(
        &mut self,
        later: &Later<R::Unknown, R::Place>,
        kept: K,
        walk: impl FnOnce(&mut Self, K) -> T + Send,
    ) -> (T, Verdict) {
        let erased = std::mem::replace(&mut self.count.erased, later.erased);
        let flows = std::mem::replace(&mut self.count.flows, vec![(later.standing, later.serial)]);
        let place = std::mem::replace(&mut self.count.place, later.place);
        let around = self.raised();
        let head = self.count.events.len();
        if later.splice.is_some() {
            self.count.events.push(Event::Spliced { count: 0 });
        }
        let stands = later.splice.or(self.count.standing_at);
        let standing = std::mem::replace(&mut self.count.standing_at, stands);
        let answer = walk(self, kept);
        self.count.standing_at = standing;
        if let Some(splice) = later.splice {
            let end = self.count.events.len();
            self.count.events[head] = Event::Spliced {
                count: (end - head - 1) as u32,
            };
            self.count.events[splice as usize] = Event::Splice {
                start: head as u32 + 1,
                end: end as u32,
            };
            self.count.splices.insert(head as u32 + 1, splice);
        }
        self.count.erased = erased;
        self.count.flows = flows;
        self.count.place = place;
        let raised = self.verdict_since(around);
        self.bound_since(around);
        (answer, raised)
    }

    /// Walks a part before the rule that says where it stands: the
    /// events of the walk are passed over where they are, and replayed
    /// where `stands` is told the answer. A tuple that makes its own type
    /// walks its fields to find their types, and each stands in its
    /// field once the type is made. O(1) beside the walk.
    pub fn apart<T>(&mut self, walk: impl FnOnce(&mut Self) -> T + Send) -> (T, Apart) {
        let head = self.count.events.len();
        self.count.events.push(Event::Spliced { count: 0 });
        let answer = walk(self);
        let end = self.count.events.len();
        self.count.events[head] = Event::Spliced {
            count: (end - head - 1) as u32,
        };
        let apart = Apart {
            start: head as u32 + 1,
            end: end as u32,
        };
        (answer, apart)
    }

    /// Says that a part walked apart stands here.
    pub fn stands(&mut self, apart: Apart) {
        if self.count.erased == 0 && apart.start != apart.end {
            let splice = self.count.events.len() as u32;
            self.count.events.push(Event::Splice {
                start: apart.start,
                end: apart.end,
            });
            self.count.splices.insert(apart.start, splice);
        }
    }

    /// Says that what was just written holds a call that is no term:
    /// the value of the statement in work, where a part walked later
    /// found one.
    pub fn gives_new_value(&mut self) {
        self.count.new_values += 1;
    }

    /// Says that what was just written holds what a sequence holds: a
    /// part bound in front of a statement of it was counted as bound
    /// there, and the sequence, as a part of what holds it, gives a new
    /// value, or one where a member not decided yet is an action.
    pub fn gives(&mut self, holds: &Holds<R::Unknown>) {
        match holds.verdict {
            Verdict::NoTerm => self.count.new_values += 1,
            Verdict::Undecided => self.count.undecided.extend_from_slice(&holds.members),
            Verdict::Term => {}
        }
    }

    /// Leaves the position entered last.
    pub(crate) fn leave(&mut self) {
        if self.count.erased > 0 {
            self.count.erased -= 1;
        } else {
            self.count.events.push(Event::Leave);
            self.count.flows.pop();
        }
    }

    /// A local a rule bound, with the mark of its binder; `inside` is the
    /// subject it is a field of, and `field` the number of the field.
    pub(crate) fn bound(
        &mut self,
        local: Value<R::Unknown>,
        mark: Option<Class>,
        inside: Option<u32>,
        field: u32,
    ) {
        self.bound_from(local, mark, (inside, field), None, None);
    }

    /// A name a sequence binds to a value, with the mark of its binder:
    /// `entered` is where the position of the value was entered, so that
    /// the name is closed where its value is.
    pub(crate) fn bound_to(
        &mut self,
        local: Value<R::Unknown>,
        mark: Option<Class>,
        entered: Entry,
    ) {
        self.bound_from(local, mark, (None, 0), None, entered.0);
    }

    /// A local whose value the checker computes: a key, a binder whose
    /// type is a sort or a family of types of a function that runs, or a
    /// constant of a sequence (`language/values.md`, Constants and
    /// keys). It is closed, and has the class of its type.
    pub(crate) fn bound_constant(&mut self, local: Value<R::Unknown>) {
        if let Value::Local(local) = local {
            let place = self.count.place;
            self.state.region.locals[local.0].origin = if self.count.erased > 0 {
                Origin::Bound(Holding::Erased)
            } else {
                Origin::Constant
            };
            self.log(Event::Bind {
                local,
                mark: None,
                inside: None,
                field: 0,
                value: None,
                place,
            });
        }
    }

    /// Where the next event of the log goes: a statement that binds a
    /// value takes it before it enters the position of the value.
    pub(crate) fn entry(&self) -> Entry {
        Entry((self.count.erased == 0).then_some(self.count.events.len() as u32))
    }

    /// Where the walk of a part begins, asked before it is walked: a
    /// statement that binds it in front of the one in work reads its
    /// walk from there. O(1), and nothing is logged.
    pub fn began(&self) -> Began {
        Began(self.entry(), self.raised())
    }

    /// Enters the position of a part the checker computes, of a type.
    /// Where it stands where code runs, what it computes to is asked at
    /// the replay (`constant.rs`); `constant_ends` gives it.
    pub(crate) fn enter_constant(&mut self, type_: Value<R::Unknown>, computes: Computes) -> Entry {
        if self.count.erased > 0 {
            self.count.erased += 1;
            return Entry(None);
        }
        let entry = Entry(Some(self.count.events.len() as u32));
        let place = self.count.place;
        self.count.events.push(Event::EnterConstant {
            type_,
            value: None,
            computes,
            place,
        });
        self.flow(Standing::Constant { type_ });
        entry
    }

    /// Walks a part the checker computes, `constant e` where its type is
    /// found from it: its value is then bound in front of its statement
    /// as a constant (`Writes::bind_in_front`).
    ///
    /// # Errors
    ///
    /// What `walk` refuses.
    pub fn computed<E>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<crate::rules::typed::Walked<R::Unknown>, E> {
        // Walked apart: its events, the standing among them, stand where
        // the statement that binds it takes it.
        self.walked_apart(|check| {
            let entry = check.enter_constant(Value::sort(None), Computes::Always);
            let walked = walk(check);
            if let Ok(typed) = &walked
                && let Ok(value) = check.value(typed)
            {
                check.constant_ends(entry, value, typed.type_());
            }
            check.leave();
            walked
        })
    }

    /// What the part of a constant standing computes to, and its type
    /// where it was found from the value.
    pub(crate) fn constant_ends(
        &mut self,
        entry: Entry,
        value: Value<R::Unknown>,
        type_: Value<R::Unknown>,
    ) {
        if let Some(event) = entry.0
            && let Some(Event::EnterConstant {
                value: given,
                type_: stated,
                ..
            }) = self.count.events.get_mut(event as usize)
        {
            *given = Some(value);
            *stated = type_;
        }
    }

    /// A field a `match` or a statement bound out of a value, with the
    /// mark of its binder; `inside` is the subject it is a field of and
    /// the number of the field.
    /// Marks the fields of the branch entered now, which the next
    /// `count` binds logs: its driver then says where each stands.
    pub(crate) fn branch_fields_begin(&mut self, count: usize) {
        self.count.branch_fields = (self.count.events.len() as u32, count as u32);
    }

    /// Says where a field of the branch entered last stands in the source,
    /// for what is said of its binder: a rule binds the fields before the
    /// driver is offered the branch, where the place in force is still
    /// that of what came before. O(the fields of the branch).
    pub fn field_stands_at(&mut self, field: u32, place: R::Place) {
        let (first, count) = self.count.branch_fields;
        let end = (first + count).min(self.count.events.len() as u32);
        for event in &mut self.count.events[first as usize..end as usize] {
            if let Event::Bind {
                field: bound,
                place: at,
                ..
            } = event
                && *bound == field
            {
                *at = place;
                return;
            }
        }
    }

    pub(crate) fn bound_out_of(
        &mut self,
        local: Value<R::Unknown>,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Value<R::Unknown>,
    ) {
        self.bound_from(local, mark, (inside, field), Some(from), None);
    }

    fn bound_from(
        &mut self,
        local: Value<R::Unknown>,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Option<Value<R::Unknown>>,
        value: Option<u32>,
    ) {
        if let Value::Local(local) = local {
            let place = self.count.place;
            let holding = if self.count.erased > 0 {
                Holding::Erased
            } else {
                Holding::Held {
                    mark,
                    tracked: self.count.tracked > 0,
                }
            };
            self.state.region.locals[local.0].origin = match from {
                Some(from) => Origin::Field { holding, from },
                None => Origin::Bound(holding),
            };
            self.log(Event::Bind {
                local,
                mark,
                inside,
                field,
                value,
                place,
            });
        }
    }

    /// What may not end stands here: refused where nothing runs, or in a
    /// tracked function, which the replay says where it is not known
    /// now.
    pub(crate) fn may_not_end_here(&mut self) {
        let place = self.count.place;
        if self.count.erased > 0 || self.count.tracked > 0 {
            self.fault(FaultKind::MayNotEndErased, None, None);
        } else {
            self.log(Event::MayNotEnd { place });
        }
    }

    /// Marks where a statement of the sequence in work begins, for the
    /// statements a driver binds in front of it (`in_front`): the replay
    /// keeps how many positions stand there. O(1).
    pub fn statement_depth(&mut self) -> StatementDepth {
        if self.count.erased > 0 {
            return StatementDepth(None);
        }
        self.count.events.push(Event::Begins);
        StatementDepth(Some(self.count.events.len() as u32 - 1))
    }

    /// Writes a statement bound in front of the statement in work, which
    /// began at `depth`: its events stand where the statement in work
    /// began, outside every position entered since, as the kernel walks
    /// it among the statements of its sequence (`Event::Front`). So the
    /// log of a sequence is one whichever run wrote it.
    pub fn in_front<P, T>(
        &mut self,
        depth: StatementDepth,
        part: P,
        write: impl FnOnce(&mut Self, P) -> T + Send,
    ) -> T {
        let began = depth.0.filter(|_| self.count.erased == 0);
        if let Some(began) = began {
            self.count.events.push(Event::Front { began });
            let front = self.count.events.len() as u32 - 1;
            self.count.fronts.push((began, front));
        }
        let written = write(self, part);
        if began.is_some() {
            self.count.events.push(Event::EndFront);
            self.count.fronts.pop();
        }
        written
    }

    /// The rule of a variable: it has the type of its binder, and it is
    /// used where it stands.
    pub(crate) fn mention_local(&mut self, local: Local<R::Unknown>) -> Value<R::Unknown> {
        let place = self.count.place;
        if self.count.erased == 0 {
            let event = self.count.events.len() as u32;
            let stands = self.count.standing_at.unwrap_or(event);
            self.count
                .uses
                .entry(local)
                .or_default()
                .push((event, stands));
        }
        self.log(Event::Use { local, place });
        self.state.region.locals[local.0].type_
    }

    pub(crate) fn erased_mention(&mut self) {
        let place = self.count.place;
        self.log(Event::ErasedMention { place });
    }

    /// A call of a function, erased or not, with the verdict of the
    /// rule: a call that is no term gives a new value, and stands only
    /// where code runs. `members` are those not decided yet that the
    /// verdict leans on; `runs_action` says the callee is an action that
    /// runs.
    pub(crate) fn called(
        &mut self,
        kind: Kind,
        verdict: Verdict,
        members: &[Leaned<R::Unknown>],
        runs_action: bool,
    ) {
        let place = self.count.place;
        match verdict {
            Verdict::NoTerm if self.count.erased > 0 => {
                self.fault(FaultKind::NoTermWhereNothingRuns, None, None);
            }
            Verdict::NoTerm => self.count.new_values += 1,
            Verdict::Undecided if self.count.erased > 0 => {
                for &member in members {
                    self.run.leans(member, place);
                }
            }
            Verdict::Undecided => {
                self.count.undecided.extend_from_slice(members);
                let start = self.count.leans.len() as u32;
                self.count.leans.extend_from_slice(members);
                let end = self.count.leans.len() as u32;
                self.log(Event::Leans { start, end, place });
            }
            Verdict::Term => {}
        }
        let no_term = verdict == Verdict::NoTerm;
        let erased = kind == Kind::Erased;
        let checked = kind == Kind::Checked;
        if erased || no_term || checked {
            self.log(Event::Call {
                erased,
                checked,
                no_term,
                runs_action,
                place,
            });
        }
    }

    /// A reason the member in work is an action, where what is typed now
    /// runs: the replay says whether it does.
    pub(crate) fn reason(&mut self, reason: Reason, decided: Option<bool>) {
        if self.count.erased > 0 || self.count.tracked > 0 {
            return;
        }
        match (reason, decided) {
            (_, Some(false)) => {}
            (_, Some(true)) => self.count.acted += 1,
            (Reason::Member(member), None) => self.count.leans.push(Leaned::Member(member)),
            (Reason::Own, None) => self.count.acted += 1,
        }
        self.count.events.push(Event::Reason(reason));
    }

    /// Says that the part walked next is given whole to a binder of a
    /// constructor, of a former or of a tuple, or that no such part
    /// starts here.
    pub(crate) fn given_starts(&mut self, built: bool) {
        self.count.built_at = (built && self.count.erased == 0).then_some(self.count.events.len());
    }

    /// Whether what is typed now is the whole of a part given to a
    /// constructor or to a tuple: the name of a definition there is held,
    /// and runs nothing. It is, where nothing was logged since the part
    /// started.
    #[must_use]
    pub fn given_whole(&self) -> bool {
        self.count.built_at == Some(self.count.events.len())
    }

    /// Tells whoever runs the rules that what stands here is refused
    /// where a member not decided yet is an action.
    pub(crate) fn lean_here(&mut self, leaned: Leaned<R::Unknown>) {
        let place = self.count.place;
        self.run.leans(leaned, place);
    }

    pub(crate) fn called_through_not_known(&mut self) {
        self.fault(FaultKind::CalledThroughNotKnown, None, None);
    }

    pub(crate) fn called_through_may_not_end(&mut self) {
        self.fault(FaultKind::CalledThroughMayNotEnd, None, None);
    }

    /// Whether a call here is compiled where its callee runs
    /// (`language/values.md`, Keys): it stands where code runs, which the
    /// positions around say. A value held `ghost` by the class of its type
    /// alone is no position where nothing is compiled. Nothing in the body
    /// of a tracked function or of a function the checker runs is
    /// compiled. A tracked callee, which emits no code, is told by where
    /// its arguments go (`Given::TrackedBinder`). O(1).
    pub(crate) fn compiled_here(&self) -> bool {
        self.count.erased == 0 && self.count.checked == 0 && self.count.tracked == 0
    }

    /// `join` says the function is that of a join point: its body may
    /// read what is around it, but no value used once (`join.rs`).
    pub(crate) fn function_begins(
        &mut self,
        kind: Kinded<R::Unknown>,
        framed: Framed,
    ) -> FunctionMark {
        self.log(Event::Function { kind, framed });
        if kind == Kinded::Is(Kind::Tracked) {
            self.count.tracked += 1;
        }
        if kind == Kinded::Is(Kind::Checked) {
            self.count.checked += 1;
        }
        FunctionMark {
            surely: self.count.acted,
            leans: self.count.leans.len() as u32,
            raised: self.raised(),
        }
    }

    /// The end of a function: what its body ran, for a call through it.
    /// The calls of its body are those of the function, not of what
    /// holds it.
    pub(crate) fn function_ends(&mut self, kind: Kinded<R::Unknown>, begun: FunctionMark) -> Ran {
        let place = self.count.place;
        self.log(Event::EndFunction { place });
        if kind == Kinded::Is(Kind::Tracked) {
            self.count.tracked -= 1;
        }
        if kind == Kinded::Is(Kind::Checked) {
            self.count.checked -= 1;
        }
        self.bound_since(begun.raised);
        if self.count.acted > begun.surely {
            Ran::Action
        } else if self.count.leans.len() as u32 > begun.leans {
            Ran::Leans {
                start: begun.leans,
                end: self.count.leans.len() as u32,
            }
        } else {
            Ran::Nothing
        }
    }

    /// The end of the rest of a sequence a label made its body: what it
    /// runs is what the sequence runs, so its calls stay those of the
    /// sequence.
    pub(crate) fn rest_ends(&mut self, kind: Kinded<R::Unknown>, _begun: FunctionMark) {
        let place = self.count.place;
        self.log(Event::EndFunction { place });
        if kind == Kinded::Is(Kind::Tracked) {
            self.count.tracked -= 1;
        }
        if kind == Kinded::Is(Kind::Checked) {
            self.count.checked -= 1;
        }
    }

    /// The members not decided yet of a range of those leaned on.
    pub(crate) fn leaned(&self, start: u32, end: u32) -> &[Leaned<R::Unknown>] {
        &self.count.leans[start as usize..end as usize]
    }

    /// The branches of a `match` begin, on the subject taken apart at
    /// that event, where one was, of that value.
    pub(crate) fn branches_begin(&mut self, subject: Option<u32>, value: Value<R::Unknown>) {
        if self.count.erased == 0 {
            let event = self.count.events.len() as u32;
            self.count.open_branches.push((event, Vec::new()));
        }
        let subject = subject.map(|subject| (subject, value));
        self.log(Event::Branches { subject });
    }

    pub(crate) fn branch_begins(&mut self) {
        self.branch_opens();
        self.log(Event::Branch);
    }

    /// Notes that a branch of the innermost `match` begins here.
    fn branch_opens(&mut self) {
        if self.count.erased == 0 {
            let event = self.count.events.len() as u32;
            if let Some((_, branches)) = self.count.open_branches.last_mut() {
                branches.push(event);
            }
        }
    }

    /// The function of the join point `local` ended.
    pub(crate) fn join_function_ends(&mut self, local: Local<R::Unknown>) {
        self.log(Event::JoinEnds { local });
    }

    /// A call of the join point `local`.
    pub(crate) fn join_point_called(&mut self, local: Local<R::Unknown>) {
        self.log(Event::JoinCalled { local });
    }

    /// The end of a path whose value is of a type: where no constructor of
    /// it can be built, control never reaches it (rule 5 of Rules), and
    /// what the path leaves is excused.
    pub(crate) fn value_ends_path(&mut self, type_: Value<R::Unknown>) {
        if matches!(self.built(type_), Ok(crate::rules::built::Built::Never)) {
            self.log(Event::Unreached);
        }
    }

    /// A branch no value reaches: of a constructor that does not fit or
    /// is never built, or a default that stands for none.
    pub(crate) fn unreached_branch_begins(&mut self) {
        self.branch_opens();
        self.log(Event::Branch);
        self.log(Event::Unreached);
    }

    /// A variable the branch in work learns the value of, which the
    /// rule has defined: the replay defines it again where the branch
    /// stands, since a class may be asked there.
    pub(crate) fn refined(&mut self, local: Local<R::Unknown>, value: Value<R::Unknown>) {
        self.log(Event::Refine { local, value });
    }

    /// How many constructors fit the type of a subject taken apart, once
    /// its rule knows.
    pub(crate) fn subject_fits(&mut self, subject: Option<u32>, fitting: u32) {
        if let Some(event) = subject
            && let Some(Event::EnterSubject {
                kind: SubjectKind::Taken { constructors, .. },
                ..
            }) = self.count.events.get_mut(event as usize)
        {
            *constructors = fitting;
        }
    }

    /// Says that the branch in work is the default branch of the
    /// subject taken apart.
    pub(crate) fn default_begins(&mut self, subject: Option<u32>) {
        let Some(event) = subject else {
            return;
        };
        self.log(Event::GivenBack { subject: event });
    }

    pub(crate) fn branch_ends(&mut self) {
        let place = self.count.place;
        self.log(Event::EndBranch { place });
    }

    pub(crate) fn branches_end(&mut self) {
        if self.count.erased == 0 {
            self.count.open_branches.pop();
        }
        self.log(Event::EndBranches);
    }

    /// Whether a statement on the path to what is walked now opened
    /// `local` into names, one for each field: its fields are those
    /// names, and a search reads them and not the local. O(the uses of
    /// the local).
    #[must_use]
    pub fn opened_into_names(&self, local: Local<R::Unknown>) -> bool {
        let Some(uses) = self.count.uses.get(&local) else {
            return false;
        };
        let (until, open) = self.path_read();
        'uses: for &(event, stands) in uses.iter().rev() {
            if until.is_some_and(|until| event >= until) {
                continue;
            }
            for (_, branches) in open {
                if let Some(&current) = branches.last()
                    && branches.first().is_some_and(|&first| first <= stands)
                    && stands < current
                {
                    continue 'uses;
                }
            }
            if let Some(before) = (event as usize).checked_sub(1)
                && let Some(Event::EnterSubject {
                    kind: SubjectKind::Opened { .. },
                    ..
                }) = self.count.events.get(before)
            {
                return true;
            }
        }
        false
    }

    /// Where the path to what is walked now used `local`, or a part of
    /// it that holds the field path `path`: a use of the local, or of a
    /// field read of it on the way to the path, that stands on the path
    /// and not in an earlier branch of a `match` whose branches are still
    /// being walked. A use whose position the replay finds erased is
    /// taken as one too: what asks is a search, which the replay checks.
    /// O(the uses of the local, each the fields read of it).
    #[must_use]
    pub fn spent(&self, local: Local<R::Unknown>, path: &[u32]) -> Option<R::Place> {
        self.spent_reading(local, path, true)
    }

    /// As `spent`, of a use that read a field of the local on the way:
    /// the field at `path` of a record a statement opened is the name it
    /// gave the field, and a use of the record whole is the opening's.
    #[must_use]
    pub fn spent_through_field(&self, local: Local<R::Unknown>, path: &[u32]) -> Option<R::Place> {
        self.spent_reading(local, path, false)
    }

    fn spent_reading(
        &self,
        local: Local<R::Unknown>,
        path: &[u32],
        whole: bool,
    ) -> Option<R::Place> {
        let uses = self.count.uses.get(&local)?;
        let (until, open) = self.path_read();
        'uses: for &(event, stands) in uses.iter().rev() {
            if until.is_some_and(|until| event >= until) {
                continue;
            }
            for (_, branches) in open {
                if let Some(&current) = branches.last()
                    && branches.first().is_some_and(|&first| first <= stands)
                    && stands < current
                {
                    continue 'uses;
                }
            }
            let Some(&Event::Use { place, .. }) = self.count.events.get(event as usize) else {
                continue;
            };
            // The fields read of it, the first read first: the subjects
            // around the use, innermost first. A use that begins the walk
            // of a part walked apart stands where its splice does.
            let mut read = Vec::new();
            let mut at = event as usize;
            while let Some(before) = at.checked_sub(1) {
                match self.count.events[before] {
                    Event::EnterSubject {
                        kind: SubjectKind::Project { field, .. },
                        ..
                    } => read.push(field),
                    // A record a pattern opens is not used: its names are.
                    Event::EnterSubject {
                        kind: SubjectKind::Opened { .. },
                        ..
                    } => continue 'uses,
                    Event::Spliced { .. } => match self.count.splices.get(&(at as u32)) {
                        Some(&splice) => {
                            at = splice as usize;
                            continue;
                        }
                        None => break,
                    },
                    _ => break,
                }
                at = before;
            }
            if (whole || !read.is_empty())
                && read.iter().zip(path).all(|(one, other)| one == other)
                && read.len() <= path.len()
            {
                return Some(place);
            }
        }
        None
    }

    /// Asks what a rule owes of a class: now where the class is known, at
    /// the replay where it waits on an unknown, and when the block ends
    /// where it reads a `type` that lacks constructors.
    pub(crate) fn oblige(&mut self, obligation: Obligation<R::Unknown>) -> Result<(), Wrong> {
        let place = self.count.place;
        if self.count.declaring {
            self.count.events.push(Event::Oblige(obligation, place));
            return Ok(());
        }
        match self.judge_whole(obligation) {
            Ok(Some(None)) => Ok(()),
            Ok(Some(Some(kind))) => {
                self.fault(kind, None, None);
                Ok(())
            }
            Ok(None) => {
                self.count.owed.push((obligation, place));
                Ok(())
            }
            Err(Refusal::Stuck(_)) => {
                self.count.events.push(Event::Oblige(obligation, place));
                Ok(())
            }
            Err(Refusal::Wrong(wrong)) => Err(wrong),
        }
    }

    /// What an obligation refuses; none where the answer read a `type`
    /// that lacks constructors, and so is not final.
    fn judge_whole(
        &mut self,
        obligation: Obligation<R::Unknown>,
    ) -> Rule<'s, Option<Option<FaultKind>>, R> {
        match self.answered(|check| check.judge(obligation)) {
            Answered::Final(judged) => Ok(Some(judged?)),
            Answered::NotFinal(_) => Ok(None),
        }
    }

    fn judge(&mut self, obligation: Obligation<R::Unknown>) -> Rule<'s, Option<FaultKind>, R> {
        Ok(match obligation {
            Obligation::Fits { mark, type_ } => self.class_of(type_)?.refuses(mark),
            Obligation::Unchanged { mark, type_ } => self
                .class_of(type_)?
                .changed_by(mark)
                .then_some(FaultKind::MarkDoesNotFit),
            Obligation::Belongs { type_, sort } => {
                (!self.class_of(type_)?.belongs(sort)).then_some(FaultKind::ClassDoesNotBelong)
            }
            Obligation::NotCounted { type_ } => self
                .class_of(type_)?
                .known_used_once()
                .then_some(FaultKind::CountedInGhostFunction),
            Obligation::Defaulted { mark, type_, given } => {
                match self.held(mark, type_, Held::Linear)? {
                    Held::Free | Held::Linear => Some(FaultKind::DefaultWhereItRuns),
                    Held::Tracked if given => Some(FaultKind::DefaultWhereItRuns),
                    Held::Tracked | Held::Ghost => None,
                }
            }
            Obligation::DefaultedField {
                result,
                mark,
                type_,
                given,
            } => {
                let class = self.class_of(result)?;
                if class.in_program == crate::rules::class::Answer::No
                    && class.used_once == crate::rules::class::Answer::No
                {
                    None
                } else {
                    self.judge(Obligation::Defaulted { mark, type_, given })?
                }
            }
            // The walk first: the class of a function type costs its
            // nesting, and is asked only of a type that holds one.
            Obligation::Unchosen { mark, type_ } => (self.holds_chosen(type_)?
                && self.held(mark, type_, Held::Linear)? != Held::Ghost)
                .then_some(FaultKind::ChosenInProgram),
            Obligation::InProgram { type_ } => (self.class_of(type_)?.in_program
                == crate::rules::class::Answer::No)
                .then_some(FaultKind::ClassDoesNotBelong),
            Obligation::CalledThrough { value } => {
                let forced = self.state.force(&self.run, value)?;
                if let Some(unknown) = self.state.flexible(forced) {
                    return Err(Refusal::Stuck(unknown));
                }
                // A member not decided yet is decided in the kernel's
                // run, which states every one: it answers there.
                match self.known(value, &mut Vec::new())? {
                    crate::rules::action::Verdict::Term
                    | crate::rules::action::Verdict::Undecided => None,
                    crate::rules::action::Verdict::NoTerm => Some(FaultKind::CalledThroughNotKnown),
                }
            }
        })
    }

    /// Says that declarations are in work that are not whole, or that
    /// they are whole: while they are not, what a rule owes of a class is
    /// asked at the replay, since a `type` has its class once its last
    /// constructor is declared.
    pub fn declaring(&mut self, declaring: bool) {
        self.count.declaring = declaring;
    }

    /// The kind of a function type that states none, of these binders
    /// and this result (`class.rs`, `kind_found`), or the unknown that
    /// stands for it where it is not found yet.
    ///
    /// It is not found yet in two cases, and whoever runs the rules
    /// then makes an unknown for it (`Run::kind_unknown`); the term
    /// holds the unknown, so the kind has one place.
    ///
    /// - A class it reads waits on an unknown: the question is kept on
    ///   that unknown and asked again when it is solved (`kind_asked`).
    ///   A rule that reads the kind meanwhile waits (`kind_read`), but
    ///   the rule of a function, which logs it for the replay.
    /// - It reads a `type` of the block that lacks constructors: the
    ///   class of such a type is the least its fields allow, and a
    ///   function type in a field may give the type its class and take
    ///   its kind from it. The kind stands at the least one until the
    ///   type has its last constructor, when all such kinds are found
    ///   together (`kinds_owed`), and is not final until then: a rule
    ///   that branches on it waits on its unknown, as on any (`kind_read`),
    ///   and finding it wakes the rule.
    pub(crate) fn kind_of(
        &mut self,
        binders: Vec<(Option<Class>, Value<R::Unknown>)>,
        result: Value<R::Unknown>,
    ) -> Rule<'s, Kinded<R::Unknown>, R> {
        let (found, unwhole) = self.kind_judged(&binders, result);
        if let (Ok(kind), false) = (&found, unwhole) {
            return Ok(Kinded::Is(*kind));
        }
        let Some(unknown) = self.run.kind_unknown() else {
            return found.map(Kinded::Is);
        };
        let question = KindQuestion {
            unknown,
            binders,
            result,
        };
        self.kind_kept(question, found, unwhole)?;
        Ok(Kinded::Waits(unknown))
    }

    /// The kind found for binders and a result, each `type` that lacks
    /// constructors at the least class, and whether one was read.
    fn kind_judged(
        &mut self,
        binders: &[(Option<Class>, Value<R::Unknown>)],
        result: Value<R::Unknown>,
    ) -> (Rule<'s, Kind, R>, bool) {
        let least = std::mem::replace(&mut self.class_least, true);
        let found = self.answered(|check| check.kind_found(binders, result));
        self.class_least = least;
        let unwhole = !found.is_final();
        (found.value(), unwhole)
    }

    fn kind_kept(
        &mut self,
        question: KindQuestion<R::Unknown>,
        found: Rule<'s, Kind, R>,
        unwhole: bool,
    ) -> Rule<'s, (), R> {
        match found {
            Err(Refusal::Stuck(on)) => self.run.kind_waits(question, on),
            Err(wrong) => return Err(wrong),
            Ok(kind) if unwhole => {
                self.run.kind_stands(question.unknown, kind, false);
                self.count.owed_kinds.push(OwedKind {
                    question,
                    now: kind,
                });
            }
            Ok(kind) => self.run.kind_stands(question.unknown, kind, true),
        }
        Ok(())
    }

    /// Asks a kind again, now that the unknown it waited on is solved.
    ///
    /// # Errors
    ///
    /// What `kind_found` refuses.
    pub fn kind_asked(&mut self, question: KindQuestion<R::Unknown>) -> Rule<'s, (), R> {
        let (found, unwhole) = self.kind_judged(&question.binders, question.result);
        self.kind_kept(question, found, unwhole)
    }

    /// The kind of a function or of a function type for a rule that
    /// branches on it: the rule waits where the kind does, and where it
    /// is the least so far, which is no answer yet.
    pub(crate) fn kind_read(&mut self, closure: ClosureNode) -> Rule<'s, Kind, R> {
        match self.state.kind(&self.run, closure)? {
            Kinding::Is(kind) => Ok(kind),
            Kinding::Least(_, unknown) | Kinding::Waits(unknown) => Err(Refusal::Stuck(unknown)),
        }
    }

    /// The kind of a function type for its class: a class read from a
    /// kind that is the least so far is not final.
    pub(crate) fn kind_of_class(&mut self, closure: ClosureNode) -> Rule<'s, Kind, R> {
        match self.state.kind(&self.run, closure)? {
            Kinding::Is(kind) => Ok(kind),
            Kinding::Least(kind, _) => {
                self.walking.unwhole = true;
                Ok(kind)
            }
            Kinding::Waits(unknown) => Err(Refusal::Stuck(unknown)),
        }
    }

    /// The kind a term holds, for a rule that branches on it.
    pub(crate) fn kind_value(&mut self, kind: Kinded<R::Unknown>) -> Rule<'s, Kind, R> {
        let unknown = match kind {
            Kinded::Is(kind) => return Ok(kind),
            Kinded::Waits(unknown) => unknown,
        };
        match self.run.kind_found(unknown) {
            Some((kind, true)) => Ok(kind),
            Some((_, false)) | None => Err(Refusal::Stuck(unknown)),
        }
    }

    /// The unknown the kind of a function type waits on, if it does: a
    /// driver asks before a rule that branches on the kind, and keeps
    /// its step where it waits.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn kind_waits(&mut self, type_: Value<R::Unknown>) -> Result<Option<R::Unknown>, Wrong> {
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let closure = self.state.region.closures[closure.0];
        Ok(match self.state.kind(&self.run, closure)? {
            Kinding::Waits(unknown) => Some(unknown),
            Kinding::Is(_) | Kinding::Least(..) => None,
        })
    }

    /// The kind of a telescope as a term holds it: stated, or the
    /// unknown that stands for it.
    ///
    /// # Errors
    ///
    /// For a telescope of no function and no function type.
    pub fn kind_written(&self, telescope: &Telescope) -> Result<Kinded<R::Unknown>, Wrong> {
        match telescope.kind() {
            Some(kind) => Ok(Kinded::Is(kind)),
            None => {
                let closure = self.state.region.closures[telescope.closure().0];
                Ok(self.state.shape(&self.run, closure)?.0)
            }
        }
    }

    /// The kind of the function type of a telescope, for a rule that
    /// branches on it.
    ///
    /// # Errors
    ///
    /// The unknown the kind waits on.
    pub fn telescope_kind(&mut self, telescope: &Telescope) -> Rule<'s, Kind, R> {
        match telescope.kind() {
            Some(kind) => Ok(kind),
            None => {
                let closure = self.state.region.closures[telescope.closure().0];
                self.kind_read(closure)
            }
        }
    }

    /// Finds, now that the `type` that lacked constructors has them all,
    /// the kinds that read it: all together, since one may read
    /// another, from the least each stood at and up until none rises,
    /// which is the least kinds that agree with the classes. Each is
    /// then final, which wakes what waited on it. O(the kinds squared)
    /// at worst, each a read of its binders.
    ///
    /// # Errors
    ///
    /// What `kind_found` refuses.
    pub fn kinds_owed(&mut self) -> Rule<'s, (), R> {
        let mut owed = std::mem::take(&mut self.count.owed_kinds);
        // What the turns read of classes tells nothing to what is read
        // around them.
        let turns = self.answered(|check| -> Rule<'s, (), R> {
            // A kind only rises, so each turn but the last raises one.
            for _ in 0..=owed.len() {
                let mut rose = false;
                for kind in &mut owed {
                    let found = check.kind_found(&kind.question.binders, kind.question.result)?;
                    if found != kind.now {
                        kind.now = found;
                        check.run.kind_stands(kind.question.unknown, found, false);
                        rose = true;
                    }
                }
                if !rose {
                    break;
                }
            }
            Ok(())
        });
        turns.value()?;
        for kind in owed {
            self.run.kind_stands(kind.question.unknown, kind.now, true);
        }
        Ok(())
    }

    /// Asks, now that the block is whole, what the rules owed of a class
    /// that read a `type` that lacked constructors, and answers what is
    /// refused.
    ///
    /// # Errors
    ///
    /// The bound of the check, and a type no typed term has.
    pub fn settle_owed(&mut self) -> Result<Faults<'s, R>, Wrong> {
        let place = self.count.place;
        for (obligation, at) in std::mem::take(&mut self.count.owed) {
            self.count.place = at;
            match self.judge(obligation) {
                Ok(None) => {}
                Ok(Some(kind)) => self.fault(kind, None, None),
                Err(Refusal::Stuck(_)) => self.fault(FaultKind::Waits, None, None),
                Err(Refusal::Wrong(wrong)) => return Err(wrong),
            }
        }
        self.count.place = place;
        Ok(std::mem::take(&mut self.count.faults))
    }

    /// Forgets the log of a member that is given up.
    pub fn discard_count(&mut self) {
        self.count.declaring = false;
        self.count.events.clear();
        self.count.uses.clear();
        self.count.splices.clear();
        self.count.open_branches.clear();
        self.count.standing_at = None;
        self.count.faults.clear();
        self.count.flows.clear();
        self.count.held.clear();
        self.count.whole_around.clear();
        self.count.erased = 0;
        self.count.new_values = 0;
        self.count.undecided.clear();
        self.count.tracked = 0;
    }

    /// The reasons the replays since the last call found for a member to
    /// be an action, in the order of the log: for the member in work, or
    /// for the member named, whose function stood around the reason
    /// (`member_begins`).
    pub fn take_reasons(&mut self) -> Vec<(Option<Member>, Reason)> {
        std::mem::take(&mut self.count.reasons)
    }

    /// A reason of the member in work that no part of its body gives:
    /// its type.
    pub(crate) fn own_reason(&mut self) {
        self.count.reasons.push((None, Reason::Own));
    }

    /// Says that what is walked until `member_ends` is the function of
    /// another member of the block, written inside the member in work: a
    /// driver that writes a function given as a field of a record at the
    /// top level as a member of its own says so, and what the function
    /// runs is then a reason of that member alone.
    pub fn member_begins(&mut self, member: Member) {
        let whole = self.given_whole();
        self.count.whole_around.push(whole);
        self.log(Event::Member(member));
    }

    /// The end of the member `member_begins` began: what it logged is no
    /// part of the part around it, which is as whole as it was.
    pub fn member_ends(&mut self) {
        self.log(Event::EndMember);
        if self.count.whole_around.pop() == Some(true) {
            self.count.built_at = Some(self.count.events.len());
        }
    }

    /// Replays the log of the member in work: what the classes and the
    /// count of uses refuse of it, in the order of the log. The log is
    /// empty after.
    ///
    /// # Errors
    ///
    /// The bound of the check, and a type no typed term has.
    pub fn settle(&mut self) -> Result<Faults<'s, R>, Wrong> {
        let mut events = std::mem::take(&mut self.count.events);
        self.count.flows.clear();
        self.count.uses.clear();
        self.count.splices.clear();
        self.count.open_branches.clear();
        self.count.erased = 0;
        self.count.new_values = 0;
        self.count.undecided.clear();
        self.count.tracked = 0;
        let mut replay = Replay::new(events.len());
        let mut outcome = Ok(());
        let refined = self.state.region.refined();
        // The events of a part walked later are replayed where the part
        // stands: `returns` holds where to go on after each, and where
        // the events around it end.
        let (mut index, mut end) = (0, events.len());
        let mut returns: Vec<(usize, usize)> = Vec::new();
        loop {
            if index == end {
                match returns.pop() {
                    Some(back) => (index, end) = back,
                    None => break,
                }
                continue;
            }
            replay.opens_at[index] = replay.opens;
            match events[index] {
                Event::Splice { start, end: last } => {
                    returns.push((index + 1, end));
                    (index, end) = (start as usize, last as usize);
                    continue;
                }
                Event::Spliced { count } => {
                    index += 1 + count as usize;
                    continue;
                }
                _ => {}
            }
            match self.replay(&mut replay, &mut events, index) {
                Ok(()) => {}
                Err(Refusal::Stuck(_)) => {
                    self.fault(FaultKind::Waits, None, None);
                    break;
                }
                Err(Refusal::Wrong(wrong)) => {
                    outcome = Err(wrong);
                    break;
                }
            }
            index += 1;
        }
        self.state.region.restore(refined);
        events.clear();
        self.count.events = events;
        let faults = std::mem::take(&mut self.count.faults);
        outcome.map(|()| faults)
    }

    fn replay(
        &mut self,
        replay: &mut Replay<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        index: usize,
    ) -> Rule<'s, (), R> {
        match events[index] {
            Event::Nothing => {}
            Event::EnterHeld { type_, mark, to } => {
                let at = self.held_position(replay, type_, mark, to)?;
                replay.enter(at, index);
            }
            Event::EnterConstant {
                type_,
                computes,
                place,
                ..
            } => {
                self.count.place = place;
                let at = match computes {
                    _ if replay.erased() => At::Erased,
                    Computes::WhereFree if self.held(None, type_, Held::Linear)? == Held::Ghost => {
                        At::Unheld
                    }
                    Computes::Always | Computes::WhereFree => At::Checked,
                };
                if let (At::Checked, None) = (at, replay.constant) {
                    replay.constant = Some(Computing {
                        event: index as u32,
                        first: replay.slots.len() as u32,
                        faults: self.count.faults.len(),
                        new_values: replay.new_values,
                    });
                }
                replay.enter(at, index);
            }
            Event::EnterResult { type_ } => {
                // The result of a tracked function is held as the field
                // of a value held `tracked`: nothing is counted of a
                // `free` one.
                let inside = if replay.tracked() {
                    Held::Tracked
                } else {
                    Held::Linear
                };
                let at = if replay.erased() {
                    At::Erased
                } else if self.held(None, type_, inside)? == Held::Ghost {
                    At::Unheld
                } else {
                    At::Result
                };
                replay.enter(at, index);
            }
            Event::EnterSubject { kind, place, .. } => {
                self.count.place = place;
                let at = match kind {
                    // Nothing is counted of a subject in an erased
                    // position.
                    _ if replay.erased() => At::Erased,
                    SubjectKind::Held { type_, mark } => {
                        self.held_position(replay, type_, mark, Given::Name)?
                    }
                    SubjectKind::Computed { type_, .. } => {
                        if self.held(None, type_, Held::Linear)? == Held::Ghost {
                            At::Unheld
                        } else {
                            if replay.constant.is_none() {
                                replay.constant = Some(Computing {
                                    event: index as u32,
                                    first: replay.slots.len() as u32,
                                    faults: self.count.faults.len(),
                                    new_values: replay.new_values,
                                });
                            }
                            At::Checked
                        }
                    }
                    SubjectKind::Callee => At::Callee,
                    SubjectKind::Project {
                        whole,
                        field,
                        type_,
                        mark,
                    } => At::Project {
                        whole,
                        field,
                        type_,
                        mark,
                        named: false,
                    },
                    SubjectKind::Taken { .. } => At::Taken {
                        event: index as u32,
                    },
                    SubjectKind::Opened { .. } => At::Opened {
                        event: index as u32,
                    },
                };
                replay.enter(at, index);
            }
            Event::Leave => match replay.leave().map(|entered| (entered.at, entered.event)) {
                Some((At::Taken { event } | At::Opened { event }, _)) => {
                    self.taken(replay, events, event)?;
                }
                Some((
                    At::Project {
                        whole,
                        field,
                        named: false,
                        ..
                    },
                    _,
                )) if !replay.erased() && self.leaves_a_part(whole, field)? => {
                    // A field read of a value with no name leaves the
                    // other fields with nothing to reach them.
                    self.fault(FaultKind::PartLeft, None, None);
                }
                Some((At::Checked, event))
                    if replay.constant.map(|computing| computing.event) == Some(event) =>
                {
                    let computing = replay.constant.take().ok_or(Wrong::Malformed)?;
                    if self.count.faults.len() == computing.faults
                        && replay.new_values == computing.new_values
                    {
                        self.constant_whole(events, event)?;
                    }
                }
                _ => {}
            },
            Event::Bind {
                local,
                mark,
                inside,
                field,
                value,
                place,
            } => {
                let inside_event = inside;
                let (mut inside, opened) = match inside.map(|event| events[event as usize]) {
                    Some(Event::EnterSubject {
                        held: Some(held),
                        opened,
                        ..
                    }) => (held, opened),
                    _ => (Held::Linear, None),
                };
                if replay.tracked() && inside != Held::Ghost {
                    inside = Held::Tracked;
                }
                let origin = self.state.region.locals[local.0].origin;
                let held = if replay.erased() {
                    Held::Ghost
                } else {
                    let type_ = self.state.region.locals[local.0].type_;
                    match (origin, self.held(mark, type_, inside)?) {
                        // A constant is made again at each mention
                        // (`language/values.md`, In code that runs).
                        (Origin::Constant, Held::Ghost) => Held::Ghost,
                        (Origin::Constant, _) => Held::Free,
                        // What the checker computes counts nothing.
                        (_, Held::Ghost) => Held::Ghost,
                        (_, _) if matches!(replay.flow(), At::Checked) => Held::Free,
                        (_, held) => held,
                    }
                };
                // Whether it is a variable of the program: a binding is
                // closed where its value is, a field where what it is
                // taken out of is (`language/values.md`, What is closed).
                let part_closed =
                    |event: Option<u32>| event.is_some_and(|event| replay.closed(event));
                let closed = held == Held::Ghost
                    || match origin {
                        Origin::Made
                        | Origin::Constant
                        | Origin::Allocated
                        | Origin::Bound(Holding::Erased)
                        | Origin::Field {
                            holding: Holding::Erased,
                            ..
                        } => true,
                        // A name of a sequence bound to a value, or to a
                        // field of a value a statement opens.
                        Origin::Bound(Holding::Held { .. }) | Origin::Join { .. } => {
                            part_closed(value.or(inside_event))
                        }
                        Origin::Field {
                            holding: Holding::Held { .. },
                            ..
                        } => part_closed(inside_event),
                    };
                // A path that holds a value of a type no constructor of
                // which can be built has ended (rule 5 of Rules): what it
                // leaves is excused, as after a `match` with no branch, but
                // for the value that ended it, which is held at its class.
                let type_ = self.state.region.locals[local.0].type_;
                let never = matches!(self.built(type_), Ok(crate::rules::built::Built::Never));
                let ends = never && !replay.never_returns;
                replay.never_returns |= never;
                let slot = replay.slots.len() as u32;
                // A field of a record that has a slot is that part of the
                // slot: the record keeps the fields no name takes, and
                // its scope answers for them all.
                let node = match opened {
                    Some(whole) => replay.part(whole, field),
                    None => {
                        replay.bound.push(slot);
                        replay.node(slot, None, 0)
                    }
                };
                replay.slots.push(Slot {
                    local,
                    held,
                    ends,
                    closed,
                    depth: replay.functions.len() as u32,
                    node,
                    place,
                });
                replay.of_local.insert(local, slot);
            }
            Event::Use { local, place } => {
                self.count.place = place;
                self.used(replay, events, local, place)?;
            }
            Event::ErasedMention { place } => {
                self.count.place = place;
                if let Some(At::Once { .. } | At::Copied | At::Result) =
                    replay.positions.last().map(|entered| entered.at)
                {
                    self.fault(FaultKind::ErasedFunctionRuns, None, None);
                }
            }
            Event::Call {
                erased,
                checked,
                no_term,
                runs_action,
                place,
            } => {
                self.count.place = place;
                // A call the checker runs stands on a path it decides
                // (`language/values.md`, Functions the checker runs).
                if checked
                    && !replay.tracked()
                    && replay.runs()
                    && !self.path_decided(replay, events)?
                {
                    self.fault(FaultKind::UndecidedPath, None, None);
                }
                if no_term {
                    replay.opens += 1;
                    replay.new_values += 1;
                    // A new value made here runs.
                    if !matches!(replay.flow(), At::Erased)
                        && let Some(at) = replay.runs_here()
                    {
                        self.count.place = at;
                        self.fault(FaultKind::NothingToLookAt, None, None);
                        self.count.place = place;
                    }
                }
                match replay.flow() {
                    At::Erased if no_term => {
                        self.fault(FaultKind::NoTermWhereNothingRuns, None, None);
                    }
                    _ if replay.tracked() && runs_action => {
                        self.fault(FaultKind::NoTermWhereNothingRuns, None, None);
                    }
                    At::Once { .. } | At::Copied | At::Result if erased => {
                        self.fault(FaultKind::ErasedFunctionRuns, None, None);
                    }
                    _ => {}
                }
            }
            Event::Reason(reason) => {
                if !replay.erased() && !replay.tracked() && !replay.checked() {
                    let member = replay.members.last().copied();
                    self.count.reasons.push((member, reason));
                }
            }
            Event::Member(member) => replay.members.push(member),
            Event::MayNotEnd { place } => {
                if replay.erased() || replay.tracked() {
                    self.count.place = place;
                    self.fault(FaultKind::MayNotEndErased, None, None);
                }
            }
            Event::Begins => {
                replay
                    .begun
                    .insert(index as u32, replay.positions.len() as u32);
            }
            Event::Front { began } => {
                let depth = replay.begun.get(&began).copied().ok_or(Wrong::Malformed)?;
                let depth = (depth as usize).min(replay.positions.len());
                let inside = replay.positions.split_off(depth);
                replay.fronts.push(inside);
            }
            Event::EndFront => {
                let inside = replay.fronts.pop().ok_or(Wrong::Malformed)?;
                replay.positions.extend(inside);
            }
            Event::EndMember => {
                replay.members.pop();
            }
            Event::Leans { start, end, place } => {
                if replay.erased() {
                    for at in start..end {
                        let member = self.count.leans[at as usize];
                        self.run.leans(member, place);
                    }
                }
            }
            Event::Function { kind, framed } => {
                let kind = self.kind_value(kind)?;
                let erased = kind == Kind::Erased || replay.erased();
                let join = framed != Framed::Function;
                if !join {
                    replay.closures.push(replay.functions.len() as u32);
                }
                let in_checker = kind == Kind::Checked
                    || replay
                        .functions
                        .last()
                        .is_some_and(|frame| frame.in_checker);
                let path = replay.path;
                replay.path = match framed {
                    Framed::Function => Path {
                        looping: false,
                        joins: replay.joins.len(),
                        in_checker,
                    },
                    Framed::Loop => Path {
                        looping: true,
                        in_checker,
                        ..path
                    },
                    Framed::Label => Path { in_checker, ..path },
                };
                replay.functions.push(FunctionFrame {
                    tracked: kind == Kind::Tracked,
                    checked: kind == Kind::Checked,
                    in_checker,
                    path,
                    join,
                    constant: replay.constant.take(),
                    bound: replay.bound.len(),
                    never_returns: replay.never_returns,
                });
                replay.never_returns = false;
                replay.enter(if erased { At::Erased } else { At::Result }, index);
            }
            Event::EndFunction { place } => {
                let frame = replay.functions.pop().ok_or(Wrong::Malformed)?;
                if !frame.join {
                    replay.closures.pop();
                }
                self.close(replay, frame.bound, place)?;
                replay.function_never_returned = replay.never_returns;
                replay.never_returns = frame.never_returns;
                replay.path = frame.path;
                replay.constant = frame.constant;
                replay.leave();
            }
            Event::Branches { subject } => {
                let subject = subject.map(|(event, value)| (event, value, replay.closed(event)));
                replay.join_number += 1;
                replay.joins.push(Join {
                    subject,
                    number: replay.join_number,
                    trail: replay.trail.len(),
                    slots: replay.slots.len(),
                    bound: replay.bound.len(),
                    returning: 0,
                    touched: Vec::new(),
                    never_returns: replay.never_returns,
                    first_end: None,
                    given_back: None,
                    refined: None,
                });
            }
            Event::Branch => {
                let refined = self.state.region.refined();
                let join = replay.joins.last_mut().ok_or(Wrong::Malformed)?;
                replay.never_returns = join.never_returns;
                join.refined = refined;
            }
            Event::Unreached => replay.never_returns = true,
            Event::JoinEnds { local } => {
                if replay.function_never_returned {
                    replay.never_ending.insert(local);
                }
            }
            Event::JoinCalled { local } => {
                if replay.never_ending.contains(&local) {
                    replay.never_returns = true;
                }
            }
            Event::Refine { local, value } => {
                self.state.region.refine(local, value);
            }
            Event::GivenBack { subject } => {
                if let Some(&node) = replay.taken.get(&subject)
                    && let Some(used) = replay.nodes[node as usize].used.take()
                {
                    let join = replay.joins.last_mut().ok_or(Wrong::Malformed)?;
                    join.given_back = Some((node, used));
                }
            }
            Event::EndBranch { place } => {
                self.given_back_ends(replay, place)?;
                let refined = replay.joins.last().ok_or(Wrong::Malformed)?.refined;
                let ended = self.branch_ended(replay, place);
                self.state.region.restore(refined);
                ended?;
            }
            Event::EndBranches => {
                let join = replay.joins.pop().ok_or(Wrong::Malformed)?;
                // A `match` on a value out of the program whose branches
                // ran nothing ran nothing.
                if replay
                    .ghost_match
                    .is_some_and(|(depth, _)| replay.joins.len() <= depth)
                {
                    replay.ghost_match = None;
                }
                if join.returning == 0 {
                    replay.never_returns = true;
                } else {
                    replay.never_returns = join.never_returns;
                    for (node, around) in join.touched {
                        let entry = &mut replay.nodes[node as usize];
                        entry.used = entry.joined;
                        (entry.stamp, entry.agree, entry.joined) = around;
                        if !replay.joins.is_empty() {
                            replay.trail.push(node);
                        }
                    }
                }
            }
            Event::Oblige(obligation, place) => {
                self.count.place = place;
                match self.judge_whole(obligation)? {
                    Some(None) => {}
                    Some(Some(kind)) => self.fault(kind, None, None),
                    None => self.count.owed.push((obligation, place)),
                }
            }
            // Read by the loop of the replay.
            Event::Splice { .. } | Event::Spliced { .. } => {}
        }
        Ok(())
    }

    /// Whether the checker decides the path the replay stands on: no loop
    /// that runs is around it, and of each `match` around it, inside the
    /// innermost function, at most one constructor fits or the subject
    /// is closed and the checker computes it to a value form, or one
    /// stuck only at a constant, which each copy decides. Asked where something stands
    /// that only a decided path may hold, so that no other `match` pays
    /// for it. O(the `match`es around, and the steps of each subject).
    fn path_decided(
        &mut self,
        replay: &Replay<R::Unknown, R::Place>,
        events: &[Event<R::Unknown, R::Place>],
    ) -> Rule<'s, bool, R> {
        let path = replay.path;
        if path.in_checker {
            return Ok(true);
        }
        if path.looping {
            return Ok(false);
        }
        for join in replay.joins.iter().skip(path.joins) {
            let Some((event, value, closed)) = join.subject else {
                continue;
            };
            let constructors = match events[event as usize] {
                Event::EnterSubject {
                    kind: SubjectKind::Taken { constructors, .. },
                    ..
                } => constructors,
                _ => 1,
            };
            // A closed subject names no variable a branch refines.
            if constructors > 1 && (!closed || self.stuck_at(value, None)?.is_some()) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The end of the outermost constant standing: what its part
    /// computes to is a value form, or it is `Stuck` (`constant.rs`).
    fn constant_whole(
        &mut self,
        events: &[Event<R::Unknown, R::Place>],
        event: u32,
    ) -> Rule<'s, (), R> {
        let (type_, value, place) = match events[event as usize] {
            Event::EnterConstant {
                type_,
                value: Some(value),
                place,
                ..
            }
            | Event::EnterSubject {
                kind:
                    SubjectKind::Computed {
                        type_,
                        value: Some(value),
                    },
                place,
                ..
            } => (type_, value, place),
            _ => return Ok(()),
        };
        if let Some(stuck) = self.stuck_at(value, Some(type_))? {
            let (local, kind) = match stuck {
                StuckAt::Local(local) => (Some(local), FaultKind::Stuck),
                StuckAt::Path(local) => (Some(local), FaultKind::UndecidedPath),
                StuckAt::Allocated => (None, FaultKind::CheckerMemoryEscapes),
                StuckAt::Call(_) | StuckAt::Unknown => (None, FaultKind::Stuck),
            };
            self.count.faults.push(Fault {
                kind,
                local,
                path: Vec::new(),
                place,
                other: None,
                stuck: Some(stuck),
                type_: None,
            });
        }
        Ok(())
    }

    /// Where a part given to a binder of a type and a mark stands.
    fn held_position(
        &mut self,
        replay: &Replay<R::Unknown, R::Place>,
        type_: Value<R::Unknown>,
        mark: Option<Class>,
        to: Given,
    ) -> Rule<'s, At<R::Unknown>, R> {
        let flow = replay.flow();
        match flow {
            At::Erased => return Ok(At::Erased),
            At::Checked => return Ok(At::Checked),
            // A value built where it is not held has parts that are not
            // held either: what it is built of flows nowhere it runs.
            At::Unheld if matches!(to, Given::Built | Given::Field) => return Ok(At::Unheld),
            _ => {}
        }
        // A part a value is built of is held inside it (`held_inside`),
        // and so is a binder of a tracked function and a field of the
        // result of one.
        let inside = match flow {
            _ if to == Given::TrackedBinder || (replay.tracked() && to != Given::Binder) => {
                Held::Tracked
            }
            At::Once { tracked: true } if matches!(to, Given::Built | Given::Field) => {
                Held::Tracked
            }
            _ => Held::Linear,
        };
        Ok(match self.held(mark, type_, inside)? {
            Held::Ghost if to == Given::Name && mark != Some(Class::Ghost) => At::Unheld,
            Held::Ghost => At::Erased,
            Held::Free if to == Given::Field && matches!(flow, At::Result) => {
                At::Once { tracked: false }
            }
            Held::Free => At::Copied,
            Held::Linear => At::Once { tracked: false },
            Held::Tracked => At::Once { tracked: true },
        })
    }

    /// A use of a local where the replay stands.
    fn used(
        &mut self,
        replay: &mut Replay<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        local: Local<R::Unknown>,
        place: R::Place,
    ) -> Rule<'s, (), R> {
        // The fields read of it, the first read first.
        let mut parts = Vec::new();
        let mut below = replay.positions.len();
        while let Some(At::Project {
            field,
            type_,
            mark,
            named,
            ..
        }) = below
            .checked_sub(1)
            .and_then(|top| replay.positions.get_mut(top))
            .map(|entered| &mut entered.at)
        {
            *named = true;
            parts.push((*field, *type_, *mark));
            below -= 1;
        }
        let base = match below.checked_sub(1) {
            Some(top) => replay.positions[top].at,
            None => At::Once { tracked: false },
        };
        if let At::Erased | At::Unheld = base {
            return Ok(());
        }
        let (local, parts) = self.through_refined(local, parts)?;
        let Some(&slot) = replay.of_local.get(&local) else {
            return Ok(());
        };
        // A value used once used here runs.
        if replay.slots[slot as usize].held.once()
            && let Some(at) = replay.runs_here()
        {
            self.count.place = at;
            self.fault(FaultKind::NothingToLookAt, None, None);
            self.count.place = place;
        }
        let closed = replay.slots[slot as usize].closed;
        if !closed {
            replay.opens += 1;
        }
        // What the checker computes counts nothing, and mentions no
        // variable of the program bound outside it.
        if let Some(Computing { first, .. }) = replay.constant
            && slot < first
        {
            if !closed {
                self.count.place = place;
                // A local whose value stops at a branch on a variable of
                // the program was written on a path the checker does not
                // decide.
                let value = Value::Local(local);
                let kind = match self.stuck_at(value, None)? {
                    Some(StuckAt::Path(_)) => FaultKind::UndecidedPath,
                    _ => FaultKind::NotClosed,
                };
                self.fault(kind, Some(local), None);
            }
            return Ok(());
        }
        if let At::Checked = base {
            return Ok(());
        }
        if let At::Taken { event } = base
            && let Origin::Constant = self.state.region.locals[local.0].origin
        {
            // A `match` on a constant is decided in each copy.
            replay.decided.insert(event);
        }
        let (whole, depth) = {
            let slot = &replay.slots[slot as usize];
            (slot.held, slot.depth)
        };
        let mut held = whole;
        for &(_, type_, mark) in &parts {
            held = self.held(mark, type_, held)?;
        }
        let path: Vec<u32> = parts.iter().map(|part| part.0).collect();
        let fault = |check: &mut Self, kind, other| {
            check.count.faults.push(Fault {
                kind,
                local: Some(local),
                path: path.clone(),
                place,
                other,
                stuck: None,
                type_: None,
            });
        };
        // A function closes over what is erased alone; the function of
        // a join point is code of the one around it, and reads the rest
        // but a value used once, which it is given.
        if replay
            .closures
            .last()
            .is_some_and(|&closure| depth <= closure)
            && whole != Held::Ghost
        {
            fault(self, FaultKind::Captured, None);
            return Ok(());
        }
        if depth < replay.functions.len() as u32 && matches!(whole, Held::Linear | Held::Tracked) {
            fault(self, FaultKind::JoinCaptured, None);
            return Ok(());
        }
        if matches!(
            self.state.region.locals[local.0].origin,
            Origin::Join { .. }
        ) && !matches!(base, At::Callee)
        {
            fault(self, FaultKind::JoinNotCalled, None);
            return Ok(());
        }
        let refused = match (base, held) {
            (At::Opened { event }, _) => {
                // Opening a record uses nothing of it: each field is used
                // through the name the pattern gives it, or by its path. A
                // record of no field has no name to carry its use: opening
                // it uses it whole.
                let Event::EnterSubject {
                    kind: SubjectKind::Opened { type_ },
                    ..
                } = events[event as usize]
                else {
                    return Err(Wrong::Malformed.into());
                };
                let no_field = self
                    .record(type_)?
                    .is_some_and(|record| record.fields() == 0);
                let node = replay.locate(slot, &path);
                if let Event::EnterSubject {
                    held: taken,
                    opened,
                    ..
                } = &mut events[event as usize]
                {
                    *taken = Some(held);
                    *opened = Some(node);
                }
                if !no_field {
                    return Ok(());
                }
                None
            }
            (At::Taken { event }, _) => {
                if let Event::EnterSubject { held: taken, .. } = &mut events[event as usize] {
                    *taken = Some(held);
                }
                if held.once() {
                    let node = replay.locate(slot, &path);
                    replay.taken.insert(event, node);
                }
                None
            }
            (At::Callee, _) | (_, Held::Free) => None,
            (_, Held::Ghost) => Some(FaultKind::ErasedUsed),
            (At::Copied, Held::Linear) => Some(FaultKind::Copied),
            (At::Copied | At::Once { tracked: false }, Held::Tracked) => {
                Some(FaultKind::TokenWhereValueRuns)
            }
            _ => None,
        };
        if let Some(kind) = refused {
            fault(self, kind, None);
            // The use is refused once: it still fills the slot, so that
            // no path is then said to lack it.
            if held.once() {
                replay.consume(slot, &path, place);
            }
        } else if held.once()
            && let Some(first) = replay.consume(slot, &path, place)
        {
            fault(self, FaultKind::UsedTwice, Some(first));
        }
        Ok(())
    }

    /// A path of fields from a local, read through what the refinements
    /// in force made it: where a branch knows the local is a constructor
    /// applied, its field is what the branch bound there, and a path
    /// through it is a path from that local (`language/memory.md`,
    /// Records: in the branch `.C` of a `match` on `v`, the paths of `v`
    /// are counted in that branch). O(the fields of the path).
    #[allow(clippy::type_complexity)]
    fn through_refined(
        &mut self,
        mut local: Local<R::Unknown>,
        parts: Vec<(u32, Value<R::Unknown>, Option<Class>)>,
    ) -> Rule<
        's,
        (
            Local<R::Unknown>,
            Vec<(u32, Value<R::Unknown>, Option<Class>)>,
        ),
        R,
    > {
        let mut taken = 0;
        while let Some(&(field, _, _)) = parts.get(taken) {
            let node = self.state.region.locals[local.0];
            let (true, Some(value)) = (node.refined, node.value) else {
                break;
            };
            let Some((rigid, _)) = self.state.constructor_of(&self.run, value)? else {
                break;
            };
            let Some(former) = self.state.former_of(&self.run, rigid.global()) else {
                break;
            };
            let parameters = self.state.parameters(&self.run, former)?;
            let given = rigid
                .arguments
                .unwrap_or(crate::rules::value::Arguments::NONE);
            let position = parameters.checked_add(field).ok_or(Wrong::Malformed)?;
            if position >= given.count {
                break;
            }
            let Some(Value::Local(inner)) = self.state.region.value(given.start + position) else {
                break;
            };
            local = inner;
            taken += 1;
        }
        let mut parts = parts;
        parts.drain(..taken);
        Ok((local, parts))
    }

    /// Whether a record has a field used once other than one field.
    fn leaves_a_part(&mut self, whole: Value<R::Unknown>, read: u32) -> Rule<'s, bool, R> {
        let Some(mut record) = self.record(whole)? else {
            return Ok(false);
        };
        for field in 0..record.fields() {
            let Some(telescope) = &mut record.telescope else {
                break;
            };
            let mark = self.next_binder(telescope)?.mark;
            let type_ = self.parameter(telescope)?;
            let variable = self.state.region.local(type_);
            self.give(telescope, variable)?;
            if field != read && self.held(mark, type_, Held::Linear)?.once() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The end of a subject taken apart: how it is held, for its fields,
    /// and whether a `match` that runs may look at it.
    fn taken(
        &mut self,
        replay: &mut Replay<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        event: u32,
    ) -> Rule<'s, (), R> {
        let Event::EnterSubject {
            kind, held, place, ..
        } = events[event as usize]
        else {
            return Err(Wrong::Malformed.into());
        };
        let (type_, mut constructors, environment) = match kind {
            SubjectKind::Taken {
                type_,
                constructors,
                environment,
            } => (type_, constructors, environment),
            SubjectKind::Opened { type_ } => (type_, 1, None),
            _ => return Err(Wrong::Malformed.into()),
        };
        let own = match held {
            Some(held) => held,
            None => self.held(None, type_, Held::Linear)?,
        };
        // Where a value nothing keeps flows, a call still runs, and so
        // does a `match` on a value in the program: it takes it apart
        // there. One on a value out of the program runs nothing.
        let erased = match replay.flow() {
            At::Erased | At::Checked => true,
            At::Unheld => own == Held::Ghost,
            _ => false,
        };
        // The constructors that fit counted, and those a default branch
        // stood for: where the answer matters, each is asked whether it
        // fits and can be built, once.
        let mut counted = false;
        let mut count = |check: &mut Self, constructors: &mut u32| -> Rule<'s, (), R> {
            if let (false, true, Some(environment)) = (counted, *constructors > 1, environment) {
                *constructors = check.fitting(type_, environment)?;
                counted = true;
            }
            Ok(())
        };
        // One on a value out of the program runs where its branches do,
        // which is known when they are read.
        if let (At::Unheld, Held::Ghost, false) = (replay.flow(), own, replay.tracked()) {
            count(self, &mut constructors)?;
            if constructors > 1 {
                replay.ghost_match = Some((replay.joins.len(), place));
            }
        }
        let held = if erased { Held::Ghost } else { own };
        if let Event::EnterSubject { held: taken, .. } = &mut events[event as usize] {
            *taken = Some(held);
        }
        let in_program = matches!(held, Held::Free | Held::Linear);
        // A value in the program of a type with no tag is taken apart as
        // one out of it: no tag tells its constructors apart.
        let untagged = in_program && constructors > 1 && !self.tagged(type_)?;
        let asked = (!in_program || untagged) && !erased && !replay.tracked();
        if asked {
            count(self, &mut constructors)?;
        }
        if constructors > 1 && asked && !replay.decided.contains(&event) {
            self.count.place = place;
            self.fault(FaultKind::NothingToLookAt, None, None);
            // A value out of the program: its type says why.
            if !in_program && let Some(fault) = self.count.faults.last_mut() {
                fault.type_ = Some(type_);
            }
        }
        Ok(())
    }

    /// The end of a default branch that was given the scrutinee back:
    /// the branch used it, as the other branches did by taking it apart,
    /// or it is a path that ends without using it. Either way the slot
    /// is filled after, as the `match` left it, and is no slot the
    /// branch filled on its own.
    fn given_back_ends(
        &mut self,
        replay: &mut Replay<R::Unknown, R::Place>,
        place: R::Place,
    ) -> Rule<'s, (), R> {
        let join = replay.joins.last_mut().ok_or(Wrong::Malformed)?;
        let Some((node, first)) = join.given_back.take() else {
            return Ok(());
        };
        let trail = join.trail;
        let entry = &mut replay.nodes[node as usize];
        if entry.used.is_some() {
            if let Some(at) = replay.trail[trail..]
                .iter()
                .rposition(|filled| *filled == node)
            {
                replay.trail.remove(trail + at);
            }
            return Ok(());
        }
        entry.used = Some(first);
        if !replay.never_returns && replay.used_below(node).is_none() {
            let slot = &replay.slots[replay.nodes[node as usize].slot as usize];
            self.count.faults.push(Fault {
                kind: FaultKind::NeverUsed,
                local: Some(slot.local),
                path: replay.path_of(node),
                place: slot.place,
                other: Some(place),
                stuck: None,
                type_: None,
            });
        }
        Ok(())
    }

    /// The end of a branch: the locals it bound are checked, and the
    /// slots it filled are counted for its `match` and emptied.
    fn branch_ended(
        &mut self,
        replay: &mut Replay<R::Unknown, R::Place>,
        place: R::Place,
    ) -> Rule<'s, (), R> {
        let (bound, trail, slots, number) = {
            let join = replay.joins.last().ok_or(Wrong::Malformed)?;
            (join.bound, join.trail, join.slots, join.number)
        };
        self.close(replay, bound, place)?;
        let filled = replay.trail.split_off(trail);
        let filled = self.whole_by_fields(replay, filled, slots)?;
        let returns = !replay.never_returns;
        let join = replay.joins.last_mut().ok_or(Wrong::Malformed)?;
        if returns {
            join.returning += 1;
        }
        let returning = join.returning;
        let mut agreed = 0;
        let mut lacking = Vec::new();
        for node in filled {
            let entry = &mut replay.nodes[node as usize];
            if entry.slot as usize >= slots {
                continue;
            }
            let used = entry.used.take();
            if !returns {
                continue;
            }
            if entry.stamp == number {
                entry.agree += 1;
                agreed += 1;
            } else {
                join.touched
                    .push((node, (entry.stamp, entry.agree, entry.joined)));
                entry.stamp = number;
                entry.agree = returning;
                entry.joined = used;
                agreed += 1;
                if returning > 1 {
                    lacking.push((node, join.first_end));
                }
            }
        }
        if returns {
            if agreed != join.touched.len() {
                for &(node, _) in &join.touched {
                    let entry = &mut replay.nodes[node as usize];
                    if entry.agree != returning {
                        entry.agree = returning;
                        lacking.push((node, Some(place)));
                    }
                }
            }
            join.first_end.get_or_insert(place);
        }
        for (node, other) in lacking {
            let entry = &replay.nodes[node as usize];
            let Some(used) = entry.joined else { continue };
            self.count.faults.push(Fault {
                kind: FaultKind::BranchesDisagree,
                local: Some(replay.slots[entry.slot as usize].local),
                path: replay.path_of(node),
                place: used,
                other,
                stuck: None,
                type_: None,
            });
        }
        Ok(())
    }

    /// The nodes a branch filled, where a local bound before its `match`
    /// was used by its fields, every field held once among them: the
    /// local, used whole, in place of those fields (`language/memory.md`,
    /// Records: branches agree path by path). So a branch that uses a
    /// record whole and one that uses it field by field agree. O(the nodes
    /// filled, and the fields of each such record).
    fn whole_by_fields(
        &mut self,
        replay: &mut Replay<R::Unknown, R::Place>,
        filled: Vec<u32>,
        slots: usize,
    ) -> Rule<'s, Vec<u32>, R> {
        let mut roots: Vec<u32> = Vec::new();
        for &node in &filled {
            let mut root = node;
            while let Some(parent) = replay.nodes[root as usize].parent {
                root = parent;
            }
            if root != node
                && (replay.nodes[root as usize].slot as usize) < slots
                && replay.nodes[root as usize].used.is_none()
                && !roots.contains(&root)
            {
                roots.push(root);
            }
        }
        if roots.is_empty() {
            return Ok(filled);
        }
        let mut whole = Vec::new();
        for root in roots {
            let slot = replay.nodes[root as usize].slot as usize;
            let (local, held) = (replay.slots[slot].local, replay.slots[slot].held);
            let type_ = self.state.region.locals[local.0].type_;
            if self
                .unused(replay, root, type_, Value::Local(local), held)?
                .is_none()
            {
                whole.push(root);
            }
        }
        let below = |replay: &Replay<R::Unknown, R::Place>, mut node: u32, root: u32| {
            while let Some(parent) = replay.nodes[node as usize].parent {
                if parent == root {
                    return true;
                }
                node = parent;
            }
            false
        };
        let mut kept = Vec::with_capacity(filled.len());
        for node in filled {
            match whole.iter().find(|&&root| below(replay, node, root)) {
                Some(&root) => {
                    let used = replay.nodes[node as usize].used.take();
                    let entry = &mut replay.nodes[root as usize];
                    if entry.used.is_none() {
                        entry.used = used;
                        kept.push(root);
                    }
                }
                None => kept.push(node),
            }
        }
        Ok(kept)
    }

    /// The end of a scope: each local bound since `bound` that is used
    /// once was used, unless control never reaches the end.
    fn close(
        &mut self,
        replay: &mut Replay<R::Unknown, R::Place>,
        bound: usize,
        end: R::Place,
    ) -> Rule<'s, (), R> {
        for slot in replay.bound.split_off(bound) {
            let (local, held, node, place, ends) = {
                let slot = &replay.slots[slot as usize];
                (slot.local, slot.held, slot.node, slot.place, slot.ends)
            };
            if (replay.never_returns && !ends) || !held.once() {
                continue;
            }
            let type_ = self.state.region.locals[local.0].type_;
            if let Some(path) = self.unused(replay, node, type_, Value::Local(local), held)? {
                self.count.faults.push(Fault {
                    kind: FaultKind::NeverUsed,
                    local: Some(local),
                    path,
                    place,
                    other: Some(end),
                    stuck: None,
                    type_: None,
                });
            }
        }
        Ok(())
    }

    /// The first part of a value held once that no use filled; none where
    /// it is used whole or by every field that is used once. O(1) for a
    /// value used whole, and the fields of a record used by its fields.
    fn unused(
        &mut self,
        replay: &Replay<R::Unknown, R::Place>,
        node: u32,
        type_: Value<R::Unknown>,
        value: Value<R::Unknown>,
        held: Held,
    ) -> Rule<'s, Option<Vec<u32>>, R> {
        let entry = &replay.nodes[node as usize];
        if entry.used.is_some() {
            return Ok(None);
        }
        if entry.first_child.is_none() {
            return Ok(Some(Vec::new()));
        }
        let Some(mut record) = self.record(type_)? else {
            return Ok(Some(Vec::new()));
        };
        for field in 0..record.fields() {
            let Some(telescope) = &mut record.telescope else {
                break;
            };
            let mark = self.next_binder(telescope)?.mark;
            let field_type = self.parameter(telescope)?;
            let projected = self.state.project(&self.run, value, field)?;
            self.give(telescope, projected)?;
            let field_held = self.held(mark, field_type, held)?;
            if !field_held.once() {
                continue;
            }
            let part = match replay.child(node, field) {
                None => Some(Vec::new()),
                Some(child) => self.nested(|check| {
                    check.unused(replay, child, field_type, projected, field_held)
                })?,
            };
            if let Some(mut path) = part {
                path.insert(0, field);
                return Ok(Some(path));
            }
        }
        Ok(None)
    }
}
