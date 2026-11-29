//! The count of uses (`language/theory.md`, Classes; `language/syntax.md`,
//! `match`, Usage): a value of a type used once is used exactly once on
//! every path, and an erased value is used nowhere a value must exist.
//!
//! **A log, then one replay.** The rules of typing do not count. Each
//! writes what it knows as an event: the position it gives a part before
//! it asks its driver for the part, a local it binds, a use, the start and
//! the end of a branch. One engine replays the log, each event once, in
//! the order of the source (`replay.rs`): a checker runs it over each
//! statement of a sequence once the statement is finished
//! (`Check::count_finished`), and `Check::settle` over what is left when
//! the member is whole.
//! The class of a type may wait on an unknown while a checker walks
//! (`id(_, x)` walks `x` before its binder has a type), so a statement is
//! counted only once every unknown so far is solved. A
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
//! **A part walked later.** A checker may walk a part after what
//! follows it, where the part waited on an unknown, or before the rule
//! that says where it stands. The log is records: the member's, and one
//! for the events of each such walk. A `Part` event stands where the
//! part does, and the replay reads its record there and nowhere else,
//! so the log is replayed once, in the order of the source; one taken
//! where nothing is counted is read for what its walk owes alone. A part
//! no rule takes is given up, and its record read nowhere; one neither
//! taken nor given up is a fault of the driver, which the replay refuses
//! in every build (`part_dropped`, `Wrong::PartDropped`).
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
//! This index is the search's own account of the statement in work, and
//! the count is not asked there: the engine reads a part only once its
//! rule placed it, and a search often stands inside a part not placed
//! yet, one bound in front of its statement once it is walked, a
//! scrutinee whose rows choose where it stands, or an operand whose
//! rule is chosen after it is typed.
//!
//! **What runs.** The log also holds what rule 6 of Rules reads of where
//! a part stands (`action.rs`): each reason a mention or a call gives the
//! member in work to be an action, kept by the replay where code runs,
//! and each call that is no term, refused by the replay where nothing
//! does. How many such calls were typed and are not bound yet is a count
//! the rules compare with a mark (`Raised`): a statement that binds its
//! value, a function that holds its body and a driver that binds a part in
//! front of its statement each read what was raised since their mark. A
//! sequence that holds such calls, bound in front of its statements, is
//! counted until it ends, and a statement ends only with none unbound
//! and no such sequence open (`statement_ends`).
//!
//! **The replay** is `replay.rs`: one engine over the paths, and the
//! count of uses, what the checker computes and what runs as analyses of
//! their own.
//!
//! **Placed early.** The engine reads a statement finished inside parts
//! still being walked: the value of a definition, the body of the
//! function it is, a branch of the `match` it is. Each such part was
//! walked where its rule asked it (`Check::part`), so the engine places
//! its record at the end of the record it was opened inside
//! (`Count::place_early`), and the rule takes it there, with nothing
//! logged between; one taken elsewhere, or given up, is refused
//! (`Wrong::Misplaced`). A part a later rule places
//! (`Check::part_apart`) is never placed early, and no statement inside
//! it is read before it is taken.
//!
//! Time: O(1) for each event logged; a question of the path costs the
//! uses of its local (`spent`). Space: one event for each part
//! written in a counted position, and each use by its local.

use luminus_terms::Unknown;
use luminus_terms::{Class, Instruction, Kind, Kinded, Member};

use crate::rules::action::{FunctionMark, Leaned, Ran, Reason, Verdict};
use crate::rules::check::Check;
use crate::rules::class::{Answered, Held};
use crate::rules::evaluate::Kinding;
use crate::rules::run::{KindQuestion, Refusal, Wrong};
use crate::rules::typed::Typed;
use crate::rules::typing::Telescope;
use crate::rules::value::ClosureNode;
use crate::rules::value::{Holding, Local, Origin, Value};
use luminus_structures::Set;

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
    /// A lambda captures a local whose type `Capturable` refutes or does
    /// not decide: a fact of one thread (`replay/captured.rs`).
    CaptureOfFactNotObjective,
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
    /// A mark the type cannot have.
    MarkDoesNotFit,
    /// A mark written inside a type, or at the head of a result, that
    /// changes its class (`Check::mark_inside`). It leaves no trace in
    /// the term, so only a checker finds it.
    MarkInsideChangesClass,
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
    /// `held` or `held_bounded` stands on a value that is not in hand: the
    /// value is not known filled, nor its addresses bounded
    /// (`language/memory.md`, Arrays, in hand).
    NotInHand,
    /// A token a look takes (`looks.rs`) is no variable held in the
    /// program, nor a field of one held so: a binder held `ghost`, or a
    /// value made where the look stands (`language/tokens.md`, A look).
    LookedNotHeld,
    /// One token stands at two binders of one look: a look takes tokens
    /// held together, each once (`language/tokens.md`, A look).
    LookedTwice,
    /// While the `Opened` of an invariant that is not `.Local` is held,
    /// something runs that is no instruction on values and no one
    /// atomic instruction: another call that runs, a second instruction,
    /// a loop; or a call that runs takes one (`language/concurrency.md`,
    /// Invariants). `other` is where the `Opened` was given.
    StepWhereOpened,
    /// A function type that runs takes or gives an `Opened`: only tracked
    /// functions pass one on.
    OpenedPassed,
    /// While the `Opened` of a `.Sequential(cells)` invariant is held, an
    /// instruction on memory is not a sequential one at one of `cells`.
    InstructionNotAdmitted,
    /// A binder that runs, held `linear` or `free`, has a type with no
    /// layout, stuck at more than the constants of the definition
    /// (`language/compilation.md`, Layout).
    NoLayout,
}

impl FaultKind {
    /// Whether the fault is told and the program stands.
    #[must_use]
    pub fn is_warning(self) -> bool {
        matches!(self, Self::TrackedOnFree | Self::CountedInGhostFunction)
    }
}

/// Where the driver stands in what it walks, a number it gives
/// (`Check::at`): the count keeps it with what it logs, and gives it back
/// with each fault, lean and site. What the number names is the driver's:
/// the checker's packs a place of the source, and the driver of
/// a finished term gives none, zero.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Spot(pub u64);

/// One refusal of the classes or of the count.
#[derive(Clone, Debug)]
pub struct Fault {
    pub kind: FaultKind,
    /// The local it is about, where it is about one.
    pub local: Option<Local>,
    /// The fields from the local to the part it is about.
    pub path: Vec<u32>,
    pub place: Spot,
    /// The first use, or where the path ends.
    pub other: Option<Spot>,
    /// What a part the checker computes stopped at, for `Stuck`.
    pub stuck: Option<StuckAt>,
    /// The type of the value the fault is about, where the rule had it:
    /// the scrutinee of a `match` that runs on a value out of the program.
    pub type_: Option<Value>,
}

/// What stops the computation of a part the checker computes.
#[derive(Clone, Copy, Debug)]
pub enum StuckAt {
    /// A variable that is no key of the definition in work.
    Local(Local),
    /// A call of a member that does not unfold there: a declared one
    /// with no equation, one that may not end or is an action, or one
    /// whose cycle is not whole. It holds the call, for whoever names it.
    Call(Value),
    /// An unknown that is not solved.
    Unknown,
    /// A branch on a subject the checker does not compute, which it
    /// holds: the constant was written on a path the checker does not
    /// decide (LUS2034).
    Path(Value),
    /// An address or a token of the checker's memory (LUS2035).
    Allocated,
}

/// A part a rule is given after its driver walked it. The driver asks for
/// one before it walks the part. It is not `Copy`: a rule takes it once,
/// and not where the attempt it was asked in was given up (`Attempts`).
#[derive(Debug)]
#[must_use]
pub struct Subject(Option<u32>, Raised, u32);

/// Whoever drives the rules, which lends them its check around code of
/// its own. What the check does around a driver's code is a bracket: a
/// statement in front (`Check::in_front`), a part walked in a record of
/// its own (`Check::part`, `Check::part_apart`, `Check::computed`), a
/// question aside (`Check::aside`), the value of a definition
/// (`Check::definition_walk`), a part given to a name
/// (`Check::given_to_name`), a walk taken up where it stood
/// (`Check::resumed`), and a question asked at last or as it was asked
/// (`undecided.rs`). Each is one function of the rules, given the driver
/// and its code: it opens the bracket, runs the code with the driver,
/// and closes the bracket with what the code answered, on every path,
/// a failure and a `?` included, as Lean's `MetaM` closes
/// `withNewMCtxDepth` in a `finally`. The code is given the driver
/// whole, the check with the driver's own state, and the rules take of
/// what it answers only a `Typed`, which only a rule makes, or nothing.
/// So a bracket is never left open or closed out of turn by its driver.
pub trait Driver<'s> {
    /// The check the driver drives.
    fn check(&mut self) -> &mut Check<'s>;
}

impl<'s> Driver<'s> for Check<'s> {
    fn check(&mut self) -> &mut Check<'s> {
        self
    }
}

/// How many brackets stood open where one opened (`Driver`). Brackets
/// nest by the scopes of their functions; a checkpoint takes back those
/// opened since it, as the rest of the count, and a bracket whose
/// opening an attempt given up inside it took back is closed by nothing
/// more: the state it would restore is restored.
#[derive(Debug)]
pub(crate) struct Opened(u32, crate::rules::check::Identity);

/// A walk taken up where `later` marked it (`Check::resumed`): what the
/// count stood at around it.
struct Resuming {
    erased: u32,
    tracked: u32,
    checked: u32,
    flows: Vec<(Standing, u32)>,
    place: Spot,
    around: Raised,
    splice: Option<(u32, u32)>,
    aside: crate::rules::termination::SetAside,
    refined: Option<crate::rules::value::Refinement>,
    lambda: Option<u32>,
    types: Option<u32>,
    opened: Opened,
}

/// A record opened for a part walked apart, and where its events begin.
#[derive(Debug)]
pub(crate) struct Apart {
    record: u32,
    start: u32,
    opened: Opened,
}

/// Where a statement of the sequence in work began: the event that marks
/// it in the log, where something is counted (`Check::statement_depth`),
/// how many erased positions stood around it, and how many locals the
/// region held then.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatementDepth(Option<u32>, u32, crate::rules::value::LocalsMade);

impl StatementDepth {}

impl Subject {
    /// Where the walk of the part began: the subject was asked before it.
    /// It stands for the part of this subject alone, so a rule refuses it
    /// once a rule took the subject (`Check::began_taken`).
    pub fn began(&self) -> Began {
        Began(Entry(self.0), self.1, self.2, BeganBy::Subject(self.0))
    }
}

/// Where the walk of a part began in the log, and the calls that are no
/// term typed before it, asked before the part is walked
/// (`Check::began`, `Subject::began`): a statement that binds the part
/// in front of the one in work is closed where what was walked since is
/// (`Check::bind_in_front`), as the rules read that statement. It is
/// taken once, by the binding or as unused (`Check::began_unused`), and
/// only while it is the innermost open: the part walked since it is the
/// part it was made for, each part walked inside having taken its own.
#[derive(Debug)]
#[must_use]
pub struct Began(Entry, Raised, u32, BeganBy);

/// What a `Began` was made by: `Check::began`, by its number among those
/// open (`Count::begun`), or a subject, by its event.
#[derive(Clone, Copy, Debug)]
enum BeganBy {
    Began(u32),
    Subject(Option<u32>),
}

impl Began {
    /// The calls that are no term typed before the part was walked.
    pub fn raised(&self) -> Raised {
        self.1
    }

    pub(crate) fn entry(&self) -> Entry {
        self.0
    }
}

/// What a walk taken up typed that it did not bind (`Check::resumed`):
/// whether it holds a call that is no term, and the members not decided
/// yet it leans on. Only the rules make one, so whoever settles a
/// statement reserved for the walk (`Check::settle_reserved`) settles it
/// by what the walk typed.
#[derive(Clone, Debug)]
pub struct WalkGave {
    verdict: Verdict,
    members: Vec<Leaned>,
    /// The attempt it was made in (`Attempts`).
    attempt: u32,
}

impl WalkGave {
    /// Whether it holds a call that is no term.
    #[must_use]
    pub fn verdict(&self) -> Verdict {
        self.verdict
    }

    /// The members not decided yet it leans on.
    #[must_use]
    pub fn members(&self) -> &[Leaned] {
        &self.members
    }

    /// The attempt it was made in (`Attempts`).
    pub(crate) fn attempt(&self) -> u32 {
        self.attempt
    }
}

/// What a sequence holds of the calls bound in front of its statements:
/// one verdict joined over them, and the members not decided yet it
/// leans on.
#[derive(Clone, Debug)]
pub(crate) struct Holds {
    verdict: Verdict,
    members: Vec<Leaned>,
}

impl Default for Holds {
    fn default() -> Self {
        Self {
            verdict: Verdict::Term,
            members: Vec::new(),
        }
    }
}

impl Holds {
    /// Joins what one more part bound in front holds.
    pub(crate) fn join(&mut self, verdict: Verdict, members: &[Leaned]) {
        self.verdict = self.verdict.max(verdict);
        if verdict == Verdict::Undecided {
            self.members.extend_from_slice(members);
        }
    }
}

/// How many calls that are no term were typed and are not bound yet, and
/// how many members not decided yet the calls typed lean on: a mark to
/// compare with later, made only by the rules (`Check::raised`), with
/// the attempt it was made in. A driver that spends one
/// (`Check::held_by_sequence`, `Check::stands_leaning`) is refused one
/// made in an attempt given up, whose counts name calls taken back; one
/// older than it should be binds more calls there, which refuses more
/// or, for a sequence, moves calls typed inside it and no others.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Raised {
    new: u32,
    undecided: u32,
    attempt: u32,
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
/// `Check::resumed` once it can. Where it stood is every state the rules
/// log by: the positions around it, erased and tracked functions and
/// those the checker runs, the bodies and the entries of labels in work
/// (`termination.rs`, `Stood`), the refinement in force, and the lambdas
/// open and the type position around; the walk taken up stands there
/// again, whatever stands where it is taken up.
#[derive(Clone, Copy, Debug)]
#[must_use]
pub struct Later {
    /// The `Part` event that stands for the part, and the record of its
    /// walk; none where it is erased.
    pub(crate) splice: Option<(u32, u32)>,
    erased: u32,
    tracked: u32,
    checked: u32,
    /// The serial of the position it stood in, so that a part kept with
    /// it is taken where it was walked.
    serial: u32,
    standing: Standing,
    place: Spot,
    stood: crate::rules::termination::Stood,
    /// What the branches around it had learned: the walk taken up learns
    /// it again, and no more.
    refined: Option<crate::rules::value::Refinement>,
    /// The innermost lambda open where it stood, and the type position
    /// around it: a mention the walk taken up makes is a capture of the
    /// lambdas it stood in, and of no other.
    lambda: Option<u32>,
    types: Option<u32>,
    /// The attempt it was made in (`Attempts`): taken up nowhere where
    /// that attempt was given up.
    attempt: u32,
}

impl Later {
    /// The `Part` event that stands for the part in the log, none where
    /// it is erased: what the path to it read is the log before it.
    #[must_use]
    pub fn stands_at(&self) -> Option<u32> {
        self.splice.map(|(part, _)| part)
    }
}

impl Later {}

impl Began {}

impl StatementDepth {}

/// What a subject is, once its rule knows.
#[derive(Clone, Copy, Debug)]
pub(crate) enum SubjectKind {
    /// The function of a call, of its type: one of a type held `ghost`
    /// stands where a value nothing keeps does.
    Callee { type_: Value },
    /// A value a field is read of: its type, and the number, the type
    /// and the mark of the field.
    Project {
        whole: Value,
        field: u32,
        type_: Value,
        mark: Option<Class>,
    },
    /// A value taken apart by a `match`, of a type of so many
    /// constructors that fit, a default branch counting as all those it
    /// stands for. `environment` is that of the `match`: where rule 5
    /// asks how many fit and can be built, the replay asks each
    /// constructor there (`fitting`).
    Taken {
        type_: Value,
        constructors: u32,
        environment: Option<crate::rules::value::Environment>,
        /// Whether the subject is the value in a cell read for its tag
        /// (`tags.rs`): erased, and its tag is in the cell.
        in_cell: bool,
    },
    /// A record a pattern opens.
    Opened { type_: Value },
    /// A value given to a binder of a type found from the value.
    Held { type_: Value, mark: Option<Class> },
    /// The value of a definition at the top level whose type was found
    /// from it, which the checker computes where it is of class `free`.
    Computed { type_: Value, value: Option<Value> },
}

/// What a rule owes of a class, asked again at the replay where it waits.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Obligation {
    Fits {
        mark: Class,
        type_: Value,
    },
    /// A mark inside a type, or at the head of a result, holds a value
    /// as the class of its type does: it changes nothing, and leaves no
    /// trace in the term (`language/theory.md`, Where marks are
    /// written). Only a checker owes it.
    Unchanged {
        mark: Class,
        type_: Value,
    },
    Belongs {
        type_: Value,
        sort: Class,
    },
    /// A binder in the program of a function type that runs, or its
    /// result, holds no function type with what is chosen at compile
    /// time (`language/values.md`, What is chosen at compile time).
    Unchosen {
        mark: Option<Class>,
        type_: Value,
    },
    /// A binder in the program of a function type that runs, or its
    /// result, holds no `Opened` (`language/concurrency.md`, Invariants).
    NoOpened {
        mark: Option<Class>,
        type_: Value,
    },
    /// A binder written `linear` holds a value that is in the program.
    InProgram {
        type_: Value,
    },
    /// A binder of a `ghost function` that writes no mark is of no type
    /// known to be used once.
    NotCounted {
        type_: Value,
    },
    /// A binder that writes a default does not run, and where it gives
    /// one is no token.
    Defaulted {
        mark: Option<Class>,
        type_: Value,
        given: bool,
    },
    /// What a binder the type of the callee calls through is given holds
    /// no action (`language/values.md`, Keys): asked where the argument
    /// is known, an instance the end of its statement fills among them.
    CalledThrough {
        value: Value,
    },
    /// The same of a field of a constructor that writes a default, where
    /// the type the constructor gives is not `ghost`: the constructor of
    /// a `ghost` type is an erased callee, any binder of which may write
    /// one.
    DefaultedField {
        result: Value,
        mark: Option<Class>,
        type_: Value,
        given: bool,
    },
}

impl Obligation {
    /// The type the obligation is owed of, where it is of one.
    fn type_(&self) -> Option<Value> {
        match *self {
            Self::Fits { type_, .. }
            | Self::Unchanged { type_, .. }
            | Self::Belongs { type_, .. }
            | Self::Unchosen { type_, .. }
            | Self::NoOpened { type_, .. }
            | Self::InProgram { type_ }
            | Self::NotCounted { type_ }
            | Self::Defaulted { type_, .. }
            | Self::DefaultedField { type_, .. } => Some(type_),
            Self::CalledThrough { .. } => None,
        }
    }
}

/// An instruction of the target a call is, with the address a
/// sequential one is given (`Known::Instruction`).
pub(crate) type Instructed = (Instruction, Option<Value>);

/// What a part is given to, which says how the value it is a part of
/// holds it. It is asked, never matched: each question of it is a
/// method below, so how a part is held is decided here and nowhere
/// else, for the walk that logs and the replay alike.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Given(GivenTo);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GivenTo {
    Binder,
    TrackedBinder,
    Built,
    Field,
    Name,
}

impl Given {
    /// A binder of a function, of a constructor or of a former: where the
    /// binder is held `ghost` the argument is erased.
    pub(crate) const fn binder() -> Self {
        Self(GivenTo::Binder)
    }

    /// A binder of a tracked function, held as the field of a value held
    /// `tracked` (`language/theory.md`, Three kinds of function): a
    /// `free` one at `ghost`, so its argument is erased from any caller,
    /// and a `linear` one `tracked`.
    pub(crate) const fn tracked_binder() -> Self {
        Self(GivenTo::TrackedBinder)
    }

    /// A binder of a constructor or of a former: building a value runs
    /// nothing, and the name of a definition given there is held, not
    /// mentioned where it runs.
    pub(crate) const fn built() -> Self {
        Self(GivenTo::Built)
    }

    /// A field of a tuple, which counts once where the tuple is a result.
    pub(crate) const fn field() -> Self {
        Self(GivenTo::Field)
    }

    /// A name of a sequence, or of a definition. The value of a name
    /// written `ghost` is erased. Where the name is held `ghost` by the
    /// class of its type alone, nothing is counted of the value that
    /// flows into it, and a call there still runs, as a `match` there
    /// on a value in the program does (`language/theory.md`, Counting).
    pub(crate) const fn name() -> Self {
        Self(GivenTo::Name)
    }

    /// Whether the part is one a value is built of: a binder of a
    /// constructor or of a former, or a field of a tuple.
    pub(crate) fn builds(self) -> bool {
        matches!(self.0, GivenTo::Built | GivenTo::Field)
    }

    /// Whether the part is an argument of a callee: a binder of a
    /// function that is not tracked.
    pub(crate) fn is_argument(self) -> bool {
        self.0 == GivenTo::Binder
    }

    /// Whether the part is a field of a tuple.
    pub(crate) fn is_tuple_field(self) -> bool {
        self.0 == GivenTo::Field
    }

    /// How the value the part is a part of holds it: a part a value is
    /// built of, or a field of a tuple, is held inside the value it
    /// builds, which a field held `tracked` holds so (`enclosing_tracked`);
    /// any other part is held alone. In a tracked function every part
    /// but an argument of a callee is held as the field of a value held
    /// `tracked`, and so is an argument of a tracked callee.
    pub(crate) fn held_inside(self, in_tracked_function: bool, enclosing_tracked: bool) -> Held {
        let tracked = self.0 == GivenTo::TrackedBinder
            || (in_tracked_function && self.0 != GivenTo::Binder)
            || (self.builds() && enclosing_tracked);
        match tracked {
            true => Held::Tracked,
            false => Held::Linear,
        }
    }

    /// Whether a part held `ghost` here is erased: nothing of it is
    /// counted. Not where it is given to a name not written `ghost`, held
    /// so by the class of its type alone: it stands where it is not
    /// held, and a call there still runs.
    pub(crate) fn erases_ghost(self, mark: Option<Class>) -> bool {
        self.0 != GivenTo::Name || mark == Some(Class::Ghost)
    }
}

/// Where a `_` stands, for whoever makes an unknown of it.
#[derive(Clone, Copy, Debug)]
pub enum Standing {
    /// Where nothing is counted.
    Erased,
    /// Given to a binder, a field or a name of this type and mark,
    /// inside a value held at `inside`: a part a value is built of is
    /// held as the value holds it (`language/theory.md`, The class), and
    /// any other is held alone, at `Linear`.
    Held {
        type_: Value,
        mark: Option<Class>,
        inside: Held,
    },
    /// The result of a function, of this type.
    Result { type_: Value },
    /// Given to a name whose type is found from the value, so that
    /// nothing says yet how it is held.
    Untyped,
    /// Computed by the checker, of this type: the argument of a key, the
    /// value of a constant, or that of a definition at the top level.
    Constant { type_: Value },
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
pub(crate) enum Event {
    /// A subject no rule took, or none yet while its rule is in work:
    /// the replay of the statements finished stops at it.
    Nothing,
    /// Where what a part walked later holds was taken before the walk
    /// gave the part (`holds.rs`, `Pending`): what may not end there is
    /// said here once it is known, and the replay of the statements
    /// finished stops here until then.
    Holding,
    /// Where what a part walked later holds was taken, and it held
    /// nothing that may not end there.
    HoldsNothing,
    /// The position of a part given to a binder of this type and mark.
    EnterHeld {
        type_: Value,
        mark: Option<Class>,
        to: Given,
    },
    /// The position of the body of a function, of this result type, and
    /// the place of the function, where its result is said.
    EnterResult {
        type_: Value,
        place: Spot,
    },
    /// A part the checker computes, of this type: what it computes to
    /// is given once the part is walked.
    EnterConstant {
        type_: Value,
        value: Option<Value>,
        computes: Computes,
        place: Spot,
    },
    EnterSubject {
        kind: SubjectKind,
        place: Spot,
    },
    Leave,
    Bind {
        local: Local,
        mark: Option<Class>,
        /// The subject the local is a field of, and the number of the
        /// field.
        inside: Option<u32>,
        field: u32,
        /// For a binding of a sequence, the event that entered the
        /// position of its value: the binding is closed where the value
        /// is.
        value: Option<u32>,
        place: Spot,
    },
    Use {
        local: Local,
        place: Spot,
    },
    /// A statement of a sequence begins here: the replay keeps how many
    /// positions stand here.
    Begins,
    /// What may not end stands here.
    MayNotEnd {
        place: Spot,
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
        place: Spot,
    },
    /// A call compiled where it stands, of a function with instance
    /// binders: the function and its arguments, which the replay reads
    /// as a copy demanded (`copies.rs`).
    Copy {
        function: Value,
        arguments: crate::rules::value::Arguments,
        member: Option<Member>,
        place: Spot,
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
        /// Whether the callee is a function that runs.
        runs: bool,
        /// The instruction of the target the callee is, where it is one,
        /// with the address a sequential one takes.
        instruction: Option<Instructed>,
        place: Spot,
    },
    /// A look (`looks.rs`): the tokens of `Count::looked` from `start` to
    /// `end`, taken by none of its binders. `runs` says it is the load
    /// of a tag where code runs, which needs them in hand where it
    /// stands; one where nothing runs needs them in hand together at a
    /// point of its path before it.
    Look {
        start: u32,
        end: u32,
        runs: bool,
        place: Spot,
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
        place: Spot,
    },
    /// A function begins. `erased` says it stands where nothing is
    /// counted, which the walk logged nothing of: its body is counted
    /// only where it is tracked (`Check::function_begins`).
    Function {
        kind: Kinded<Unknown>,
        framed: Framed,
        erased: bool,
    },
    EndFunction {
        place: Spot,
    },
    /// The branches of a `match`.
    Branches,
    Branch,
    /// The branch in work is of a constructor that does not fit: it is
    /// walked where code runs, and never returns, since no value reaches
    /// it. What it leaves owes nothing and joins no other branch.
    Unreached,
    /// The function of a join point ended: where no path of its body
    /// got to its end, a call of it never returns.
    JoinEnds {
        local: Local,
    },
    /// A call of a join point, which never returns where its body
    /// never got to its end (`language/values.md`, `loop`, a loop with
    /// no exit).
    JoinCalled {
        local: Local,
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
        local: Local,
        value: Value,
    },
    EndBranch {
        place: Spot,
    },
    EndBranches,
    Oblige(Obligation, Spot),
    /// A part walked apart or later stands here: the replay reads the
    /// events of its record here, and nowhere else. One taken where
    /// nothing is counted is read for what its walk owes alone
    /// (`Event::Oblige`, which holds wherever a part stands), and so is
    /// each part placed in it.
    Part {
        record: u32,
        erased: bool,
    },
}

/// No event: the end of a record, or the start of one.
pub(crate) const NONE: u32 = u32::MAX;

/// A run of events the replay reads in order (`Count::records`): its
/// first event and its last, `NONE` where it has none, the record that
/// was being written when it was opened, and where it stands.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Record {
    pub(crate) first: u32,
    pub(crate) last: u32,
    /// The record its part was walked inside: one walked inside a part
    /// given up stands nowhere with it.
    pub(crate) within: u32,
    stands: Stands,
    /// Whether its walk is in work, or waits to be taken up: events may
    /// still come to it, so the engine stops at its end.
    pub(crate) open: bool,
    /// Whether its part is walked where the rule that takes it asked it
    /// (`Check::part`), so that it stands at the end of `within` as
    /// that was when it opened, and the engine may place it there before
    /// it is taken (`placed_early`). One a later rule places
    /// (`Check::part_apart`) is read only once taken.
    pub(crate) where_asked: bool,
    /// Whether nothing is counted where it was opened.
    pub(crate) erased: bool,
    /// Whether the engine placed it before its rule took it.
    early: bool,
}

/// Where the replay reads a record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stands {
    /// Not said yet: its part is walked and neither taken nor given up.
    Open,
    /// Where the `Part` event at this index places it.
    At(u32),
    /// Nowhere: its part was given up, or taken where nothing counts.
    Nowhere,
}

impl Record {
    /// A record of no event, opened inside `within`.
    fn opened(within: u32, where_asked: bool, erased: bool) -> Self {
        Self {
            first: NONE,
            last: NONE,
            within,
            stands: Stands::Open,
            open: true,
            where_asked,
            erased,
            early: false,
        }
    }

    /// The member's record, which is open until the member is whole.
    const MEMBER: Self = Self {
        first: NONE,
        last: NONE,
        within: 0,
        stands: Stands::Open,
        open: true,
        where_asked: true,
        erased: false,
        early: false,
    };
}

/// The first event of the walk of the value of a statement, where one is
/// logged: the position the statement entered for its value, or where a
/// part walked before its statement was known began (`Began`). The name
/// is closed where the events from there are.
#[derive(Clone, Copy, Debug)]
#[must_use]
pub struct Entry(Option<u32>);

/// The events of the walk of a part (`Check::part`): a record of their
/// own, which the rule that takes the part places (`Check::stands`).
#[derive(Clone, Copy, Debug)]
pub struct Logged {
    /// The record of its events.
    record: u32,
    /// The events logged while it was walked, its own and those of the
    /// parts walked inside it.
    start: u32,
    end: u32,
}

impl Logged {
    /// The events of a part that logged none: placed anywhere, they are
    /// nothing.
    pub(crate) const NOTHING: Self = Self {
        record: 0,
        start: 0,
        end: 0,
    };

    /// Whether the walk logged nothing: one walked where nothing is
    /// counted.
    pub(crate) fn is_empty(self) -> bool {
        self.start == self.end
    }
}

/// The log of the count of one member, as the rules write it.
pub(crate) struct Count {
    pub(crate) events: Vec<Event>,
    /// The stamp of each event, and the last stamp given: a stamp is
    /// given once, so the events whose stamps are at most one a reader
    /// kept are the part of the log it read that is still there, whatever
    /// a checkpoint took back since (`logged.rs`).
    pub(crate) stamps: Vec<u32>,
    stamped: u32,
    /// How many positions known to be erased stand around what is typed
    /// now. Nothing is logged inside one.
    pub(crate) erased: u32,
    /// The place the rules blame.
    pub(crate) place: Spot,
    pub(crate) faults: Vec<Fault>,
    /// The positions entered that are not known to be erased, innermost
    /// last: where a `_` written now would stand, and the serial of each,
    /// which the stamp of a typed term reads (`Position`).
    flows: Vec<(Standing, u32)>,
    /// Each statement bound in front in work, innermost last
    /// (`Check::in_front`): the event its statement began at, and its own
    /// `Event::Front`. The positions entered between the two are set
    /// aside while it is written.
    fronts: Vec<(u32, u32)>,
    /// How many brackets of a driver are open (`Driver`).
    brackets: u32,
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
    held: Set<u32>,
    /// How many calls that are no term were typed and are not bound.
    pub(crate) new_values: u32,
    /// How many sequences hold calls bound in front of their statements
    /// and have not ended: a statement ends only where none does, so
    /// what a sequence holds is given where it ends (`sequence_ends`).
    pub(crate) sequences_holding: u32,
    /// The members not decided yet that the calls typed and not bound
    /// lean on.
    pub(crate) undecided: Vec<Leaned>,
    /// The members not decided yet that a call or a mention leaned on,
    /// for the events and the functions that name a range of them.
    pub(crate) leans: Vec<Leaned>,
    /// The tokens each look takes, as the call gave them, for the events
    /// that name a range of them (`Event::Look`): the replay reads each
    /// once every unknown of its statement is solved.
    pub(crate) looked: Vec<Value>,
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
    /// For each member written inside the part in work (`member_inside`),
    /// whether the part was whole where it began.
    whole_around: Vec<bool>,
    /// The reasons the replay found where code runs, each with the
    /// member it is a reason of where that is not the member in work.
    pub(crate) reasons: Vec<(Option<Member>, Reason)>,
    /// Whether declarations are in work that are not whole: the class of
    /// a `type` is not known before its last constructor, so what is owed
    /// of a class is asked at the replay.
    pub(crate) declaring: bool,
    /// The function types whose kind was found while a `type` they read
    /// lacked constructors, each with the kind it was written with. They
    /// outlive the statement: the block asks them again when it ends.
    owed_kinds: Vec<OwedKind>,
    /// The kinds a rule branched on that were the least so far.
    /// What a rule owes of a class that read a `type` that lacked
    /// constructors, asked again when the block ends.
    pub(crate) owed: Vec<(Obligation, Spot)>,
    /// For each event, the next of its record, the one before it there
    /// (`NONE` for the first), and its record. The events are numbered
    /// in the order they were logged; a record is in the order the
    /// replay reads it.
    pub(crate) next: Vec<u32>,
    pub(crate) before: Vec<u32>,
    pub(crate) owner: Vec<u32>,
    /// The records of the log: the first is that of the member, and each
    /// other that of a part walked apart or later, which a `Part` event
    /// places.
    pub(crate) records: Vec<Record>,
    /// The records being written, innermost last: an event goes to the
    /// last, or to the member's where none is.
    pub(crate) writing: Vec<u32>,
    /// Each record placed nowhere (`placed_nowhere`), in the order they
    /// were, for an attempt given up to say them open again.
    nowhere: Vec<u32>,
    /// Each record whose walk ended, in the order they did, for an
    /// attempt given up to open again a walk taken up inside it.
    closed: Vec<u32>,
    /// Whether a record the engine placed before it was taken was taken
    /// elsewhere or given up: the replay refuses it (`Wrong::Misplaced`).
    pub(crate) placed_early_elsewhere: bool,
    /// Each record placed early whose part was then taken, in the order
    /// they were, for an attempt given up to say them placed early again.
    taken_early: Vec<u32>,
    /// The engine of the replay, where it ran over the statements
    /// finished so far (`Check::count_finished`). It runs only where no
    /// attempt is open, so an attempt given up leaves it as it was.
    pub(crate) engine: Option<Box<crate::rules::replay::Engine>>,
    /// The copies the replays of the block demanded, each with the
    /// member in work and the place of its call, walked when the block
    /// ends (`copies.rs`).
    pub(crate) demanded: Vec<crate::rules::copies::Demanded>,
    /// Each lambda begun in the member, by its number: what a mention
    /// inside one captures (`Check::captured`). A lambda names the one
    /// around it, so the lambdas open where a walk stood are named by the
    /// innermost alone, which a walk taken up later stands in again
    /// (`Later`).
    lambdas: Vec<Lambda>,
    /// The innermost lambda open around what is typed now, erased or not.
    lambda: Option<u32>,
    /// How many `Began`s were made: the number of the next.
    begans: u32,
    /// The `Began`s open, innermost last, by their numbers, each with the
    /// records being written where it was made: one is taken only while
    /// it is the last, and the record of a part that closes ends those
    /// made inside it, whose parts were bound or stand where they were
    /// walked (`Check::began_taken`, `parts_closed`).
    pub(crate) begun: Vec<(u32, u32)>,
    /// How many erased positions stood where the outermost type position
    /// around what is typed now was entered (`Check::enter_type`); none
    /// outside one. A lambda opens with none, but one that stands in a
    /// type, which is in that type position whole.
    types: Option<u32>,
    /// What the lambdas of the member captured, judged when it is whole
    /// (`replay/captured.rs`).
    pub(crate) captures: Vec<Capture>,
    /// How many reads of a term written back stand around what is typed
    /// now (`writes.rs`, `read_back`): such a read logs mentions, and is
    /// no position of the program a call leans on a member at.
    pub(crate) read_back: u32,
}

/// A lambda begun: how many locals the region held where it began, so
/// that a local made before is one it captures, its kind, the type of its
/// body once the rule has it, the type position around it, which its
/// body stands outside of, the lambda around it, and how many are open
/// inside it, itself among them.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Lambda {
    locals: crate::rules::value::LocalsMade,
    kind: Kinded<Unknown>,
    result: Option<Value>,
    types: Option<u32>,
    around: Option<u32>,
    open: u32,
}

/// A mention, inside a lambda, of a local bound outside it, in no type
/// position (`language/syntax.md`, What no lambda captures): the
/// environment it stands in, whose facts answer for a part its type
/// leaves open, the refinement in force there, under which it is judged,
/// and the kind and the result of the innermost lambda it crosses.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Capture {
    pub(crate) local: Local,
    pub(crate) place: Spot,
    pub(crate) environment: crate::rules::value::Environment,
    pub(crate) refinement: Option<crate::rules::value::Refinement>,
    pub(crate) kind: Kinded<Unknown>,
    pub(crate) result: Option<Value>,
}

/// What `Count::mark` keeps of the count, to come back to.
pub(crate) struct CountMark {
    events: usize,
    records: usize,
    nowhere: usize,
    closed: usize,
    placed_early_elsewhere: bool,
    taken_early: usize,
    pub(crate) writing: Vec<u32>,
    erased: u32,
    place: Spot,
    faults: usize,
    flows: Vec<(Standing, u32)>,
    fronts: Vec<(u32, u32)>,
    brackets: u32,
    serials: u32,
    definition: Option<(usize, u32)>,
    branch_fields: (u32, u32),
    held: Set<u32>,
    new_values: u32,
    sequences_holding: u32,
    undecided: Vec<Leaned>,
    leans: usize,
    looked: usize,
    acted: u32,
    tracked: u32,
    checked: u32,
    built_at: Option<usize>,
    whole_around: Vec<bool>,
    reasons: usize,
    declaring: bool,
    owed_kinds: usize,
    owed: usize,
    demanded: usize,
    lambdas: usize,
    lambda: Option<u32>,
    begun: Vec<(u32, u32)>,
    /// The result of each lambda open, which the rule of one gives
    /// inside an attempt (`lambda_result`).
    results: Vec<(u32, Option<Value>)>,
    types: Option<u32>,
    captures: usize,
    read_back: u32,
}

/// A function type that states no kind, read while a `type` of the block
/// was not whole: the mark and the type of each binder, the result, the
/// kind it was written with and where it stands.
#[derive(Clone, Debug)]
pub(crate) struct OwedKind {
    question: KindQuestion,
    /// The kind found so far: the least, and then what each turn of
    /// `kinds_owed` raised it to.
    now: Kind,
}

impl Count {
    /// The innermost lambda open around what is typed now. O(1).
    fn innermost_lambda(&self) -> Option<Lambda> {
        self.lambda
            .and_then(|number| self.lambdas.get(number as usize))
            .copied()
    }

    pub(crate) fn new() -> Self {
        Self {
            events: Vec::new(),
            stamps: Vec::new(),
            stamped: 0,
            erased: 0,
            place: Spot::default(),
            faults: Vec::new(),
            flows: Vec::new(),
            fronts: Vec::new(),
            brackets: 0,
            serials: 0,
            definition: None,
            branch_fields: (0, 0),
            held: Set::default(),
            new_values: 0,
            sequences_holding: 0,
            undecided: Vec::new(),
            leans: Vec::new(),
            looked: Vec::new(),
            acted: 0,
            tracked: 0,
            checked: 0,
            built_at: None,
            whole_around: Vec::new(),
            reasons: Vec::new(),
            declaring: false,
            owed_kinds: Vec::new(),
            owed: Vec::new(),
            next: Vec::new(),
            before: Vec::new(),
            owner: Vec::new(),
            records: vec![Record::MEMBER],
            writing: Vec::new(),
            nowhere: Vec::new(),
            closed: Vec::new(),
            placed_early_elsewhere: false,
            taken_early: Vec::new(),
            engine: None,
            demanded: Vec::new(),
            lambdas: Vec::new(),
            lambda: None,
            begans: 0,
            begun: Vec::new(),
            types: None,
            read_back: 0,
            captures: Vec::new(),
        }
    }

    /// Whether a part was walked and then dropped: a record that holds
    /// events, read nowhere it is placed, and walked inside no part
    /// given up. Its events would be counted nowhere while its term may
    /// stand in the block, a fault of whoever drives the rules, which the
    /// replay refuses (`Wrong::PartDropped`). Each record is opened after
    /// the one it was walked inside, so one pass in their order says
    /// which stand nowhere with what holds them. O(the records).
    pub(crate) fn part_dropped(&self) -> bool {
        let mut nowhere = vec![false; self.records.len()];
        for (index, record) in self.records.iter().enumerate().skip(1) {
            nowhere[index] = record.stands == Stands::Nowhere || nowhere[record.within as usize];
            if record.stands == Stands::Open && record.first != NONE && !nowhere[index] {
                return true;
            }
        }
        false
    }

    /// The `Part` event that places a record, where one does: a use in it
    /// stands where the part does, inside the subjects around that event
    /// (`spent`). O(1).
    pub(crate) fn placed_at(&self, record: u32) -> Option<u32> {
        match self.records[record as usize].stands {
            Stands::At(part) => Some(part),
            Stands::Open | Stands::Nowhere => None,
        }
    }

    /// Whether a record is said: placed, or placed nowhere. O(1).
    pub(crate) fn said(&self, record: u32) -> bool {
        self.records[record as usize].stands != Stands::Open
    }

    /// Logs an event at the end of the record being written: O(1).
    pub(crate) fn push(&mut self, event: Event) -> u32 {
        let record = self.writing.last().copied().unwrap_or(0);
        self.push_into(record, event)
    }

    /// Logs an event at the end of a record: O(1).
    fn push_into(&mut self, record: u32, event: Event) -> u32 {
        let index = self.events.len() as u32;
        self.events.push(event);
        self.stamped += 1;
        self.stamps.push(self.stamped);
        let last = self.records[record as usize].last;
        self.next.push(NONE);
        self.before.push(last);
        self.owner.push(record);
        match last {
            NONE => self.records[record as usize].first = index,
            last => self.next[last as usize] = index,
        }
        self.records[record as usize].last = index;
        index
    }

    /// A record of no event, which a `Part` places, opened inside the
    /// record being written. O(1).
    fn new_record(&mut self, where_asked: bool) -> u32 {
        let within = self.writing.last().copied().unwrap_or(0);
        let erased = self.erased > 0;
        self.records
            .push(Record::opened(within, where_asked, erased));
        self.records.len() as u32 - 1
    }

    /// Says that the walk of a record ended: no event comes to it. O(1).
    fn close(&mut self, record: u32) {
        self.records[record as usize].open = false;
        self.closed.push(record);
    }

    /// Places each record being written at the end of the record it was
    /// opened inside, where each was walked where its rule asked it: the
    /// engine reads a statement finished inside them before they are
    /// taken. Their rules take them there, with nothing logged between,
    /// and one taken elsewhere is refused (`placed_early_elsewhere`).
    /// None is placed, and the answer is no, where one is a part a later
    /// rule places. O(the records being written).
    pub(crate) fn place_early(&mut self) -> bool {
        if !self
            .writing
            .iter()
            .all(|&record| self.records[record as usize].where_asked)
        {
            return false;
        }
        for at in 0..self.writing.len() {
            let record = self.writing[at];
            if self.records[record as usize].stands != Stands::Open {
                continue;
            }
            let within = self.records[record as usize].within;
            let erased = self.records[record as usize].erased;
            let part = self.push_into(within, Event::Part { record, erased });
            let placed = &mut self.records[record as usize];
            placed.stands = Stands::At(part);
            placed.early = true;
        }
        true
    }

    /// Places a record at a `Part` event logged for it. O(1).
    fn place(&mut self, record: u32, erased: bool) -> u32 {
        let part = self.push(Event::Part { record, erased });
        self.records[record as usize].stands = Stands::At(part);
        part
    }

    /// Forgets the log: its events and its records. O(1).
    pub(crate) fn clear_log(&mut self) {
        self.events.clear();
        self.stamps.clear();
        self.next.clear();
        self.before.clear();
        self.owner.clear();
        self.records.clear();
        self.records.push(Record::MEMBER);
        self.writing.clear();
        self.nowhere.clear();
        self.closed.clear();
        self.placed_early_elsewhere = false;
        self.taken_early.clear();
        self.engine = None;
    }

    /// Forgets what the walk kept beside the log, for the replay: the
    /// log is read once, and the positions, the uses and the calls not
    /// bound are the walk's.
    pub(crate) fn restart(&mut self) {
        self.flows.clear();
        self.erased = 0;
        self.new_values = 0;
        self.undecided.clear();
        self.tracked = 0;
        self.lambdas.clear();
        self.lambda = None;
        self.begun.clear();
        self.types = None;
    }

    /// The state of the count to come back to (`Check::checkpoint`):
    /// what grows with the member by its length, and what nests by a
    /// copy, which is as deep as the walk.
    pub(crate) fn mark(&self) -> CountMark
    where
        Spot: Copy,
    {
        let Self {
            events,
            erased,
            place,
            faults,
            flows,
            fronts,
            brackets,
            serials,
            definition,
            branch_fields,
            held,
            new_values,
            sequences_holding,
            undecided,
            leans,
            looked,
            acted,
            tracked,
            checked,
            built_at,
            whole_around,
            reasons,
            declaring,
            owed_kinds,
            owed,
            stamps: _,
            // Never taken back, so a stamp names one event.
            stamped: _,
            next: _,
            before: _,
            owner: _,
            records,
            writing,
            nowhere,
            closed,
            placed_early_elsewhere,
            taken_early,
            // It runs only where no attempt is open (`count_finished`).
            engine: _,
            demanded,
            lambdas,
            lambda,
            // A number is never made again.
            begans: _,
            begun,
            types,
            captures,
            read_back,
        } = self;
        let mut results = Vec::new();
        let mut at = *lambda;
        while let Some(open) = at.and_then(|number| lambdas.get(number as usize)) {
            results.push((at.unwrap_or_default(), open.result));
            at = open.around;
        }
        CountMark {
            events: events.len(),
            records: records.len(),
            nowhere: nowhere.len(),
            closed: closed.len(),
            placed_early_elsewhere: *placed_early_elsewhere,
            taken_early: taken_early.len(),
            writing: writing.clone(),
            erased: *erased,
            place: *place,
            faults: faults.len(),
            flows: flows.clone(),
            fronts: fronts.clone(),
            brackets: *brackets,
            serials: *serials,
            definition: *definition,
            branch_fields: *branch_fields,
            held: held.clone(),
            new_values: *new_values,
            sequences_holding: *sequences_holding,
            undecided: undecided.clone(),
            leans: leans.len(),
            looked: looked.len(),
            acted: *acted,
            tracked: *tracked,
            checked: *checked,
            built_at: *built_at,
            whole_around: whole_around.clone(),
            reasons: reasons.len(),
            declaring: *declaring,
            owed_kinds: owed_kinds.len(),
            owed: owed.len(),
            demanded: demanded.len(),
            lambdas: lambdas.len(),
            lambda: *lambda,
            begun: begun.clone(),
            results,
            types: *types,
            captures: captures.len(),
            read_back: *read_back,
        }
    }

    /// Comes back to a mark: O(the events logged since, and the depth
    /// of the walk), whatever ended the walk since, a refusal included,
    /// which leaves what was open as it stood.
    pub(crate) fn back(&mut self, mark: CountMark) {
        // The captures only grow while a mark is open, so those noted
        // since are its tail. The length of the log orders nothing: a
        // checker empties it as its statements are counted.
        self.captures.truncate(mark.captures);
        let written = mark.events as u32;
        self.records.truncate(mark.records);
        // A record older than the mark that was said since is open again:
        // O(the events and the records given up since).
        for event in &self.events[mark.events..] {
            if let &Event::Part { record, .. } = event
                && (record as usize) < mark.records
            {
                self.records[record as usize].stands = Stands::Open;
            }
        }
        for &record in &self.nowhere[mark.nowhere..] {
            if (record as usize) < mark.records {
                self.records[record as usize].stands = Stands::Open;
            }
        }
        self.nowhere.truncate(mark.nowhere);
        // A walk taken up since is open again, to be taken up again.
        for &record in &self.closed[mark.closed..] {
            if (record as usize) < mark.records {
                self.records[record as usize].open = true;
            }
        }
        self.closed.truncate(mark.closed);
        self.placed_early_elsewhere = mark.placed_early_elsewhere;
        for &record in &self.taken_early[mark.taken_early..] {
            if (record as usize) < mark.records {
                self.records[record as usize].early = true;
            }
        }
        self.taken_early.truncate(mark.taken_early);
        // A record older than the mark ends at its last event before it:
        // O(the events logged since), each record walked back once.
        for index in (mark.events..self.events.len()).rev() {
            let record = self.owner[index] as usize;
            if record < mark.records && self.records[record].last as usize == index {
                let mut last = self.before[index];
                while last != NONE && last >= written {
                    last = self.before[last as usize];
                }
                match last {
                    NONE => {
                        self.records[record].first = NONE;
                        self.records[record].last = NONE;
                    }
                    last => {
                        self.next[last as usize] = NONE;
                        self.records[record].last = last;
                    }
                }
            }
        }
        self.stamps.truncate(mark.events);
        self.next.truncate(mark.events);
        self.before.truncate(mark.events);
        self.owner.truncate(mark.events);
        self.writing = mark.writing;
        let CountMark {
            events,
            records: _,
            nowhere: _,
            closed: _,
            placed_early_elsewhere: _,
            taken_early: _,
            writing: _,
            erased,
            place,
            faults,
            flows,
            fronts,
            brackets,
            serials,
            definition,
            branch_fields,
            held,
            new_values,
            sequences_holding,
            undecided,
            leans,
            looked,
            acted,
            tracked,
            checked,
            built_at,
            whole_around,
            reasons,
            declaring,
            owed_kinds,
            owed,
            demanded,
            lambdas,
            lambda,
            begun,
            results,
            types,
            // Taken back first, above.
            captures: _,
            read_back,
        } = mark;
        self.events.truncate(events);
        self.erased = erased;
        self.place = place;
        self.faults.truncate(faults);
        self.flows = flows;
        self.fronts = fronts;
        self.brackets = brackets;
        self.serials = serials;
        self.definition = definition;
        self.branch_fields = branch_fields;
        self.held = held;
        self.new_values = new_values;
        self.sequences_holding = sequences_holding;
        self.undecided = undecided;
        self.leans.truncate(leans);
        self.looked.truncate(looked);
        self.acted = acted;
        self.tracked = tracked;
        self.checked = checked;
        self.built_at = built_at;
        self.whole_around = whole_around;
        self.reasons.truncate(reasons);
        self.declaring = declaring;
        self.owed_kinds.truncate(owed_kinds);
        self.owed.truncate(owed);
        self.demanded.truncate(demanded);
        self.lambdas.truncate(lambdas);
        for (number, result) in results {
            if let Some(open) = self.lambdas.get_mut(number as usize) {
                open.result = result;
            }
        }
        self.lambda = lambda;
        self.begun = begun;
        self.types = types;
        self.read_back = read_back;
    }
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

type Rule<T> = Result<T, Refusal>;

/// What a replay refuses, for whoever runs the rules.
pub type Faults<'s> = Vec<Fault>;

impl<'s> Check<'s> {
    /// Says where what the driver walks next stands in the source: the
    /// place a use, a binder or the end of a path is blamed at.
    /// A mark written inside a type, or at the head of a result, on
    /// `type_`: refused where it changes the class, judged at the replay
    /// where the class waits.
    ///
    /// # Errors
    ///
    /// What the class refuses.
    pub fn mark_inside(&mut self, mark: Class, type_: Value) -> Result<(), Wrong> {
        self.oblige(Obligation::Unchanged { mark, type_ })
    }

    /// Says where the driver stands: the spot the count blames from
    /// here on, and where a site made from here on was made.
    pub fn at(&mut self, place: Spot) {
        self.count.place = place;
        self.standing = place;
    }

    /// Announces a part that a rule will be given once it is walked: the
    /// function of a call, the scrutinee of a `match`, a value a pattern
    /// opens or a field is read of. A subject no rule takes is nothing.
    pub fn subject(&mut self) -> Subject {
        let raised = self.raised();
        let attempt = self.serials.now();
        if self.count.erased > 0 {
            return Subject(None, raised, attempt);
        }
        self.count.push(Event::Nothing);
        Subject(Some(self.count.events.len() as u32 - 1), raised, attempt)
    }

    /// How many calls that are no term are typed and not bound: a mark
    /// for `verdict_since` and `bound_since`. O(1).
    #[must_use]
    pub fn raised(&self) -> Raised {
        Raised {
            new: self.count.new_values,
            undecided: self.count.undecided.len() as u32,
            attempt: self.serials.now(),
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
    pub fn undecided_since(&self, mark: Raised) -> &[Leaned] {
        self.count
            .undecided
            .get(mark.undecided as usize..)
            .unwrap_or_default()
    }

    /// Says that the calls typed since a mark are bound: a statement in
    /// front of the one in work names what they give, or a function
    /// holds them in its body. O(1).
    pub(crate) fn bound_since(&mut self, mark: Raised) {
        self.count.new_values = mark.new;
        self.count.undecided.truncate(mark.undecided as usize);
    }

    /// Says that what was typed since `mark` stands in the sequence and no
    /// longer in the statement in work: the entry of a label, whose calls
    /// give the value of the sequence from there. The sequence holds it
    /// (`sequence_ends`). O(the members leaned on since).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the mark was made in an attempt given up, or
    /// before the sequence was opened: the calls it would move were not
    /// typed in the sequence.
    pub fn held_by_sequence(
        &mut self,
        sequence: &mut crate::rules::typing::Sequence,
        mark: Raised,
    ) -> Result<(), Wrong> {
        self.alive(mark.attempt)?;
        let opened = sequence.opened_at;
        if mark.new < opened.new || mark.undecided < opened.undecided {
            return Err(Wrong::Misplaced);
        }
        let verdict = self.verdict_since(mark);
        let members = self.undecided_since(mark).to_vec();
        sequence.hold(self, verdict, &members);
        self.bound_since(mark);
        Ok(())
    }

    /// Says that what was typed since `mark`, which leans on members not
    /// decided yet and holds no call that is no term, stands where it is:
    /// each member it leans on is leaned on at `spot`, refused where the
    /// end of the block finds it an action. O(those members).
    ///
    /// # Errors
    ///
    /// `NewValueInsideExpression` where a call that is no term was typed
    /// since: that one needs a name; `Misplaced` where the mark was made
    /// in an attempt given up.
    pub fn stands_leaning(&mut self, mark: Raised, spot: Spot) -> Result<(), Wrong> {
        self.alive(mark.attempt)?;
        if self.verdict_since(mark) == Verdict::NoTerm {
            return Err(Wrong::NewValueInsideExpression);
        }
        for member in self.undecided_since(mark).to_vec() {
            self.lean(member, spot);
        }
        self.bound_since(mark);
        Ok(())
    }

    /// Refuses a subject that gives a new value: a value a rule looks at
    /// has a name (`language/syntax.md`, Blocks).
    pub(crate) fn names_its_value(&self, subject: &Subject) -> Result<(), Wrong> {
        self.alive(subject.2)?;
        match self.verdict_since(subject.1) {
            Verdict::NoTerm => Err(Wrong::NewValueInsideExpression),
            Verdict::Term | Verdict::Undecided => Ok(()),
        }
    }

    fn log(&mut self, event: Event) {
        if self.count.erased == 0 {
            self.count.push(event);
        }
    }

    pub(crate) fn fault(&mut self, kind: FaultKind, local: Option<Local>, other: Option<Spot>) {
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

    /// A fault of an obligation, with the type it was owed of.
    pub(crate) fn obligation_fault(&mut self, kind: FaultKind, obligation: &Obligation) {
        self.fault(kind, None, None);
        if let Some(fault) = self.count.faults.last_mut() {
            fault.type_ = obligation.type_();
        }
    }

    /// What the subject was, said by the rule that was given it.
    pub(crate) fn take_subject(&mut self, subject: &Subject, kind: SubjectKind) -> Option<u32> {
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
            place: self.count.place,
        };
        self.count.push(Event::Leave);
        Some(event)
    }

    /// The value of a definition begins: it stands in a position of its
    /// own, where a function may have keys, and nothing runs at the top
    /// level (`definition_ends`).
    pub(crate) fn definition_begins(&mut self, type_: Value) -> DefinitionBegun {
        let entry = self.enter_constant(type_, Computes::WhereFree);
        let mark = self.raised();
        let around = self
            .count
            .definition
            .replace((self.count.flows.len(), self.count.erased));
        DefinitionBegun {
            entry,
            mark,
            around,
            type_,
        }
    }

    /// The value of a definition, walked: it stands in the position
    /// entered for it, its events there where it was walked apart, and
    /// the checker computes it where the definition is of class `free`
    /// (`language/syntax.md`, Definitions). What it holds that may not
    /// end is the definition's to state (`holds.rs`).
    ///
    /// # Errors
    ///
    /// `Misplaced`.
    pub(crate) fn definition_ends(
        &mut self,
        begun: DefinitionBegun,
        value: &Typed,
    ) -> Result<(), Wrong> {
        let DefinitionBegun {
            entry,
            mark,
            around,
            type_,
        } = begun;
        self.count.definition = around;
        let taken = self.take_place(value);
        if taken.is_ok()
            && let Ok(computed) = self.value(value)
        {
            self.constant_ends(entry, computed, type_);
        }
        self.leave();
        self.nothing_runs_since(mark);
        taken
    }

    /// Walks the value of a definition at the top level, the driver's
    /// `walk`, where a function may have keys (`language/values.md`,
    /// What is chosen at compile time). O(1) beside `walk`.
    pub fn definition_walk<D: Driver<'s>, T>(driver: &mut D, walk: impl FnOnce(&mut D) -> T) -> T {
        let check = driver.check();
        let around = check
            .count
            .definition
            .replace((check.count.flows.len(), check.count.erased));
        let opened = check.bracket_opens();
        let answer = walk(driver);
        let check = driver.check();
        if check.bracket_closes(opened) {
            check.count.definition = around;
        }
        answer
    }

    /// Opens a bracket of a driver (`Driver`). O(1).
    pub(crate) fn bracket_opens(&mut self) -> Opened {
        self.count.brackets += 1;
        Opened(self.count.brackets - 1, self.identity)
    }

    /// Closes a bracket: whether it was open still, which it is unless an
    /// attempt given up inside it took back its opening. A bracket that
    /// closes on another check than it opened on, which its code put in
    /// the place of the one lent, closes nothing, and that check stands
    /// in a bracket from then on (`bracket_open`). O(1).
    pub(crate) fn bracket_closes(&mut self, opened: Opened) -> bool {
        if opened.1 != self.identity {
            self.replaced = true;
            return false;
        }
        let open = self.count.brackets == opened.0 + 1;
        if open {
            self.count.brackets -= 1;
        }
        open
    }

    /// Whether a bracket of a driver is open (`Driver`), or the check was
    /// put in the place of another inside one. O(1).
    pub(crate) fn bracket_open(&self) -> bool {
        self.count.brackets > 0 || self.replaced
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
                    self.lean(member, place);
                }
            }
            Verdict::Term => {}
        }
        self.bound_since(mark);
    }

    /// The same rule where the type was found from the value: the driver
    /// walked the value as `subject`, inside `Check::definition_walk`.
    pub fn defined(&mut self, subject: &Subject, typed: &Typed) -> Result<(), Wrong> {
        self.alive(subject.2)?;
        self.take_place(typed)?;
        let type_ = typed.type_();
        let value = self.value(typed).ok();
        self.take_subject(subject, SubjectKind::Computed { type_, value });
        self.nothing_runs_since(subject.1);
        Ok(())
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
    pub fn in_hand(&mut self, local: Local) -> Result<bool, Refusal> {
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
        }) = self.state.region()[local].origin()
        else {
            return Ok(false);
        };
        let type_ = self.state.region()[local].type_();
        Ok(matches!(
            self.held(mark, type_, crate::rules::class::Held::Linear)?,
            crate::rules::class::Held::Free | crate::rules::class::Held::Linear
        ))
    }

    /// Whether a value of a type is one the program has in hand
    /// (`language/memory.md`, Forgetting), which `held` fills: a name
    /// held in the program, a field in the program of a value in hand, a
    /// tuple or a constructor whose fields in the program are in hand,
    /// numbers, lists written out of such values, or functions. A field
    /// held `ghost` asks nothing: it does not run, and `Filled` reads a
    /// value through its layout, where an erased field holds no cell
    /// (`.Erased`). A name bound to one of these is read through its
    /// value. O(the nodes read), in a loop.
    ///
    /// # Errors
    ///
    /// What reading the class of a type refuses.
    pub fn in_hand_value(&mut self, value: Value, type_: Value) -> Result<bool, Refusal> {
        let mut work: ValuesTyped = vec![(value, type_)];
        while let Some((value, type_)) = work.pop() {
            let value = self.state.force(&self.work, value)?;
            match value {
                Value::Local(local) => {
                    if !self.in_hand(local)? {
                        return Ok(false);
                    }
                }
                // A function, and a type, which holds no cell.
                Value::Function(_)
                | Value::Sort(..)
                | Value::FunctionType(_)
                | Value::TupleType(_) => {}
                Value::Literal(literal) => {
                    if let crate::rules::value::LiteralNode::List { of, items, .. } =
                        self.state.region()[literal]
                    {
                        let element = self.state.region()[of]
                            .arguments()
                            .and_then(|given| self.state.region().value(given.start()))
                            .ok_or(Wrong::Malformed)?;
                        for position in 0..items.count() {
                            let item = self.state.region().value(items.start() + position);
                            work.push((item.ok_or(Wrong::Malformed)?, element));
                        }
                    }
                }
                Value::Tuple(tuple) => {
                    let Value::TupleType(closure) = self.weak_head(type_)? else {
                        return Ok(false);
                    };
                    let telescope = self.telescope_of(closure)?;
                    let fields = self.state.region()[tuple].fields();
                    self.fields_in_hand(telescope, fields, &mut work)?;
                }
                Value::Rigid(rigid) => {
                    // A former applied is a type. A constructor holds the
                    // parameters of its former, then its fields. A call of
                    // a member with no body, as a `ghost` external, is none
                    // of these: what it gives names no value the program
                    // holds.
                    let Some((node, _)) = self.state.constructor_of(&self.work, value)? else {
                        let global = self.state.region()[rigid].global();
                        if matches!(
                            self.state.declaration(&self.work, global),
                            Some(luminus_terms::Declaration::Former { .. })
                        ) {
                            continue;
                        }
                        return Ok(false);
                    };
                    let Value::Rigid(former) = self.weak_head(type_)? else {
                        return Ok(false);
                    };
                    let former = self.state.region()[former];
                    let (Some(telescope), _) = self.fields_of(former, node.mention())? else {
                        continue;
                    };
                    let given = node.arguments().ok_or(Wrong::Malformed)?;
                    self.fields_in_hand(telescope, given, &mut work)?;
                }
                Value::Neutral(neutral) => {
                    let node = self.state.region()[neutral];
                    let Some(crate::rules::value::Elimination::Project(_)) = node.elimination()
                    else {
                        return Ok(false);
                    };
                    // A field in the program: of a type not erased.
                    if self.held(None, type_, Held::Linear)? == Held::Ghost {
                        return Ok(false);
                    }
                    let of = match (node.of(), node.head()) {
                        (Some(of), _) => Value::Neutral(of),
                        (None, crate::rules::value::Head::Local(local)) => Value::Local(local),
                        _ => return Ok(false),
                    };
                    let Some(of_type) = self.type_of_waiting(of)? else {
                        return Ok(false);
                    };
                    work.push((of, of_type));
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// The fields of a tuple or a constructor, from the binder of the
    /// telescope given so far on, each with its type, onto `work`: those
    /// in the program, which are to be in hand.
    fn fields_in_hand(
        &mut self,
        mut telescope: Telescope,
        values: crate::rules::value::Arguments,
        work: &mut ValuesTyped,
    ) -> Result<(), Refusal> {
        let closure = self.closure_of(&telescope);
        while telescope.given() < telescope.count() {
            let position = telescope.given();
            let field = self
                .state
                .region()
                .value(values.start() + position)
                .ok_or(Wrong::Malformed)?;
            let type_ = self.parameter(&telescope)?;
            let mark = self
                .state
                .binder(&self.work, closure, position as usize)?
                .mark;
            if self.held(mark, type_, Held::Linear)? != Held::Ghost {
                work.push((field, type_));
            }
            self.give(&mut telescope, field)?;
        }
        Ok(())
    }

    #[must_use]
    pub fn bound_where_counted(&self, local: Local) -> bool {
        matches!(
            self.state.region()[local].origin(),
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

    /// Enters an erased position that is a type: the type of a binder, a
    /// result, a motive, a hypothesis, what a statement or a `cast`
    /// states. A mention there is no capture (`language/syntax.md`, What
    /// no lambda captures).
    pub(crate) fn enter_type(&mut self) {
        self.count.erased += 1;
        self.count.types.get_or_insert(self.count.erased);
    }

    /// A mention of a local, at the rule of a variable that stands in
    /// `environment`: where a lambda is open around it, the local was made
    /// before the innermost began, and it stands in no type position, it
    /// is a capture, erased or not, judged when the member is whole.
    pub(crate) fn captured(&mut self, local: Local, environment: crate::rules::value::Environment) {
        let Some(lambda) = self.count.innermost_lambda() else {
            return;
        };
        if self.count.types.is_some() || local.made_since(lambda.locals) {
            return;
        }
        self.count.captures.push(Capture {
            local,
            place: self.count.place,
            environment,
            refinement: self.state.region().refined(),
            kind: lambda.kind,
            result: lambda.result,
        });
    }

    /// Whether a mention of `local` where the walk stands would capture
    /// it: a lambda is open around the walk and the local was made before
    /// it began. The rule of a variable notes such a mention
    /// (`captured`), and the search for tokens asks it of each token in
    /// scope, since a lambda uses no token of the scope around it
    /// (`language/syntax.md`, Lambdas). O(1).
    pub fn made_outside_lambda(&self, local: Local) -> bool {
        self.count
            .innermost_lambda()
            .is_some_and(|lambda| !local.made_since(lambda.locals))
    }

    /// How many lambdas are open around the walk: a lambda's own body is
    /// where as many are open as where it began, and one more.
    pub fn lambdas_open(&self) -> usize {
        self.count
            .innermost_lambda()
            .map_or(0, |lambda| lambda.open as usize)
    }

    /// The type of the body of the lambda opened last, under its binders.
    pub(crate) fn lambda_result(&mut self, result: Value) {
        if let Some(lambda) = self
            .count
            .lambda
            .and_then(|number| self.count.lambdas.get_mut(number as usize))
        {
            lambda.result = Some(result);
        }
    }

    /// Enters the position of a part given to a binder.
    pub(crate) fn enter_held(
        &mut self,
        type_: Value,
        mark: Option<Class>,
        to: Given,
    ) -> Result<(), Wrong> {
        if self.count.erased == 0 {
            let inside = self.held_inside(to)?;
            match self.held(mark, type_, inside) {
                Ok(Held::Ghost) if to.erases_ghost(mark) => {}
                Ok(_) | Err(Refusal::Stuck(_)) => {
                    self.count.push(Event::EnterHeld { type_, mark, to });
                    self.flow(Standing::Held {
                        type_,
                        mark,
                        inside,
                    });
                    return Ok(());
                }
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            }
        }
        self.count.erased += 1;
        Ok(())
    }

    /// How the value a part given `to` is a part of holds it
    /// (`Given::held_inside`), the part it is given inside where the walk
    /// stands. The replay asks the same of its position (`held_position`).
    fn held_inside(&mut self, to: Given) -> Result<Held, Wrong> {
        let enclosing_tracked = match self.count.flows.last() {
            Some(&(
                Standing::Held {
                    type_,
                    mark,
                    inside,
                },
                _,
            )) if to.builds() => match self.held(mark, type_, inside) {
                Ok(held) => held == Held::Tracked,
                Err(Refusal::Stuck(_)) => false,
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            },
            _ => false,
        };
        Ok(to.held_inside(self.count.tracked > 0, enclosing_tracked))
    }

    /// Enters the position of the body of a function.
    pub(crate) fn enter_result(&mut self, type_: Value) {
        if self.count.erased == 0 {
            let place = self.count.place;
            self.count.push(Event::EnterResult { type_, place });
            self.flow(Standing::Result { type_ });
        } else {
            self.count.erased += 1;
        }
    }

    /// Where a `_` written now would stand.
    #[must_use]
    pub fn standing(&self) -> Standing {
        if self.count.erased > 0 {
            return Standing::Erased;
        }
        self.count
            .flows
            .last()
            .map_or(Standing::Untyped, |(standing, _)| *standing)
    }

    /// The kind of the code where the walk stands: erased in an erased
    /// position, tracked in the body of a tracked function, which emits
    /// no code, and otherwise code that runs (`language/theory.md`, Three
    /// kinds of function). A join point is of this kind. O(1).
    #[must_use]
    pub fn kind_here(&self) -> Kind {
        if self.count.erased > 0 {
            Kind::Erased
        } else if self.count.tracked > 0 {
            Kind::Tracked
        } else {
            Kind::Runs
        }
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
    fn flow(&mut self, standing: Standing) {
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

    /// Walks a part given to a name of `type_`, the driver's `walk`:
    /// where a driver binds the part in front of the statement in work,
    /// it stands as the value of that statement does
    /// (`Check::bind_type`), whatever position the statement in work
    /// stands in. O(1) beside `walk`.
    ///
    /// # Errors
    ///
    /// What the class of the type refuses, before anything is walked.
    pub fn given_to_name<D: Driver<'s>, T>(
        driver: &mut D,
        type_: Value,
        walk: impl FnOnce(&mut D) -> T,
    ) -> Result<T, Wrong> {
        let check = driver.check();
        check.enter_held(type_, None, crate::rules::count::Given::name())?;
        let opened = check.bracket_opens();
        let answer = walk(driver);
        let check = driver.check();
        if check.bracket_closes(opened) {
            check.leave();
        }
        Ok(answer)
    }

    /// Marks where a part stands that is walked later. O(1).
    pub fn later(&mut self) -> Later {
        let splice = (self.count.erased == 0).then(|| {
            let record = self.count.new_record(true);
            (self.count.place(record, false), record)
        });
        Later {
            splice,
            erased: self.count.erased,
            tracked: self.count.tracked,
            checked: self.count.checked,
            serial: self.count.flows.last().map_or(0, |(_, serial)| *serial),
            standing: self.standing(),
            place: self.count.place,
            stood: self.stood(),
            refined: self.refinement(),
            lambda: self.count.lambda,
            types: self.count.types,
            attempt: self.serials.now(),
        }
    }

    /// Walks a part where `later` marked it, the driver's `walk`, given
    /// what was kept with it: the events of the walk are replayed there,
    /// and the walk stands as the part stood, in the bodies and the
    /// entries of labels it stood in (`Check::stand_where`) and under the
    /// refinement in force there, which is in force again after. What was
    /// walked before and kept with `later` was made in the position this
    /// stands the walk in again. What the walk answered, and whether a
    /// call that is no term was typed in it, which is not told the
    /// statement around. O(1) beside `walk` and the bodies around.
    ///
    /// # Errors
    ///
    /// `Malformed` where the part stood in a statement that ended, and
    /// nothing is walked.
    pub fn resumed<D: Driver<'s>, K, T>(
        driver: &mut D,
        later: &Later,
        kept: K,
        walk: impl FnOnce(&mut D, K) -> T,
    ) -> Result<(T, WalkGave), Wrong> {
        let resuming = driver.check().resume_begins(later)?;
        let answer = walk(driver, kept);
        Ok(driver.check().resume_ends(resuming, answer))
    }

    fn resume_begins(&mut self, later: &Later) -> Result<Resuming, Wrong> {
        self.alive(later.attempt)?;
        let aside = self.stand_where(later.stood)?;
        let refined = self.refinement();
        self.refine_to(later.refined);
        let erased = std::mem::replace(&mut self.count.erased, later.erased);
        let tracked = std::mem::replace(&mut self.count.tracked, later.tracked);
        let checked = std::mem::replace(&mut self.count.checked, later.checked);
        let flows = std::mem::replace(&mut self.count.flows, vec![(later.standing, later.serial)]);
        let place = std::mem::replace(&mut self.count.place, later.place);
        let lambda = std::mem::replace(&mut self.count.lambda, later.lambda);
        let types = std::mem::replace(&mut self.count.types, later.types);
        let around = self.raised();
        if let Some((_, record)) = later.splice {
            self.count.writing.push(record);
        }
        Ok(Resuming {
            erased,
            tracked,
            checked,
            flows,
            place,
            around,
            splice: later.splice,
            aside,
            refined,
            lambda,
            types,
            opened: self.bracket_opens(),
        })
    }

    fn resume_ends<T>(&mut self, resuming: Resuming, answer: T) -> (T, WalkGave) {
        let Resuming {
            erased,
            tracked,
            checked,
            flows,
            place,
            around,
            splice,
            aside,
            refined,
            lambda,
            types,
            opened,
        } = resuming;
        if !self.bracket_closes(opened) {
            let gave = WalkGave {
                verdict: Verdict::Term,
                members: Vec::new(),
                attempt: self.serials.now(),
            };
            return (answer, gave);
        }
        if let Some((_, record)) = splice {
            self.count.writing.pop();
            self.parts_closed();
            self.count.close(record);
        }
        self.stand_back(aside);
        self.refine_to(refined);
        self.count.erased = erased;
        self.count.tracked = tracked;
        self.count.checked = checked;
        self.count.flows = flows;
        self.count.place = place;
        self.count.lambda = lambda;
        self.count.types = types;
        let gave = WalkGave {
            verdict: self.verdict_since(around),
            members: self.undecided_since(around).to_vec(),
            attempt: self.serials.now(),
        };
        self.bound_since(around);
        (answer, gave)
    }

    /// Opens a record of its own for a part (`Check::part`), which is
    /// read only where `stands` places it, or where the engine places it
    /// early, for one walked where its rule asked it. O(1).
    fn apart_begins(&mut self, where_asked: bool) -> Apart {
        let start = self.count.events.len() as u32;
        let record = self.count.new_record(where_asked);
        self.count.writing.push(record);
        Apart {
            record,
            start,
            opened: self.bracket_opens(),
        }
    }

    /// Closes the record `apart_begins` opened: the events written in
    /// it, none where an attempt given up took back its opening. O(1).
    fn apart_ends(&mut self, apart: Apart) -> Option<Logged> {
        if !self.bracket_closes(apart.opened) {
            return None;
        }
        self.count.writing.pop();
        self.parts_closed();
        self.count.close(apart.record);
        Some(Logged {
            record: apart.record,
            start: apart.start,
            end: self.count.events.len() as u32,
        })
    }

    /// Walks what stands nowhere, the driver's `walk`: a question a
    /// search asks, as whether a proof is found, whose events are none of
    /// the term written. Its events are placed nowhere once it is done,
    /// and its uses are spent on no path. O(the locals it used) beside
    /// `walk`.
    pub fn aside<D: Driver<'s>, T>(driver: &mut D, walk: impl FnOnce(&mut D) -> T) -> T {
        let apart = driver.check().apart_begins(false);
        let answer = walk(driver);
        let check = driver.check();
        if let Some(logged) = check.apart_ends(apart) {
            check.placed_nowhere(logged);
        }
        answer
    }

    /// Walks a part where the rule that takes it asked it, the driver's
    /// `walk`, in the position the rule entered: the events of its walk
    /// are a record of their own, which the part carries and the rule
    /// that takes it places where it stands (`Check::stands`). The engine
    /// may read a statement finished inside it before the rule takes it
    /// (`Check::count_finished`), so the rule takes it there, with
    /// nothing logged between. A part the walk gives that carries a
    /// record of its own stands as the whole of this walk: its record is
    /// placed at the end of this one. Every part a driver walks is walked
    /// so, or as `part_apart`. O(1) beside `walk`.
    ///
    /// # Errors
    ///
    /// What the walk refused.
    pub fn part<D: Driver<'s>, E>(
        driver: &mut D,
        walk: impl FnOnce(&mut D) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        let apart = driver.check().apart_begins(true);
        let walked = walk(driver);
        driver.check().part_ends(apart, walked)
    }

    /// Walks a part whose place a later rule decides, the driver's
    /// `walk`, as the scrutinee of a `match` that rows take or an operand
    /// that is a part of the next: as `part`, but nothing inside it is
    /// read before it is taken, wherever and whenever that is. O(1)
    /// beside `walk`.
    ///
    /// # Errors
    ///
    /// What the walk refused.
    pub fn part_apart<D: Driver<'s>, E>(
        driver: &mut D,
        walk: impl FnOnce(&mut D) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        let apart = driver.check().apart_begins(false);
        let walked = walk(driver);
        driver.check().part_ends(apart, walked)
    }

    /// Closes the record of a part, with what its walk answered: the
    /// part carries the record (`Check::part`).
    fn part_ends<E>(&mut self, apart: Apart, walked: Result<Typed, E>) -> Result<Typed, E> {
        let walked = walked.map(|mut typed| {
            if let Some(inner) = typed.made.logged.take() {
                self.stands(inner);
            }
            typed
        });
        let logged = self.apart_ends(apart);
        walked.map(|mut typed| {
            typed.made.logged = logged;
            typed
        })
    }

    /// Says that a part walked stands here: its record is read here, for
    /// what it owes alone where nothing is counted (`Event::Part`). A
    /// record is placed once: a part a rule takes twice, as a subject and
    /// as a value, stands where it was first taken. O(1).
    pub(crate) fn stands(&mut self, logged: Logged) {
        if self.count.records[logged.record as usize].early {
            self.taken_where_placed_early(logged.record);
            return;
        }
        if logged.is_empty() || self.count.said(logged.record) {
            return;
        }
        let erased = self.count.erased > 0;
        self.count.place(logged.record, erased);
    }

    /// Says that the events of a part walked stand nowhere: the uses it
    /// logged are none on any path. O(1).
    pub(crate) fn placed_nowhere(&mut self, logged: Logged) {
        if self.count.records[logged.record as usize].early {
            // The engine read it where it was walked.
            self.count.placed_early_elsewhere = true;
            return;
        }
        if logged.is_empty() || self.count.said(logged.record) {
            return;
        }
        self.count.records[logged.record as usize].stands = Stands::Nowhere;
        self.count.nowhere.push(logged.record);
    }

    /// The first take of a part the engine placed early: it stands there
    /// where its `Part` is the last event of the record it was opened
    /// inside, in a position as erased as where it opened. O(1).
    fn taken_where_placed_early(&mut self, record: u32) {
        let placed = self.count.records[record as usize];
        let Stands::At(part) = placed.stands else {
            return;
        };
        let here = self.count.records[placed.within as usize].last == part
            && placed.erased == (self.count.erased > 0);
        if !here {
            self.count.placed_early_elsewhere = true;
        }
        self.count.records[record as usize].early = false;
        self.count.taken_early.push(record);
    }

    /// Says that the value of the statement in work holds what a walk
    /// taken up in it typed (`Check::resumed`), which the rules made: a
    /// call that is no term, or one that leans on a member not decided
    /// yet. Whoever drives says it where the walk stood in the statement
    /// in work and no statement was reserved for it.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the walk was taken up in an attempt given up.
    pub fn walk_gives(&mut self, gave: WalkGave) -> Result<(), Wrong> {
        self.alive(gave.attempt)?;
        let holds = Holds {
            verdict: gave.verdict,
            members: gave.members,
        };
        self.gives(&holds);
        Ok(())
    }

    /// Says that what was just written holds what a sequence holds: a
    /// part bound in front of a statement of it was counted as bound
    /// there, and the sequence, as a part of what holds it, gives a new
    /// value, or one where a member not decided yet is an action.
    pub(crate) fn gives(&mut self, holds: &Holds) {
        match holds.verdict {
            Verdict::NoTerm => self.count.new_values += 1,
            Verdict::Undecided => self.count.undecided.extend_from_slice(&holds.members),
            Verdict::Term => {}
        }
    }

    /// Leaves the position entered last.
    pub(crate) fn leave(&mut self) {
        if self.count.erased > 0 {
            if self.count.types == Some(self.count.erased) {
                self.count.types = None;
            }
            self.count.erased -= 1;
        } else {
            self.count.push(Event::Leave);
            self.count.flows.pop();
        }
    }

    /// A local a rule bound, with the mark of its binder; `inside` is the
    /// subject it is a field of, and `field` the number of the field.
    pub(crate) fn bound(
        &mut self,
        local: Value,
        mark: Option<Class>,
        inside: Option<u32>,
        field: u32,
    ) {
        self.bound_from(local, mark, (inside, field), None, None);
    }

    /// A name a sequence binds to a value, with the mark of its binder:
    /// `entered` is where the position of the value was entered, so that
    /// the name is closed where its value is.
    pub(crate) fn bound_to(&mut self, local: Value, mark: Option<Class>, entered: Entry) {
        self.bound_from(local, mark, (None, 0), None, entered.0);
    }

    /// A local whose value the checker computes: a key, a binder whose
    /// type is a sort or a family of types of a function that runs, or a
    /// constant of a sequence (`language/values.md`, Constants and
    /// keys). It is closed, and has the class of its type.
    pub(crate) fn bound_constant(&mut self, local: Value) {
        if let Value::Local(local) = local {
            let place = self.count.place;
            self.state.region_mut().set_origin(
                local,
                if self.count.erased > 0 {
                    Origin::Bound(Holding::Erased)
                } else {
                    Origin::Constant
                },
            );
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
    pub fn began(&mut self) -> Began {
        self.count.begans += 1;
        let number = self.count.begans;
        self.count
            .begun
            .push((number, self.count.writing.len() as u32));
        Began(
            self.entry(),
            self.raised(),
            self.serials.now(),
            BeganBy::Began(number),
        )
    }

    /// Takes a `Began` where a part is bound, or as unused: refused where
    /// it was made in an attempt given up, where one made after it is
    /// open still, or where the subject it was made of was taken. O(1).
    ///
    /// # Errors
    ///
    /// `Misplaced` where it is refused.
    pub(crate) fn began_taken(&mut self, began: &Began) -> Result<(), Wrong> {
        self.alive(began.2)?;
        match began.3 {
            BeganBy::Began(number)
                if self.count.begun.last().map(|(open, _)| *open) == Some(number) =>
            {
                self.count.begun.pop();
                Ok(())
            }
            BeganBy::Began(_) => Err(Wrong::Misplaced),
            BeganBy::Subject(None) => Ok(()),
            BeganBy::Subject(Some(event)) => match self.count.events.get(event as usize) {
                Some(Event::Nothing) => Ok(()),
                _ => Err(Wrong::Misplaced),
            },
        }
    }

    /// Ends the `Began`s made inside the records of parts that closed.
    /// O(those).
    fn parts_closed(&mut self) {
        let writing = self.count.writing.len() as u32;
        while self
            .count
            .begun
            .last()
            .is_some_and(|(_, inside)| *inside > writing)
        {
            self.count.begun.pop();
        }
    }

    /// Takes a `Began` whose part is bound nowhere: it stands where it was
    /// walked. O(1).
    ///
    /// # Errors
    ///
    /// `Misplaced` as `began_taken` refuses.
    pub fn began_unused(&mut self, began: Began) -> Result<(), Wrong> {
        self.began_taken(&began)
    }

    /// Enters the position of a part the checker computes, of a type.
    /// Where it stands where code runs, what it computes to is asked at
    /// the replay (`constant.rs`); `constant_ends` gives it.
    pub(crate) fn enter_constant(&mut self, type_: Value, computes: Computes) -> Entry {
        if self.count.erased > 0 {
            self.count.erased += 1;
            return Entry(None);
        }
        let entry = Entry(Some(self.count.events.len() as u32));
        let place = self.count.place;
        self.count.push(Event::EnterConstant {
            type_,
            value: None,
            computes,
            place,
        });
        self.flow(Standing::Constant { type_ });
        entry
    }

    /// Walks a part the checker computes, the driver's `walk`,
    /// `constant e` where its type is found from it: its value is then
    /// bound in front of its statement as a constant
    /// (`Check::bind_in_front`). A part of its own: its events, the
    /// standing among them, stand where the statement that binds it
    /// takes it, and what the part computes to is what its standing
    /// computed. O(1) beside `walk` and reading its value.
    ///
    /// # Errors
    ///
    /// What the walk refused.
    pub fn computed<D: Driver<'s>, E>(
        driver: &mut D,
        walk: impl FnOnce(&mut D) -> Result<Typed, E>,
    ) -> Result<Typed, E> {
        let check = driver.check();
        let apart = check.apart_begins(true);
        let entry = check.enter_constant(Value::sort(None), Computes::Always);
        let opened = check.bracket_opens();
        let walked = walk(driver);
        let check = driver.check();
        if !check.bracket_closes(opened) {
            return walked;
        }
        if let Ok(typed) = &walked {
            check.stands_inside(typed);
            if let Ok(value) = check.value(typed) {
                check.constant_ends(entry, value, typed.type_());
            }
        }
        check.leave();
        check.part_ends(apart, walked)
    }

    /// What the part of a constant standing computes to, and its type
    /// where it was found from the value.
    pub(crate) fn constant_ends(&mut self, entry: Entry, value: Value, type_: Value) {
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
    pub fn field_stands_at(&mut self, field: u32, place: Spot) {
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
        local: Value,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Value,
    ) {
        self.bound_from(local, mark, (inside, field), Some(from), None);
    }

    fn bound_from(
        &mut self,
        local: Value,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Option<Value>,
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
            self.state.region_mut().set_origin(
                local,
                match from {
                    Some(from) => Origin::Field { holding, from },
                    None => Origin::Bound(holding),
                },
            );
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
    /// statements a driver binds in front of it (`Check::in_front`): the replay
    /// keeps how many positions stand there. O(1).
    pub fn statement_depth(&mut self) -> StatementDepth {
        if self.count.erased > 0 {
            return StatementDepth(None, self.count.erased, self.state.region().locals_made());
        }
        self.count.push(Event::Begins);
        StatementDepth(
            Some(self.count.events.len() as u32 - 1),
            0,
            self.state.region().locals_made(),
        )
    }

    /// Whether a part walked now, where nothing runs, may be bound in
    /// front of the statement that began at `depth`: that statement is
    /// one where nothing runs, and the part stands in no type it opened
    /// since. A part in a type, or in an erased argument of a statement
    /// that runs, has no statement there. O(1).
    #[must_use]
    pub fn erased_in_front_of(&self, depth: StatementDepth) -> bool {
        depth.1 > 0 && self.count.types.is_none_or(|types| types <= depth.1)
    }

    /// Writes a statement bound in front of the statement in work, which
    /// began at `depth`, by the driver's `write`: what is logged while it
    /// writes stands where the statement in work began, outside every
    /// position entered since, as the rules walk it among the statements
    /// of its sequence (`Event::Front`). So the log of a sequence is one
    /// whichever run wrote it. A part walked in it stands in it where it
    /// is walked, and the statement that binds it is written into it.
    /// O(1) beside `write`.
    pub fn in_front<D: Driver<'s>, T>(
        driver: &mut D,
        depth: StatementDepth,
        write: impl FnOnce(&mut D) -> T,
    ) -> T {
        let check = driver.check();
        let front = depth.0.filter(|_| check.count.erased == 0).map(|began| {
            check.count.push(Event::Front { began });
            let front = check.count.events.len() as u32 - 1;
            check.count.fronts.push((began, front));
            front
        });
        let opened = check.bracket_opens();
        let written = write(driver);
        let check = driver.check();
        if check.bracket_closes(opened) && front.is_some() {
            check.count.push(Event::EndFront);
            check.count.fronts.pop();
        }
        written
    }

    /// The rule of a variable: it has the type of its binder, and it is
    /// used where it stands.
    pub(crate) fn mention_local(&mut self, local: Local) -> Value {
        let place = self.count.place;
        self.log(Event::Use { local, place });
        self.state.region()[local].type_()
    }

    /// A call compiled here, of a function with instance binders: the
    /// replay asks whether it demands a copy (`copies.rs`).
    pub(crate) fn copy_called(
        &mut self,
        function: Value,
        arguments: crate::rules::value::Arguments,
    ) {
        let place = self.count.place;
        let member = self.member_in_work().map(|(member, _)| member);
        self.log(Event::Copy {
            function,
            arguments,
            member,
            place,
        });
    }

    pub(crate) fn erased_mention(&mut self) {
        let place = self.count.place;
        self.log(Event::ErasedMention { place });
    }

    /// A call of a function, erased or not, with the verdict of the
    /// rule: a call that is no term gives a new value, and stands only
    /// where code runs. `members` are those not decided yet that the
    /// verdict leans on; `runs_action` says the callee is an action that
    /// runs, and `runs` that it is a function that runs and no label it
    /// jumps to. `place` is where the rule began: its parts, walked since,
    /// moved the place in force to the last of them.
    /// Logs a look at these tokens (`looks.rs`), wherever it stands:
    /// one where nothing runs is logged too, since the count asks where
    /// its tokens were. `runs` says the look is the load of a tag where
    /// code runs.
    pub(crate) fn look(&mut self, tokens: Vec<Value>, runs: bool) {
        let place = self.count.place;
        let start = self.count.looked.len() as u32;
        self.count.looked.extend(tokens);
        let end = self.count.looked.len() as u32;
        self.count.push(Event::Look {
            start,
            end,
            runs,
            place,
        });
    }

    pub(crate) fn called(
        &mut self,
        place: Spot,
        kind: Kind,
        verdict: Verdict,
        members: &[Leaned],
        (runs_action, runs): (bool, bool),
        instruction: Option<Instructed>,
    ) {
        match verdict {
            Verdict::NoTerm if self.count.erased > 0 => {
                self.fault(FaultKind::NoTermWhereNothingRuns, None, None);
            }
            Verdict::NoTerm => self.count.new_values += 1,
            Verdict::Undecided if self.count.erased > 0 => {
                if self.count.read_back == 0 {
                    for &member in members {
                        self.lean(member, place);
                    }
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
        if erased || no_term || checked || runs {
            self.log(Event::Call {
                erased,
                checked,
                no_term,
                runs_action,
                runs,
                instruction,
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
        self.count.push(Event::Reason(reason));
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
    pub(crate) fn lean_here(&mut self, leaned: Leaned) {
        let place = self.count.place;
        self.lean(leaned, place);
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
    /// its arguments go (`Given::tracked_binder`). O(1).
    pub(crate) fn compiled_here(&self) -> bool {
        self.count.erased == 0 && self.count.checked == 0 && self.count.tracked == 0
    }

    /// `join` says the function is that of a join point: its body may
    /// read what is around it, but no value used once (`join.rs`).
    pub(crate) fn function_begins(
        &mut self,
        kind: Kinded<Unknown>,
        framed: Framed,
    ) -> FunctionMark {
        // A tracked function emits no code, so its type is `ghost` and a
        // position may erase it; yet a value of it is called where code
        // runs and moves tokens, so its body counts them wherever it
        // stands (`language/theory.md`, Three kinds of function). One
        // whose kind is not found yet is logged too, and the replay
        // erases its body where it is not tracked.
        let erased = match kind {
            Kinded::Is(Kind::Tracked) | Kinded::Waits(_) => std::mem::take(&mut self.count.erased),
            Kinded::Is(_) => 0,
        };
        self.log(Event::Function {
            kind,
            framed,
            erased: erased > 0,
        });
        if kind == Kinded::Is(Kind::Tracked) {
            self.count.tracked += 1;
        }
        if kind == Kinded::Is(Kind::Checked) {
            self.count.checked += 1;
        }
        // A lambda captures; the function of a join point is code of the
        // one around it.
        let lambda = framed == Framed::Function;
        if lambda {
            // A lambda that stands in a type is in that type position
            // whole, so it captures nothing (`language/syntax.md`, What no
            // lambda captures).
            let types = self.count.types;
            let around = self.count.lambda;
            let open = self
                .count
                .innermost_lambda()
                .map_or(0, |lambda| lambda.open)
                + 1;
            self.count.lambda = Some(self.count.lambdas.len() as u32);
            self.count.lambdas.push(Lambda {
                locals: self.state.region().locals_made(),
                kind,
                result: None,
                types,
                around,
                open,
            });
        }
        FunctionMark {
            surely: self.count.acted,
            leans: self.count.leans.len() as u32,
            raised: self.raised(),
            lambda,
            erased,
        }
    }

    /// The end of a function: what its body ran, for a call through it.
    /// The calls of its body are those of the function, not of what
    /// holds it.
    pub(crate) fn function_ends(&mut self, kind: Kinded<Unknown>, begun: FunctionMark) -> Ran {
        let place = self.count.place;
        self.log(Event::EndFunction { place });
        if begun.lambda
            && let Some(lambda) = self.count.innermost_lambda()
        {
            self.count.lambda = lambda.around;
            self.count.types = lambda.types;
        }
        if kind == Kinded::Is(Kind::Tracked) {
            self.count.tracked -= 1;
        }
        if kind == Kinded::Is(Kind::Checked) {
            self.count.checked -= 1;
        }
        self.count.erased += begun.erased;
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
    pub(crate) fn rest_ends(&mut self, kind: Kinded<Unknown>, begun: FunctionMark) {
        let place = self.count.place;
        self.log(Event::EndFunction { place });
        if kind == Kinded::Is(Kind::Tracked) {
            self.count.tracked -= 1;
        }
        if kind == Kinded::Is(Kind::Checked) {
            self.count.checked -= 1;
        }
        self.count.erased += begun.erased;
    }

    /// The members not decided yet of a range of those leaned on.
    pub(crate) fn leaned(&self, start: u32, end: u32) -> &[Leaned] {
        &self.count.leans[start as usize..end as usize]
    }

    /// The branches of a `match` begin.
    pub(crate) fn branches_begin(&mut self) {
        self.log(Event::Branches);
    }

    pub(crate) fn branch_begins(&mut self) {
        self.log(Event::Branch);
    }

    /// The function of the join point `local` ended.
    pub(crate) fn join_function_ends(&mut self, local: Local) {
        self.log(Event::JoinEnds { local });
    }

    /// A call of the join point `local`.
    pub(crate) fn join_point_called(&mut self, local: Local) {
        self.log(Event::JoinCalled { local });
    }

    /// The end of a path whose value is of a type: where no constructor of
    /// it can be built, control never reaches it (rule 5 of Rules), and
    /// what the path leaves is excused.
    pub(crate) fn value_ends_path(&mut self, type_: Value) {
        if matches!(self.built(type_), Ok(crate::rules::built::Built::Never)) {
            self.log(Event::Unreached);
        }
    }

    /// A branch no value reaches: of a constructor that does not fit or
    /// is never built, or a default that stands for none.
    pub(crate) fn unreached_branch_begins(&mut self) {
        self.log(Event::Branch);
        self.log(Event::Unreached);
    }

    /// A variable the branch in work learns the value of, which the
    /// rule has defined: the replay defines it again where the branch
    /// stands, since a class may be asked there.
    pub(crate) fn refined(&mut self, local: Local, value: Value) {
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
        self.log(Event::EndBranches);
    }

    /// Asks what a rule owes of a class: now where the class is known, at
    /// the replay where it waits on an unknown, and when the block ends
    /// where it reads a `type` that lacks constructors.
    pub(crate) fn oblige(&mut self, obligation: Obligation) -> Result<(), Wrong> {
        let place = self.count.place;
        if self.count.declaring {
            self.count.push(Event::Oblige(obligation, place));
            return Ok(());
        }
        match self.judge_whole(obligation) {
            Ok(Some(None)) => Ok(()),
            Ok(Some(Some(kind))) => {
                self.obligation_fault(kind, &obligation);
                Ok(())
            }
            Ok(None) => {
                self.count.owed.push((obligation, place));
                Ok(())
            }
            Err(Refusal::Stuck(_)) => {
                self.count.push(Event::Oblige(obligation, place));
                Ok(())
            }
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    /// What an obligation refuses; none where the answer read a `type`
    /// that lacks constructors, and so is not final.
    pub(crate) fn judge_whole(
        &mut self,
        obligation: Obligation,
    ) -> Rule<Option<Option<FaultKind>>> {
        match self.answered(|check| check.judge(obligation)) {
            Answered::Final(judged) => Ok(Some(judged?)),
            Answered::NotFinal(_) => Ok(None),
        }
    }

    fn judge(&mut self, obligation: Obligation) -> Rule<Option<FaultKind>> {
        Ok(match obligation {
            Obligation::Fits { mark, type_ } => self.class_of(type_)?.refuses(mark),
            Obligation::Unchanged { mark, type_ } => self
                .class_of(type_)?
                .changed_by(mark)
                .then_some(FaultKind::MarkInsideChangesClass),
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
            Obligation::NoOpened { mark, type_ } => (self.holds_opened(type_)?
                && self.held(mark, type_, Held::Linear)? != Held::Ghost)
                .then_some(FaultKind::OpenedPassed),
            Obligation::InProgram { type_ } => (self.class_of(type_)?.in_program
                == crate::rules::class::Answer::No)
                .then_some(FaultKind::ClassDoesNotBelong),
            Obligation::CalledThrough { value } => {
                let forced = self.state.force(&self.work, value)?;
                if let Some(unknown) = self.state.flexible(forced) {
                    return Err(Refusal::Stuck(unknown));
                }
                // A member not decided yet is decided in the rules'
                // run, which states every one: it answers there.
                match self.known(value, &mut Vec::new())? {
                    crate::rules::action::Verdict::Term
                    | crate::rules::action::Verdict::Undecided => None,
                    crate::rules::action::Verdict::NoTerm => Some(FaultKind::CalledThroughNotKnown),
                }
            }
        })
    }

    /// The kind of a function type that states none, of these binders
    /// and this result (`class.rs`, `kind_found`), or the unknown that
    /// stands for it where it is not found yet.
    ///
    /// It is not found yet in two cases, and whoever runs the rules
    /// then makes an unknown for it (`Work::kind_unknown`); the term
    /// holds the unknown, so the kind has one place.
    ///
    /// - A class it reads waits on an unknown: the question is kept for
    ///   the driver (`take_kinds_waiting`), which asks it again when that
    ///   unknown is solved (`kind_asked`).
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
        binders: Vec<(Option<Class>, Value)>,
        result: Value,
    ) -> Rule<Kinded<Unknown>> {
        let (found, unwhole) = self.kind_judged(&binders, result);
        if let (Ok(kind), false) = (&found, unwhole) {
            return Ok(Kinded::Is(*kind));
        }
        let unknown = self.work.kind_unknown();
        self.kind_entry_made(unknown);
        let question = KindQuestion {
            unknown,
            binders,
            result,
            refined: self.refinement(),
        };
        self.kind_kept(question, found, unwhole)?;
        Ok(Kinded::Waits(unknown))
    }

    /// The kind found for binders and a result, each `type` that lacks
    /// constructors at the least class, and whether one was read.
    fn kind_judged(
        &mut self,
        binders: &[(Option<Class>, Value)],
        result: Value,
    ) -> (Rule<Kind>, bool) {
        let least = std::mem::replace(&mut self.class_least, true);
        let found = self.answered(|check| check.kind_found(binders, result));
        self.class_least = least;
        let unwhole = !found.is_final();
        (found.value(), unwhole)
    }

    fn kind_kept(&mut self, question: KindQuestion, found: Rule<Kind>, unwhole: bool) -> Rule<()> {
        match found {
            Err(Refusal::Stuck(on)) => self.kind_waits_on(question, on),
            Err(wrong) => return Err(wrong),
            Ok(kind) if unwhole => {
                self.kind_stands(question.unknown, kind, false);
                self.count.owed_kinds.push(OwedKind {
                    question,
                    now: kind,
                });
            }
            Ok(kind) => self.kind_stands(question.unknown, kind, true),
        }
        Ok(())
    }

    /// Asks a kind again, now that the unknown it waited on is solved,
    /// under the refinement it was asked under.
    ///
    /// # Errors
    ///
    /// What `kind_found` refuses.
    pub fn kind_asked(&mut self, question: KindQuestion) -> Rule<()> {
        self.refined_as(question.refined, |check| {
            let (found, unwhole) = check.kind_judged(&question.binders, question.result);
            check.kind_kept(question, found, unwhole)
        })
    }

    /// The kind of a function or of a function type, as far as it is
    /// found. This is the one read of a kind: every rule that needs one
    /// comes through it (`kind_read`, `kind_of_class`, `kind_waits`).
    fn kind_now(&mut self, closure: ClosureNode) -> Result<Kinding, Wrong> {
        Ok(match self.state.shape(&self.work, closure)?.0 {
            Kinded::Is(kind) => Kinding::Is(kind),
            Kinded::Waits(unknown) => match self.kind_standing(unknown) {
                Some((kind, true)) => Kinding::Is(kind),
                Some((kind, false)) => Kinding::Least(kind, unknown),
                None => Kinding::Waits(unknown),
            },
        })
    }

    /// The kind of a function or of a function type for a rule that
    /// branches on it: the rule waits where the kind does, and where it
    /// is the least so far, which is no answer yet.
    pub(crate) fn kind_read(&mut self, closure: ClosureNode) -> Rule<Kind> {
        match self.kind_now(closure)? {
            Kinding::Is(kind) => Ok(kind),
            Kinding::Least(_, unknown) | Kinding::Waits(unknown) => Err(Refusal::Stuck(unknown)),
        }
    }

    /// The kind of a function type for its class: a class read from a
    /// kind that is the least so far is not final.
    pub(crate) fn kind_of_class(&mut self, closure: ClosureNode) -> Rule<Kind> {
        match self.kind_now(closure)? {
            Kinding::Is(kind) => Ok(kind),
            Kinding::Least(kind, _) => {
                self.walking.unwhole = true;
                Ok(kind)
            }
            Kinding::Waits(unknown) => Err(Refusal::Stuck(unknown)),
        }
    }

    /// The kind a term holds, for a rule that branches on it.
    pub(crate) fn kind_value(&mut self, kind: Kinded<Unknown>) -> Rule<Kind> {
        let unknown = match kind {
            Kinded::Is(kind) => return Ok(kind),
            Kinded::Waits(unknown) => unknown,
        };
        match self.kind_standing(unknown) {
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
    pub fn kind_waits(&mut self, type_: Value) -> Result<Option<Unknown>, Wrong> {
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let closure = self.state.region()[closure];
        Ok(match self.kind_now(closure)? {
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
    pub(crate) fn kind_written(&self, telescope: &Telescope) -> Result<Kinded<Unknown>, Wrong> {
        match telescope.kind() {
            Some(kind) => Ok(Kinded::Is(kind)),
            None => {
                let closure = self.state.region()[telescope.closure()];
                Ok(self.state.shape(&self.work, closure)?.0)
            }
        }
    }

    /// The kind of the function type of a telescope, for a rule that
    /// branches on it.
    ///
    /// # Errors
    ///
    /// The unknown the kind waits on.
    pub fn telescope_kind(&mut self, telescope: &Telescope) -> Rule<Kind> {
        match telescope.kind() {
            Some(kind) => Ok(kind),
            None => {
                let closure = self.state.region()[telescope.closure()];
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
    pub(crate) fn kinds_owed(&mut self) -> Rule<()> {
        let mut owed = std::mem::take(&mut self.count.owed_kinds);
        // What the turns read of classes tells nothing to what is read
        // around them.
        let turns = self.answered(|check| -> Rule<()> {
            // A kind only rises, so each turn but the last raises one.
            for _ in 0..=owed.len() {
                let mut rose = false;
                for kind in &mut owed {
                    let found = check.kind_found(&kind.question.binders, kind.question.result)?;
                    if found != kind.now {
                        kind.now = found;
                        check.kind_stands(kind.question.unknown, found, false);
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
            self.kind_stands(kind.question.unknown, kind.now, true);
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
    pub(crate) fn settle_owed(&mut self) -> Result<Faults<'s>, Wrong> {
        let place = self.count.place;
        for (obligation, at) in std::mem::take(&mut self.count.owed) {
            self.count.place = at;
            match self.judge(obligation) {
                Ok(None) => {}
                Ok(Some(kind)) => self.obligation_fault(kind, &obligation),
                Err(Refusal::Stuck(_)) => self.fault(FaultKind::Waits, None, None),
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            }
        }
        self.count.place = place;
        Ok(std::mem::take(&mut self.count.faults))
    }

    /// Forgets the log of a member that is given up.
    pub(crate) fn discard_count(&mut self) {
        self.count.declaring = false;
        self.count.clear_log();
        self.count.faults.clear();
        self.count.flows.clear();
        self.count.held.clear();
        self.count.whole_around.clear();
        self.count.erased = 0;
        self.count.new_values = 0;
        self.count.sequences_holding = 0;
        self.count.undecided.clear();
        self.count.tracked = 0;
    }

    /// The reasons the replays since the last call found for a member to
    /// be an action, in the order of the log: for the member in work, or
    /// for the member named, whose function stood around the reason
    /// (`member_inside`).
    pub(crate) fn take_reasons(&mut self) -> Vec<(Option<Member>, Reason)> {
        std::mem::take(&mut self.count.reasons)
    }

    /// Walks the body of another member of the block, written inside the
    /// member in work, the driver's `walk`, as `Check::definition_body` walks one:
    /// a function given as a field of a record at the top level, written
    /// as a member of its own. What the function runs is a reason of that
    /// member alone, and what it logged is no part of the part around it,
    /// which is as whole as it was. O(1) beside `walk`.
    pub fn member_inside<D: Driver<'s>, T>(
        driver: &mut D,
        member: Member,
        walk: impl FnOnce(
            &mut D,
            crate::rules::termination::AwaitedBody,
            crate::rules::termination::AwaitedSignature,
        ) -> T,
    ) -> T {
        let check = driver.check();
        let whole = check.given_whole();
        check.count.whole_around.push(whole);
        check.log(Event::Member(member));
        let opened = check.bracket_opens();
        let answer = Self::definition_body(driver, member, walk);
        let check = driver.check();
        if check.bracket_closes(opened) {
            check.log(Event::EndMember);
            if check.count.whole_around.pop() == Some(true) {
                check.count.built_at = Some(check.count.events.len());
            }
        }
        answer
    }
}

/// The value of a definition in work (`Check::definition_begins`): where
/// its constant standing was entered, the calls since, the definition
/// around, and its type.
pub(crate) struct DefinitionBegun {
    entry: Entry,
    mark: Raised,
    around: Option<(usize, u32)>,
    type_: Value,
}

/// Values, each with its type, still to read.
type ValuesTyped = Vec<(Value, Value)>;
