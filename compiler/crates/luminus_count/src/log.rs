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
//! stands (`here.rs`, `Here`). A part a
//! rule looks at, the function of a call, the scrutinee of a `match`, a
//! value opened by a pattern or read by a field, is a subject: its driver
//! asks for a `Subject` before it walks the part, and the rule says what
//! the subject is once it knows. The subjects open in a record are a
//! stack: one is taken only while none asked after it there is open, so
//! its position holds the walk of its part and nothing of another's
//! (`take_subject`); one taken out of its turn is refused in every build.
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
//! (`CountKept::place_early`), and the rule takes it there, with nothing
//! logged between; one taken elsewhere, or given up, is refused
//! (`Wrong::Misplaced`). A part a later rule places
//! (`Check::part_apart`) is never placed early, and no statement inside
//! it is read before it is taken.
//!
//! Time: O(1) for each event logged; a subject taken costs the subjects
//! asked after it and still open; a question of the
//! path costs the uses of its local (`spent`). Space: one event for each
//! part written in a counted position, each use by its local, and each
//! subject open.

use crate::action::ActionForRules;
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::rules_only::ClassForRules;
use luminus_conversion::rules_only::ConstructorsForRules;
use luminus_conversion::rules_only::KindsForRules;
use luminus_conversion::rules_only::TelescopeForRules;
use luminus_terms::Unknown;
use luminus_terms::{Class, Instruction, Kind, Kinded, Member};

use crate::action::{FunctionMark, Ran, Reason};
use crate::evaluate::Kinding;
use crate::here::{Here, Positions, Standing};
use crate::layer::Counting;
use crate::memos::CountMemos;
use crate::value::{Global, Holding, ListItems, Local, Origin, Value};
use luminus_conversion::class::{Answered, Held};
use luminus_conversion::layer::Aside;
use luminus_conversion::telescope::Telescope;
use luminus_structures::Set;
use luminus_work::entries::Leaned;
use luminus_work::entries::Verdict;
use luminus_work::run::FaultKind;
use luminus_work::run::Rule;
use luminus_work::run::Spot;
use luminus_work::run::{KindQuestion, Refusal, Wrong};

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
    /// The unknown a value found stands for, where the fault is about one
    /// (`Obligation::Found`).
    pub found: Option<Unknown>,
}

/// What a value the checker finds stands for in the source: a `_` it
/// wrote, or a binder a call leaves out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FoundFor {
    Hole,
    LeftOut,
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
    /// holds, where a constant a part wrote meets its other paths
    /// (`Computes::Meeting`): it was written on a path the checker does
    /// not decide (LUS2034).
    Path(Value),
    /// An address of the checker's memory (LUS2035).
    Allocated,
    /// A value of a type used once, which a constant would copy wherever
    /// it is read (LUS2018).
    UsedOnce,
}

/// A part a rule is given after its driver walked it. The driver asks for
/// one before it walks the part (`Check::subject`), which alone makes
/// one: its event, the calls raised before it and its attempt. It is not
/// `Copy`: a rule takes it once, and not where the attempt it was asked
/// in was given up (`Attempts`), nor after a subject asked before it was
/// taken (`take_subject`).
#[derive(Debug)]
#[must_use]
pub struct Subject(pub(crate) Option<u32>, pub(crate) Raised, pub(crate) u32);

/// A mark read where it stands inside a type: the term keeps no trace of
/// it, so what the class of the type owes of it is owed only where a
/// rule takes it (`Check::mark_inside`). Whoever reads the marks of a
/// source makes one (`luminus_names`, `marks.rs`), and it is neither
/// `Copy` nor `Clone` and must be used: a reader that forgets it, or
/// drops it with `let _`, does not pass the lints of the checker
/// (`let_underscore_must_use`, `drop_non_drop`).
#[derive(Debug, PartialEq, Eq)]
#[must_use]
pub struct MarkInside(Class);

impl MarkInside {
    /// The mark `class` read where it stands.
    pub fn read(class: Class) -> Self {
        Self(class)
    }

    /// Its class.
    #[must_use]
    pub fn class(&self) -> Class {
        self.0
    }
}

/// How many brackets stood open where one opened (`Driver`). Brackets
/// nest by the scopes of their functions; a checkpoint takes back those
/// opened since it, as the rest of the count, and a bracket whose
/// opening an attempt given up inside it took back is closed by nothing
/// more: the state it would restore is restored.
#[derive(Debug)]
pub struct Opened(u32, luminus_work::kept::Identity);

/// A record opened for a part walked apart, and where its events begin.
#[derive(Debug)]
pub struct Apart {
    record: u32,
    start: u32,
    opened: Opened,
}

/// Where a statement of the sequence in work began: the event that marks
/// it in the log, where something is counted (`Check::statement_depth`),
/// how many erased positions stood around it, and how many locals the
/// region held then. Only `statement_depth` makes one, for one
/// statement: it is not `Copy`, so a driver gives it to the frame of the
/// statement it marks, and copies it only out of that frame
/// (`Check::in_front`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StatementDepth(pub(crate) Option<u32>, u32, crate::value::LocalsMade);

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
/// open (`CountKept::begun`), or a subject, by its event.
#[derive(Clone, Copy, Debug)]
enum BeganBy {
    Began(u32),
    Subject(Option<u32>),
}

impl Began {
    pub fn entry(&self) -> Entry {
        self.0
    }
}

/// What a walk taken up typed that it did not bind (`Check::resumed`):
/// whether it holds a call that is no term, and the members not decided
/// yet it leans on. Only the rules make one, so whoever settles a
/// statement reserved for the walk (`Check::settle_reserved`) settles it
/// by what the walk typed. It is spent once, by a rule: the statement in
/// work holds it (`walk_gives`), the statement reserved for the walk is
/// settled by it (`settle_reserved`), or it stands nowhere, for a reason
/// the rules check (`given_nowhere`). It is neither `Clone` nor dropped
/// unsaid.
#[derive(Debug)]
#[must_use]
pub struct WalkGave {
    verdict: Verdict,
    members: Vec<Leaned>,
    /// The attempt it was made in (`Attempts`).
    attempt: u32,
    /// Whether a call that is no term may stand where the walk stood:
    /// where none may, the rules refused it there (rule 6 of
    /// `language/theory.md`, Rules).
    new_value_stands: bool,
}

impl WalkGave {
    /// What a walk taken up typed, made in the attempt open now.
    fn new(verdict: Verdict, members: Vec<Leaned>, attempt: u32, new_value_stands: bool) -> Self {
        Self {
            verdict,
            members,
            attempt,
            new_value_stands,
        }
    }

    /// Whether it holds a call that is no term.
    #[must_use]
    pub fn verdict(&self) -> Verdict {
        self.verdict
    }

    /// The attempt it was made in (`Attempts`).
    pub fn attempt(&self) -> u32 {
        self.attempt
    }
}

/// What a walk taken up typed in a statement reserved in front, which
/// the sequence of that statement holds where it ends
/// (`Sequence::holds_walk`): made only by the rule that settles the
/// statement (`Check::settle_reserved`).
#[derive(Clone, Debug)]
pub struct WalkHeld {
    verdict: Verdict,
    members: Vec<Leaned>,
}

impl WalkHeld {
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
}

/// Why what a walk taken up typed stands nowhere (`Check::given_nowhere`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Nowhere {
    /// It holds no call that is no term and leans on nothing, or none
    /// may stand where the walk stood, where the rules refused it in
    /// place: there is nothing to hold. The rules refuse it otherwise.
    Term,
    /// The walk ended in a jump, a call of a loop, whose value is the
    /// loop's and is held where the loop gives it.
    Jump,
}

/// What a sequence holds of the calls bound in front of its statements:
/// one verdict joined over them, and the members not decided yet it
/// leans on.
#[derive(Clone, Debug)]
pub struct Holds {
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

/// Where what a sequence holds stood (`Holds::mark`), moved into the
/// one `back` that comes back to it.
#[derive(Debug)]
#[must_use]
pub struct HoldsMark {
    verdict: Verdict,
    members: usize,
}

impl Holds {
    /// Where it stands, to come back to (`back`). O(1).
    pub fn mark(&self) -> HoldsMark {
        HoldsMark {
            verdict: self.verdict,
            members: self.members.len(),
        }
    }

    /// Back to a mark of its own: what was joined since is dropped.
    pub fn back(&mut self, mark: HoldsMark) {
        self.verdict = mark.verdict;
        self.members.truncate(mark.members);
    }

    /// Joins what one more part bound in front holds.
    pub fn join(&mut self, verdict: Verdict, members: &[Leaned]) {
        self.verdict = self.verdict.max(verdict);
        if verdict == Verdict::Undecided {
            self.members.extend_from_slice(members);
        }
    }
}

/// How many calls that are no term were typed and are not bound yet, and
/// how many members not decided yet the calls typed lean on: a mark to
/// compare with later, made only by the rules (`Check::raised`), with
/// the attempt it was made in. No driver holds one: the rules read the
/// mark a `Began`, a subject or a rule of their own made where the part
/// began, so none is made later than the part, and one made in an
/// attempt given up, whose counts name calls taken back, is refused
/// (`alive`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Raised {
    new: u32,
    undecided: u32,
    attempt: u32,
    /// The captures noted before the mark: those after it were noted by
    /// what was walked since (`capture_narrowed`).
    captures: u32,
}

impl Raised {
    /// How many calls that are no term were typed, and how many members
    /// not decided yet they leaned on, where the mark was made.
    #[must_use]
    pub fn counts(self) -> (u32, u32) {
        (self.new, self.undecided)
    }

    /// The attempt it was made in (`Attempts`).
    #[must_use]
    pub fn attempt(self) -> u32 {
        self.attempt
    }
}

/// Where a part is walked: where nothing is counted, or in the counted
/// position of that serial. A rule takes a part only in the position it
/// entered for it (`typed.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Position {
    Erased,
    Counted(u32),
}

/// Whether a subject taken apart is the value in a cell read for its
/// tag (`Primitive::Tag`). The term of the subject says it, and this is
/// made only from that term (`InCell::of`): no rule states it, so a
/// `match` and a statement that takes a value apart cannot say it
/// differently of one scrutinee.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InCell(bool);

impl InCell {
    /// Of the form of the term of the subject. O(1).
    #[must_use]
    pub fn of<U>(form: luminus_terms::Form<'_, U>) -> Self {
        Self(matches!(
            form.primitive(),
            Some((_, luminus_terms::Primitive::Tag { .. }))
        ))
    }

    /// Whether the subject is read in its cell.
    #[must_use]
    pub(crate) fn reads(self) -> bool {
        self.0
    }
}

/// What a subject is, once its rule knows.
#[derive(Clone, Copy, Debug)]
pub enum SubjectKind {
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
        environment: Option<crate::value::Environment>,
        /// Whether the subject is the value in a cell read for its tag
        /// (`tags.rs`): erased, and its tag is in the cell.
        in_cell: InCell,
    },
    /// A record a pattern opens.
    Opened { type_: Value },
    /// A value given to a binder of a type found from the value.
    Held { type_: Value, mark: Option<Class> },
    /// The value of a definition at the top level whose type was found
    /// from it, which the checker computes where it is of class `free`;
    /// or, where `content`, the content a cell of static memory starts
    /// with, of the type it holds, judged by its form alone
    /// (`Computes::Content`).
    Computed {
        type_: Value,
        value: Option<Value>,
        content: bool,
    },
}

/// What a rule owes of a class, asked again at the replay where it waits.
/// Where what a reading owes of classes stood: the faults logged, the
/// events and the obligations owed to the end of the block, by their
/// counts (`Counting::owing_now`).
#[derive(Clone, Copy, Debug)]
pub struct Owing {
    faults: usize,
    events: usize,
    owed: usize,
}

#[derive(Clone, Copy, Debug)]
pub enum Obligation {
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
    /// `kind` is the kind of the function type, which may wait on the
    /// classes of its parts: what it owes is judged once it is known.
    Unchosen {
        kind: Kinded<Unknown>,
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
    /// A constant, a key or a binder of a function the checker runs, is
    /// of no type known to be used once: it is copied wherever it is
    /// read.
    Copied {
        type_: Value,
    },
    /// `constant e` written where a value is, as no head of the type of
    /// a binder or of a result, computes `e`: `e` is no type, since
    /// `constant T` with `T` a type stands only at such a head
    /// (`language/values.md`, Constants and keys, Grammar). `type_` is
    /// the type of `e`, which may be known only later in its statement:
    /// the answer only refuses, and nothing written waits on it.
    Computed {
        type_: Value,
    },
    /// A binder that writes a default, of a function type that is not
    /// erased, does not run, and where it gives one is no token. `kind`
    /// is the kind of the function type, which may wait on the classes
    /// of its parts: what it owes is judged once it is known.
    Defaulted {
        kind: Kinded<Unknown>,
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
    /// A value the checker found, for a `_` or a binder left out, stands
    /// where the program asks a value: refused where a value given there
    /// is in the program (`language/syntax.md`, Application, What is left
    /// out, Holes). `type_` is the type of the value found.
    Found {
        standing: Standing,
        type_: Value,
        found: FoundFor,
        unknown: Unknown,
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
    pub(crate) fn type_(&self) -> Option<Value> {
        match *self {
            Self::Fits { type_, .. }
            | Self::Unchanged { type_, .. }
            | Self::Belongs { type_, .. }
            | Self::Unchosen { type_, .. }
            | Self::NoOpened { type_, .. }
            | Self::InProgram { type_ }
            | Self::NotCounted { type_ }
            | Self::Copied { type_ }
            | Self::Computed { type_ }
            | Self::Defaulted { type_, .. }
            | Self::DefaultedField { type_, .. }
            | Self::Found { type_, .. } => Some(type_),
            Self::CalledThrough { .. } => None,
        }
    }
}

/// What a call is to an atomic region, where it is more than a call
/// that runs (`language/concurrency.md`, Invariants).
#[derive(Clone, Copy, Debug)]
pub enum Instructed {
    /// A machine operation on values, which its declaration states
    /// (`Declaration::External`, `on_values`).
    OnValues,
    /// What a role states the callee is (`Known::Instruction`), with
    /// the address a sequential instruction is given.
    Named(Instruction, Option<Value>),
}

/// What a part is given to, which says how the value it is a part of
/// holds it. It is asked, never matched: each question of it is a
/// method below, so how a part is held is decided here and nowhere
/// else, for the walk that logs and the replay alike.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Given(GivenTo);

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
    pub const fn binder() -> Self {
        Self(GivenTo::Binder)
    }

    /// A binder of a tracked function, held as the field of a value held
    /// `tracked` (`language/theory.md`, Three kinds of function): a
    /// `free` one at `ghost`, so its argument is erased from any caller,
    /// and a `linear` one `tracked`.
    pub const fn tracked_binder() -> Self {
        Self(GivenTo::TrackedBinder)
    }

    /// A binder of a constructor or of a former: building a value runs
    /// nothing, and the name of a definition given there is held, not
    /// mentioned where it runs.
    pub const fn built() -> Self {
        Self(GivenTo::Built)
    }

    /// A field of a tuple, which counts once where the tuple is a result.
    pub const fn field() -> Self {
        Self(GivenTo::Field)
    }

    /// A name of a sequence, or of a definition. The value of a name
    /// written `ghost` is erased. Where the name is held `ghost` by the
    /// class of its type alone, nothing is counted of the value that
    /// flows into it, and a call there still runs, as a `match` there
    /// on a value in the program does (`language/theory.md`, Counting).
    pub const fn name() -> Self {
        Self(GivenTo::Name)
    }

    /// Whether the part is one a value is built of: a binder of a
    /// constructor or of a former, or a field of a tuple.
    pub fn builds(self) -> bool {
        matches!(self.0, GivenTo::Built | GivenTo::Field)
    }

    /// Whether the part is an argument of a callee: a binder of a
    /// function that is not tracked.
    pub fn is_argument(self) -> bool {
        self.0 == GivenTo::Binder
    }

    /// Whether the part is a field of a tuple.
    pub(crate) fn is_tuple_field(self) -> bool {
        self.0 == GivenTo::Field
    }

    /// How the value the part is a part of holds it: a part a value is
    /// built of, or a field of a tuple, is held inside the value it
    /// builds, as `enclosing` says that is held: at `ghost` where it is
    /// not held, `tracked` where it is held so; any other part is held
    /// alone. In a tracked function every part but an argument of a
    /// callee is held as the field of a value held `tracked`, and so is
    /// an argument of a tracked callee.
    pub(crate) fn held_inside(self, in_tracked_function: bool, enclosing: Held) -> Held {
        if self.builds() && enclosing == Held::Ghost {
            return Held::Ghost;
        }
        let tracked = self.0 == GivenTo::TrackedBinder
            || (in_tracked_function && self.0 != GivenTo::Binder)
            || (self.builds() && enclosing == Held::Tracked);
        match tracked {
            true => Held::Tracked,
            false => Held::Linear,
        }
    }

    /// Whether a part held `ghost` here is erased: nothing of it is
    /// counted. Not where it is given to a name not written `ghost`, held
    /// so by the class of its type alone: it stands where it is not
    /// held, and a call there still runs.
    fn erases_ghost(self, mark: Option<Class>) -> bool {
        self.0 != GivenTo::Name || mark == Some(Class::Ghost)
    }
}

/// Which parts the checker computes of a constant standing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Computes {
    /// Whatever its class: a key, a constant, the value of a call of a
    /// function the checker runs where it leaves the checker's memory.
    Always,
    /// Whatever its class, a constant a part wrote, where the paths of
    /// the part meet: a `match` on its spine whose subject the checker
    /// does not compute is the path it was written on, which the checker
    /// does not decide (`language/values.md`, Constants that change).
    Meeting,
    /// Whatever its class, up to the variables of the program it
    /// mentions, which are erased in it: the argument of a `Type` binder
    /// or of a binder of a family of types (`language/values.md`, Keys).
    UpToVariables,
    /// Where its type is of class `free`: the value of a definition at
    /// the top level (`language/syntax.md`, Definitions), while its class
    /// is not known.
    WhereFree,
    /// Never: the value of a definition at the top level whose type is
    /// `ghost`, a proof or a function of specification, is erased.
    Never,
    /// The content a cell of static memory starts with, whatever its
    /// class (`language/values.md`, `memory.static`): judged by its form
    /// alone, since the cell holds it once and nothing copies it.
    Content,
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
        /// The refinement in force where the local was bound: whether
        /// its binding ended the path is read under it (`paths.rs`,
        /// `binding_ends`).
        refined: Option<crate::value::Refinement>,
        /// Whether the checker computes what stands where the local was
        /// bound, which then counts nothing (`paths.rs`, `held_bound`).
        computed: bool,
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
        arguments: crate::value::Arguments,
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
    /// A look (`looks.rs`): the tokens of `CountKept::looked` from `start` to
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
    /// to the end of the branch (`luminus_values`, `readings.rs`, Refinements).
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
// tidy(constant): a mark: no event, at the end or the start of a record of the log
pub(crate) const NONE: u32 = u32::MAX;

/// A run of events the replay reads in order (`CountKept::records`): its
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
    where_asked: bool,
    /// Whether nothing is counted where it was opened.
    erased: bool,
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

impl Entry {
    /// The event the part entered at, where something is counted there.
    #[must_use]
    pub fn event(self) -> Option<u32> {
        self.0
    }
}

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
    pub const NOTHING: Self = Self {
        record: 0,
        start: 0,
        end: 0,
    };

    /// Whether the walk logged nothing: one walked where nothing is
    /// counted.
    pub fn is_empty(self) -> bool {
        self.start == self.end
    }
}

/// What a `WalkGave` offers the layers above the count and no one else:
/// the rule that settles a statement reserved for the walk spends it.
pub trait WalkGaveForRules {
    /// What the sequence of a statement reserved for the walk holds of it
    /// (`Check::settle_reserved`), which spends it.
    fn held(self) -> WalkHeld;
}

impl WalkGaveForRules for WalkGave {
    fn held(self) -> WalkHeld {
        WalkHeld {
            verdict: self.verdict,
            members: self.members,
        }
    }
}

/// What a `Began` offers the layers above the count and no one else.
pub trait BeganForRules {
    /// The calls that are no term typed before the part was walked: the
    /// mark the rules read what was typed since by
    /// (`Check::front_needed`, `stands_leaning`, `bind_in_front`).
    fn raised(&self) -> Raised;
}

impl BeganForRules for Began {
    fn raised(&self) -> Raised {
        self.1
    }
}

/// What a subject offers the layers above the count and no one else: a
/// driver hands it to a rule whole.
pub trait SubjectForRules {
    /// Its event in the log, where something was counted where it was
    /// asked.
    fn event(&self) -> Option<u32>;
    /// The calls raised before it was asked.
    fn raised(&self) -> Raised;
    /// The attempt it was asked in (`Attempts`).
    fn attempt(&self) -> u32;
}

impl SubjectForRules for Subject {
    fn event(&self) -> Option<u32> {
        self.0
    }
    fn raised(&self) -> Raised {
        self.1
    }
    fn attempt(&self) -> u32 {
        self.2
    }
}

/// The log of the count of one member, as the rules write it.
pub struct CountKept {
    events: Vec<Event>,
    /// The stamp of each event, and the last stamp given: a stamp is
    /// given once, so the events whose stamps are at most one a reader
    /// kept are the part of the log it read that is still there, whatever
    /// a checkpoint took back since (`logged.rs`).
    stamps: Vec<u32>,
    stamped: u32,
    /// The positions entered around what is typed now (`here.rs`).
    positions: Positions,
    /// Where the walk stands, which a fault the walk logs blames
    /// (`fault`): the replay blames its own (`replay.rs`, `Replay::blamed`).
    place: Spot,
    /// What the walk and the replay refuse (`faults.rs`).
    faults: crate::faults::Faults,
    /// Each statement bound in front in work, innermost last
    /// (`Check::in_front`): the event its statement began at, and its own
    /// `Event::Front`. The positions entered between the two are set
    /// aside while it is written.
    fronts: Vec<(u32, u32)>,
    /// How many brackets of a driver are open (`Driver`).
    brackets: u32,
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
    // tidy(table): no answer: the results of functions that are the value of a definition, by the
    // serial of their flow, as the count logged them
    held: Set<u32>,
    /// How many calls that are no term were typed and are not bound.
    new_values: u32,
    /// How many sequences hold calls bound in front of their statements
    /// and have not ended: a statement ends only where none does, so
    /// what a sequence holds is given where it ends (`sequence_ends`).
    sequences_holding: u32,
    /// The members not decided yet that the calls typed and not bound
    /// lean on.
    undecided: Vec<Leaned>,
    /// The members not decided yet that a call or a mention leaned on,
    /// for the events and the functions that name a range of them.
    leans: Vec<Leaned>,
    /// The tokens each look takes, as the call gave them, for the events
    /// that name a range of them (`Event::Look`): the replay reads each
    /// once every unknown of its statement is solved.
    looked: Vec<Value>,
    /// How many reasons that hold whatever is decided were logged.
    acted: u32,
    /// Where the function in work, or the one around the join points in
    /// work, is the body of `main`: the first thread its `Mask` names,
    /// where it has one. Its exits may leave what `main` may leave
    /// (`luminus_typing`, `main_type.rs`, `left_in_main`).
    main: Option<Option<Global>>,

    /// Where the log stood when a part given to a constructor or to a
    /// tuple started.
    built_at: Option<usize>,
    /// For each member written inside the part in work (`member_inside`),
    /// whether the part was whole where it began.
    whole_around: Vec<bool>,
    /// Whether declarations are in work that are not whole: the class of
    /// a `type` is not known before its last constructor, so what is owed
    /// of a class is asked at the replay.
    declaring: bool,
    /// The function types whose kind was found while a `type` they read
    /// lacked constructors, each with the kind it was written with. They
    /// outlive the statement: the block asks them again when it ends.
    owed_kinds: Vec<OwedKind>,
    /// The kinds a rule branched on that were the least so far.
    /// What a rule owes of a class that read a `type` that lacked
    /// constructors, asked again when the block ends.
    owed: Vec<(Obligation, Spot)>,
    /// For each event, the next of its record, the one before it there
    /// (`NONE` for the first), and its record. The events are numbered
    /// in the order they were logged; a record is in the order the
    /// replay reads it.
    next: Vec<u32>,
    before: Vec<u32>,
    owner: Vec<u32>,
    /// The search's index of the log (`paths/index.rs`), which it reads
    /// against the stamps and so cuts with the log itself.
    paths: crate::paths::index::Index,
    /// The records of the log: the first is that of the member, and each
    /// other that of a part walked apart or later, which a `Part` event
    /// places.
    records: Vec<Record>,
    /// The records being written, innermost last: an event goes to the
    /// last, or to the member's where none is.
    writing: Vec<u32>,
    /// Each record placed nowhere (`placed_nowhere`), in the order they
    /// were, for an attempt given up to say them open again.
    nowhere: Vec<u32>,
    /// Each record whose walk ended, in the order they did, for an
    /// attempt given up to open again a walk taken up inside it.
    closed: Vec<u32>,
    /// Whether the driver gave a rule what stands in another place: a
    /// record the engine placed before it was taken, taken elsewhere or
    /// given up, or a subject taken out of its turn (`take_subject`). The
    /// replay refuses it (`Wrong::Misplaced`).
    misplaced: bool,
    /// Whether a statement was written in front of one where something
    /// is counted from where nothing is (`front_begins`): its term stands
    /// in the sequence, where it runs, and its events nowhere, so the
    /// replay refuses it (`Wrong::Misplaced`).
    front_out_of_place: bool,
    /// How many walks taken up gave what no rule was told yet
    /// (`walk_gave`): each is spent by `walk_gives`, `settle_reserved` or
    /// `given_nowhere`, and a statement that ends with one unspent is
    /// refused at the replay (`Wrong::Misplaced`).
    walks_unsaid: u32,
    /// Each record placed early whose part was then taken, in the order
    /// they were, for an attempt given up to say them placed early again.
    taken_early: Vec<u32>,
    /// What the replays of the member leave (`replay.rs`).
    replayed: crate::replay::Replayed,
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
    begun: Vec<(u32, u32)>,
    /// The subjects asked where something is counted and not taken yet,
    /// innermost last, by their events: one is taken only while no
    /// subject asked after it in its record is open (`take_subject`).
    subjects: Vec<u32>,
    /// What the lambdas of the member captured, judged when it is whole
    /// (`replay/captured.rs`).
    captures: Vec<Capture>,
    /// Where the count stood at each entry made under a lambda and in no
    /// type, in the order made: its solution is read there for what it
    /// captures (`Check::entry_stood`).
    entries_stood: Vec<(Unknown, CountStood)>,
    /// Where a mention of the static cell stood at the value of a
    /// definition, by the number of events logged before it
    /// (`static_mentioned`): only the value of such a definition is read
    /// for the cell where it ends (`static_at_value_since`).
    statics_at_value: Vec<u32>,
    /// What the count keeps of the bodies it read (`memos.rs`).
    memos: CountMemos,
    /// Where what stands is refused where a member not decided yet, or a
    /// statement reserved in front, turns out an action: a call of it
    /// where nothing runs, in the order the rules told it (`lean`).
    leans_at: Vec<(Leaned, Spot)>,
    /// Whether a bracket closed on this check that opened on another
    /// (`bracket_closes`), or a statement was started inside a bracket
    /// (`statement_starts`): it ends no statement and is admitted nowhere.
    replaced: bool,
}

/// A lambda begun: how many locals the region held where it began, so
/// that a local made before is one it captures, its kind, the type of its
/// body once the rule has it, the type position around it, which its
/// body stands outside of, the lambda around it, and how many are open
/// inside it, itself among them.
#[derive(Clone, Copy, Debug)]
struct Lambda {
    locals: crate::value::LocalsMade,
    kind: Kinded<Unknown>,
    result: Option<Value>,
    types: crate::here::LambdaTypes,
    around: Option<u32>,
    open: u32,
}

/// A mention, inside a lambda, of a local bound outside it, in no type
/// position (`language/syntax.md`, What no lambda captures): the
/// environment it stands in, whose facts answer for a part its type
/// leaves open, the refinement in force there, under which it is judged,
/// and the kind and the result of the innermost lambda it crosses.
#[derive(Clone, Debug)]
pub struct Capture {
    pub(crate) local: Local,
    /// The fields from the local to what is captured, none for the local
    /// whole (`language/syntax.md`, What no lambda captures: a capture is
    /// a path). Its type is read off the local's where it is judged.
    pub(crate) path: Vec<u32>,
    pub(crate) place: Spot,
    pub(crate) environment: crate::value::Environment,
    pub(crate) refinement: Option<crate::value::Refinement>,
    pub(crate) kind: Kinded<Unknown>,
    pub(crate) result: Option<Value>,
}

/// How much the log holds: its events, the lambdas begun and the
/// captures noted. A walk after which it is as it was logged nothing a
/// reader of the log reads: in an erased position, where no use is
/// counted, a capture and the tokens of a tracked function's body are
/// still logged (`captured`, `function_begins`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoggedSoFar {
    events: usize,
    lambdas: usize,
    captures: usize,
}

/// What `CountKept::mark_log` keeps of the log, to come back to.
pub(crate) struct CountMark {
    events: usize,
    records: usize,
    nowhere: usize,
    closed: usize,
    misplaced: bool,
    front_out_of_place: bool,
    walks_unsaid: u32,
    taken_early: usize,
    writing: Vec<u32>,
    positions: Positions,
    place: Spot,
    faults: crate::faults::FaultsMark,
    fronts: Vec<(u32, u32)>,
    brackets: u32,
    definition: Option<(usize, u32)>,
    branch_fields: (u32, u32),
    // tidy(table): no answer: `held` of the count as it stood at the mark, to come back to
    held: Set<u32>,
    new_values: u32,
    sequences_holding: u32,
    undecided: Vec<Leaned>,
    leans: usize,
    looked: usize,
    acted: u32,
    main: Option<Option<Global>>,
    built_at: Option<usize>,
    whole_around: Vec<bool>,
    replayed: crate::replay::ReplayedMark,
    declaring: bool,
    owed_kinds: usize,
    owed: usize,
    lambdas: usize,
    lambda: Option<u32>,
    begun: Vec<(u32, u32)>,
    subjects: Vec<u32>,
    statics_at_value: usize,
    /// The result of each lambda open, which the rule of one gives
    /// inside an attempt (`lambda_result`).
    results: Vec<(u32, Option<Value>)>,
    captures: usize,
    entries_stood: usize,
}

/// A function type that states no kind, read while a `type` of the block
/// was not whole: the mark and the type of each binder, the result, the
/// kind it was written with and where it stands.
#[derive(Clone, Debug)]
struct OwedKind {
    question: KindQuestion,
    /// The kind found so far: the least, and then what each turn of
    /// `kinds_owed` raised it to.
    now: Kind,
}

/// What the count keeps lends its parts and its log to the modules
/// that read them: a read of the log is a slice, and every write is a
/// method of the part it writes. O(1) each.
impl CountKept {
    /// The events of the log, numbered in the order logged.
    pub(crate) fn events(&self) -> &[Event] {
        &self.events
    }

    /// The events of the log, taken for the replay to read while it
    /// writes the rest of what the count keeps; given back after
    /// (`restore_events`), the replay logging none.
    pub(crate) fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }

    /// Gives back the events the replay took.
    pub(crate) fn restore_events(&mut self, events: Vec<Event>) {
        self.events = events;
    }

    /// The stamp of each event.
    pub(crate) fn stamps(&self) -> &[u32] {
        &self.stamps
    }

    /// For each event, the next of its record.
    pub(crate) fn next(&self) -> &[u32] {
        &self.next
    }

    /// For each event, its record.
    pub(crate) fn owner(&self) -> &[u32] {
        &self.owner
    }

    /// The records of the log, the member's first.
    pub(crate) fn records(&self) -> &[Record] {
        &self.records
    }

    /// The records being written, innermost last.
    pub(crate) fn writing(&self) -> &[u32] {
        &self.writing
    }

    /// The members not decided yet that a call or a mention leaned on.
    pub(crate) fn leans(&self) -> &[Leaned] {
        &self.leans
    }

    /// The tokens each look takes.
    pub(crate) fn looked(&self) -> &[Value] {
        &self.looked
    }

    /// Whether the driver gave a rule what stands in another place, or a
    /// walk taken up gave what no rule was told: the replay refuses it.
    pub(crate) fn misplaced(&self) -> bool {
        self.misplaced || self.walks_unsaid > 0
    }

    /// Whether a statement was written in front of one where something
    /// is counted from where nothing is.
    pub(crate) fn front_out_of_place(&self) -> bool {
        self.front_out_of_place
    }

    /// What the lambdas of the member captured, taken to judge.
    pub(crate) fn take_captures(&mut self) -> Vec<Capture> {
        std::mem::take(&mut self.captures)
    }

    /// Owes an obligation of a class asked again when the block ends.
    pub(crate) fn owe(&mut self, obligation: Obligation, place: Spot) {
        self.owed.push((obligation, place));
    }

    /// What the walk and the replay refuse (`faults.rs`).
    pub(crate) fn faults(&self) -> &crate::faults::Faults {
        &self.faults
    }

    /// What the walk and the replay refuse, to say a fault.
    pub(crate) fn faults_mut(&mut self) -> &mut crate::faults::Faults {
        &mut self.faults
    }

    /// What the replays of the member leave (`replay.rs`).
    pub(crate) fn replayed_mut(&mut self) -> &mut crate::replay::Replayed {
        &mut self.replayed
    }

    /// The search's index of the log (`paths/index.rs`).
    pub(crate) fn index(&self) -> &crate::paths::index::Index {
        &self.paths
    }

    /// The search's index of the log, to read the log into it.
    pub(crate) fn index_mut(&mut self) -> &mut crate::paths::index::Index {
        &mut self.paths
    }

    /// What the count keeps of the bodies it read (`memos.rs`).
    pub(crate) fn memos(&self) -> &CountMemos {
        &self.memos
    }

    /// What the count keeps of the bodies it read, to keep more.
    pub(crate) fn memos_mut(&mut self) -> &mut CountMemos {
        &mut self.memos
    }
}

impl Default for CountKept {
    fn default() -> Self {
        Self::new()
    }
}

impl CountKept {
    /// The innermost lambda open around what is typed now. O(1).
    fn innermost_lambda(&self) -> Option<Lambda> {
        self.lambda
            .and_then(|number| self.lambdas.get(number as usize))
            .copied()
    }

    /// What the count keeps at the start of a check: nothing logged.
    #[must_use]
    pub fn new() -> Self {
        Self {
            events: Vec::new(),
            stamps: Vec::new(),
            stamped: 0,
            positions: Positions::default(),
            place: Spot::default(),
            faults: crate::faults::Faults::default(),
            fronts: Vec::new(),
            brackets: 0,
            definition: None,
            branch_fields: (0, 0),
            held: Set::default(),
            new_values: 0,
            sequences_holding: 0,
            undecided: Vec::new(),
            leans: Vec::new(),
            looked: Vec::new(),
            acted: 0,
            main: None,
            built_at: None,
            whole_around: Vec::new(),
            declaring: false,
            owed_kinds: Vec::new(),
            owed: Vec::new(),
            next: Vec::new(),
            before: Vec::new(),
            owner: Vec::new(),
            paths: crate::paths::index::Index::default(),
            records: vec![Record::MEMBER],
            writing: Vec::new(),
            nowhere: Vec::new(),
            closed: Vec::new(),
            misplaced: false,
            front_out_of_place: false,
            walks_unsaid: 0,
            taken_early: Vec::new(),
            replayed: crate::replay::Replayed::default(),
            lambdas: Vec::new(),
            entries_stood: Vec::new(),
            lambda: None,
            begans: 0,
            begun: Vec::new(),
            subjects: Vec::new(),
            captures: Vec::new(),
            statics_at_value: Vec::new(),
            memos: CountMemos::new(),
            leans_at: Vec::new(),
            replaced: false,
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
        let erased = !self.positions.counted();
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
    /// and one taken elsewhere is refused (`misplaced`).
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
        self.statics_at_value.clear();
        self.stamps.clear();
        self.next.clear();
        self.before.clear();
        self.owner.clear();
        self.records.clear();
        self.records.push(Record::MEMBER);
        self.writing.clear();
        self.nowhere.clear();
        self.closed.clear();
        self.misplaced = false;
        self.front_out_of_place = false;
        self.walks_unsaid = 0;
        self.subjects.clear();
        self.taken_early.clear();
        self.replayed.forget_engine();
    }

    /// Forgets what the walk kept beside the log, for the replay: the
    /// log is read once, and the positions, the uses and the calls not
    /// bound are the walk's.
    pub(crate) fn restart(&mut self) {
        self.positions.restart();
        self.new_values = 0;
        self.undecided.clear();
        self.lambdas.clear();
        self.lambda = None;
        self.begun.clear();
        self.entries_stood.clear();
    }

    /// The state of the count to come back to (`Typing::mark_whole`):
    /// what grows with the member by its length, and what nests by a
    /// copy, which is as deep as the walk.
    fn mark_log(&mut self) -> CountMark
    where
        Spot: Copy,
    {
        let Self {
            events,
            positions,
            place,
            faults,
            fronts,
            brackets,
            definition,
            branch_fields,
            held,
            new_values,
            sequences_holding,
            undecided,
            leans,
            looked,
            acted,
            main,
            built_at,
            whole_around,
            declaring,
            owed_kinds,
            owed,
            stamps: _,
            // Never taken back, so a stamp names one event.
            stamped: _,
            next: _,
            before: _,
            owner: _,
            // Read against the stamps, it takes back what a cut took itself.
            paths: _,
            records,
            writing,
            nowhere,
            closed,
            misplaced,
            front_out_of_place,
            walks_unsaid,
            taken_early,
            replayed,
            lambdas,
            lambda,
            // A number is never made again.
            begans: _,
            // Marked beside the log (`CountKeptMark`).
            memos: _,
            leans_at: _,
            replaced: _,
            begun,
            subjects,
            captures,
            entries_stood,
            statics_at_value,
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
            misplaced: *misplaced,
            front_out_of_place: *front_out_of_place,
            walks_unsaid: *walks_unsaid,
            taken_early: taken_early.len(),
            writing: writing.clone(),
            positions: positions.clone(),
            place: *place,
            faults: luminus_structures::Part::mark(faults),
            fronts: fronts.clone(),
            brackets: *brackets,
            definition: *definition,
            branch_fields: *branch_fields,
            held: held.clone(),
            new_values: *new_values,
            sequences_holding: *sequences_holding,
            undecided: undecided.clone(),
            leans: leans.len(),
            looked: looked.len(),
            acted: *acted,
            main: *main,
            built_at: *built_at,
            whole_around: whole_around.clone(),
            replayed: luminus_structures::Part::mark(replayed),
            declaring: *declaring,
            owed_kinds: owed_kinds.len(),
            owed: owed.len(),
            lambdas: lambdas.len(),
            lambda: *lambda,
            begun: begun.clone(),
            subjects: subjects.clone(),
            statics_at_value: statics_at_value.len(),
            results,
            captures: captures.len(),
            entries_stood: entries_stood.len(),
        }
    }

    /// Comes back to a mark: O(the events logged since, and the depth
    /// of the walk), whatever ended the walk since, a refusal included,
    /// which leaves what was open as it stood.
    fn back_log(&mut self, mark: CountMark) {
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
        self.misplaced = mark.misplaced;
        self.front_out_of_place = mark.front_out_of_place;
        self.walks_unsaid = mark.walks_unsaid;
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
            misplaced: _,
            front_out_of_place: _,
            walks_unsaid: _,
            taken_early: _,
            writing: _,
            positions,
            place,
            faults,
            fronts,
            brackets,
            definition,
            branch_fields,
            held,
            new_values,
            sequences_holding,
            undecided,
            leans,
            looked,
            acted,
            main,
            built_at,
            whole_around,
            declaring,
            owed_kinds,
            owed,
            replayed,
            lambdas,
            lambda,
            begun,
            subjects,
            statics_at_value,
            results,
            // Taken back first, above.
            captures: _,
            entries_stood,
        } = mark;
        self.entries_stood.truncate(entries_stood);
        self.statics_at_value.truncate(statics_at_value);
        self.events.truncate(events);
        self.positions = positions;
        self.place = place;
        luminus_structures::Part::back(&mut self.faults, faults);
        self.fronts = fronts;
        self.brackets = brackets;
        self.definition = definition;
        self.branch_fields = branch_fields;
        self.held = held;
        self.new_values = new_values;
        self.sequences_holding = sequences_holding;
        self.undecided = undecided;
        self.leans.truncate(leans);
        self.looked.truncate(looked);
        self.acted = acted;
        self.main = main;
        self.built_at = built_at;
        self.whole_around = whole_around;
        self.declaring = declaring;
        self.owed_kinds.truncate(owed_kinds);
        self.owed.truncate(owed);
        luminus_structures::Part::back(&mut self.replayed, replayed);
        self.lambdas.truncate(lambdas);
        for (number, result) in results {
            if let Some(open) = self.lambdas.get_mut(number as usize) {
                open.result = result;
            }
        }
        self.lambda = lambda;
        self.begun = begun;
        self.subjects = subjects;
    }
}
luminus_structures::field_setting!(
    /// Where the count stands in the source, for the extent of a walk
    /// (`luminus_structures`, `setting.rs`).
    CountPlace(Spot) for [] CountKept,
    |count| &mut count.place
);

impl CountKept {
    /// Notes that what stands at a spot is refused where what it leaned
    /// on turns out an action: a call of it where nothing runs.
    pub(crate) fn lean(&mut self, leaned: Leaned, spot: Spot) {
        self.leans_at.push((leaned, spot));
    }

    /// The spots noted since this was last asked, each with what it
    /// leaned on, in the order they were noted (`lean`): the end of the
    /// block judges each (`Check::block_ends`).
    pub fn take_leans(&mut self) -> Vec<(Leaned, Spot)> {
        std::mem::take(&mut self.leans_at)
    }

    /// Runs `log` with the count standing at `place`, as where a part
    /// taken earlier stood. O(1) beside `log`.
    pub fn logged_at<T>(&mut self, place: Spot, log: impl FnOnce(&mut Self) -> T) -> T {
        luminus_structures::setting::with(self, CountPlace(place), log)
    }

    /// Whether the walk stands inside the record of a statement that
    /// declares types, which are not whole until it ends. O(1).
    pub fn declares(&mut self, declaring: bool) {
        self.declaring = declaring;
    }

    /// A sequence that holds what may not end begins or ends. O(1).
    pub fn sequence_holds(&mut self, begins: bool) {
        match begins {
            true => self.sequences_holding += 1,
            false => self.sequences_holding -= 1,
        }
    }

    /// A term written back is read, or its reading ended: nothing in it
    /// is counted. O(1).
    pub fn reading_back(&mut self, begins: bool) {
        self.positions.reading_back(begins);
    }

    /// The copies the replays of the block demanded since they were last
    /// taken, each with the member whose body demanded it and the place
    /// of its call. O(1).
    pub fn take_demanded(&mut self) -> Vec<crate::replay::compiled::Demanded> {
        self.replayed.take_demanded()
    }

    /// The parts begun in the statement in work are forgotten, as a
    /// statement starts. O(the parts).
    pub fn forget_begun(&mut self) {
        self.begun.clear();
    }

    /// Says that a bracket closed on this check that opened on another,
    /// or a statement was started inside a bracket: it ends no statement
    /// and is admitted nowhere. O(1).
    pub fn mark_replaced(&mut self) {
        self.replaced = true;
    }

    /// The value of a definition at the top level begins: where a
    /// function may have keys. What it answers is given back to
    /// `definition_value_ends`. O(1).
    pub fn definition_value_begins(&mut self) -> Option<(usize, u32)> {
        let depth = self.positions.depth();
        self.definition.replace(depth)
    }

    /// The value of a definition at the top level ended. O(1).
    pub fn definition_value_ends(&mut self, around: Option<(usize, u32)>) {
        self.definition = around;
    }

    /// Enters the value of a definition at the top level whose type is
    /// found from it, `type_`, an unknown until the value is walked, none
    /// for a function written with its signature: the checker computes
    /// it where its type is `free`
    /// (`Computes::WhereFree`). The rule that takes the value says it is
    /// that (`SubjectKind::Computed`), which the replay reads; the walk
    /// stands in it meanwhile. Whether something was counted, for
    /// `found_definition_ends`. O(1).
    pub fn found_definition_begins(&mut self, type_: Option<crate::value::Value>) -> bool {
        let counted = self.positions.counted();
        if counted {
            self.positions.enter(crate::here::Standing::Constant {
                computes: crate::log::Computes::WhereFree,
                type_,
            });
        }
        counted
    }

    /// The walk of the value `found_definition_begins` entered ended.
    pub fn found_definition_ends(&mut self, counted: bool) {
        if counted {
            self.positions.leave_counted();
        }
    }

    /// A statement in front of the statement that began at `depth`
    /// begins, where nothing is erased: its events stand there. O(1).
    pub fn front_begins(&mut self, depth: StatementDepth) -> Option<u32> {
        let began = depth.0;
        // A statement where something is counted takes in front of it
        // only what was walked where something is: the term of one
        // written from where nothing is would run, and its events would
        // stand nowhere.
        if began.is_some() && !self.positions.counted() {
            self.front_out_of_place = true;
        }
        began.filter(|_| self.positions.counted()).map(|began| {
            self.push(crate::log::Event::Front { began });
            let front = self.events.len() as u32 - 1;
            self.fronts.push((began, front));
            front
        })
    }

    /// The statement in front ended. O(1).
    pub fn front_ends(&mut self) {
        self.push(crate::log::Event::EndFront);
        self.fronts.pop();
    }

    /// A member written inside the member in work begins, `whole` saying
    /// whether the part around was given whole. O(1).
    pub fn member_inside_begins(&mut self, member: luminus_terms::Member, whole: bool) {
        self.whole_around.push(whole);
        self.log(crate::log::Event::Member(member));
    }

    /// The member written inside ended: the part around is as whole as
    /// it was. O(1).
    pub fn member_inside_ends(&mut self) {
        self.log(crate::log::Event::EndMember);
        if self.whole_around.pop() == Some(true) {
            self.built_at = Some(self.events.len());
        }
    }

    /// A slot of the log for what may not end where a part is taken,
    /// said once a walk taken up later gives the part; none where the
    /// walk stands erased. O(1).
    pub fn holding_slot(&mut self) -> Option<u32> {
        self.positions.counted().then(|| {
            self.push(crate::log::Event::Holding);
            self.events.len() as u32 - 1
        })
    }

    /// Says what a slot of the log for what may not end holds: nothing,
    /// where it holds nothing yet, or what may not end at `place`. O(1).
    pub fn fill_holding_slot(&mut self, slot: u32, place: Option<Spot>) {
        if let Some(event) = self.events.get_mut(slot as usize) {
            match place {
                None => {
                    if matches!(event, crate::log::Event::Holding) {
                        *event = crate::log::Event::HoldsNothing;
                    }
                }
                Some(place) => *event = crate::log::Event::MayNotEnd { place },
            }
        }
    }

    /// Keeps what the body of a function ran (`memos.rs`).
    pub fn keep_ran(&mut self, function: luminus_terms::Term, ran: crate::action::Ran) {
        self.memos.keep_ran(function, ran);
    }

    /// Says that the type of its function calls through a binder.
    pub fn call_through(&mut self, local: crate::value::Local) {
        self.memos.call_through(local);
    }

    /// Notes that a statement reserved in front was leaned on. O(1).
    pub fn leans_on(&mut self, leaned: Leaned) {
        self.leans.push(leaned);
    }
}

/// Where the count stood at a mark: its log, what it kept of the bodies
/// it read, and the leans noted.
pub struct CountKeptMark {
    log: CountMark,
    memos: crate::memos::CountMemosMark,
    leans_at: usize,
}

/// What the count keeps: what it logged and kept since a mark stays
/// where kept, and goes where taken back. Whether a bracket closed on
/// another check is not taken back. O(1) to mark beside the depth of
/// the walk; O(what was logged and kept since) to take back.
impl luminus_structures::Part for CountKept {
    type Mark = CountKeptMark;

    fn mark(&mut self) -> CountKeptMark {
        CountKeptMark {
            log: self.mark_log(),
            memos: self.memos.mark(),
            leans_at: self.leans_at.len(),
        }
    }

    fn keep(&mut self, mark: CountKeptMark) {
        self.memos.keep(mark.memos);
    }

    fn back(&mut self, mark: CountKeptMark) {
        let CountKeptMark {
            log,
            memos,
            leans_at,
        } = mark;
        self.back_log(log);
        self.memos.back(memos);
        self.leans_at.truncate(leans_at);
    }
}

/// What a function the rules walk is to its count.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Framed {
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

/// What a replay refuses, for whoever runs the rules.
pub(crate) type Faults<'s> = Vec<Fault>;

/// Where the count stood at a part walked later (`Typing::later`): the
/// record its walk is spliced into, none where it is erased; the erased,
/// tracked and checked positions open; the serial of the position it
/// stood in, so that a part kept with it is taken where it was walked;
/// and the innermost lambda open and the type position around it, so
/// that a mention the walk taken up makes is a capture of the lambdas it
/// stood in and of no other.
#[derive(Clone, Copy, Debug)]
pub struct CountStood {
    splice: Option<(u32, u32)>,
    positions: crate::here::Stood,
    main: Option<Option<Global>>,
    place: Spot,
    lambda: Option<u32>,
}

impl CountStood {
    /// The `Part` event that stands for the part in the log, none where
    /// it is erased.
    pub fn stands_at(&self) -> Option<u32> {
        self.splice.map(|(part, _)| part)
    }
}

/// What the count stood in before a walk taken up later, to stand in
/// again once it ends (`Counting::count_resumes`).
pub struct CountResumed {
    positions: Positions,
    main: Option<Option<Global>>,
    place: Spot,
    lambda: Option<u32>,
    splice: Option<(u32, u32)>,
}

impl<'s> Counting<'_, 's> {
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
}

impl<'s> Counting<'_, 's> {
    /// A mark written inside a type, or at the head of a result, on
    /// `type_`: refused where it changes the class, judged at the replay
    /// where the class waits. It takes the mark as the reader of marks
    /// gave it, the one way to spend one.
    ///
    /// # Errors
    ///
    /// What the class refuses.
    pub fn mark_inside(&mut self, mark: MarkInside, type_: Value) -> Result<(), Wrong> {
        self.oblige(Obligation::Unchanged {
            mark: mark.0,
            type_,
        })
    }

    /// Says where the driver stands: the spot the count blames from
    /// here on, and where a site made from here on was made.
    pub fn at(&mut self, place: Spot) {
        self.count.place = place;
        self.work.stand_at(place);
    }

    /// Announces a part that a rule will be given once it is walked: the
    /// function of a call, the scrutinee of a `match`, a value a pattern
    /// opens or a field is read of. A subject no rule takes is nothing.
    pub fn subject(&mut self) -> Subject {
        let raised = self.raised();
        let attempt = self.work.attempt_now();
        if !self.count.positions.counted() {
            return Subject(None, raised, attempt);
        }
        self.count.push(Event::Nothing);
        let event = self.count.events.len() as u32 - 1;
        self.count.subjects.push(event);
        Subject(Some(event), raised, attempt)
    }

    /// Says that what was typed since the part `began`, which leans on
    /// members not decided yet and holds no call that is no term, stands
    /// where it is: each member it leans on is leaned on at `spot`,
    /// refused where the end of the block finds it an action. O(those
    /// members).
    ///
    /// # Errors
    ///
    /// `NewValueInsideExpression` where a call that is no term was typed
    /// since: that one needs a name; `Misplaced` where the part began in
    /// an attempt given up.
    pub fn stands_leaning(&mut self, began: &Began, spot: Spot) -> Result<(), Wrong> {
        let mark = began.raised();
        self.work.alive(mark.attempt)?;
        if self.count.verdict_since(mark) == Verdict::NoTerm {
            return Err(Wrong::NewValueInsideExpression);
        }
        for member in self.count.undecided_since(mark).to_vec() {
            self.count.lean(member, spot);
        }
        self.count.bound_since(mark);
        Ok(())
    }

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
        }) = self.machine.region()[local].origin()
        else {
            return Ok(false);
        };
        let type_ = self.machine.region()[local].type_();
        Ok(matches!(
            self.converting()
                .held(mark, type_, luminus_conversion::class::Held::Linear)?,
            luminus_conversion::class::Held::Free | luminus_conversion::class::Held::Linear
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
    // tidy(as_it_stands): a value the program has in hand, read by its form: one not written with a
    // constructor is no value in hand
    // tidy(decides type_of_waiting): the type of what a projection reads a field of
    // tidy(ends): the parts of a value, each made before the value that holds it, and
    // what a projection reads, made before it; what is forced on the way spends the machine's
    // steps
    pub fn in_hand_value(&mut self, value: Value, type_: Value) -> Result<bool, Refusal> {
        let mut work: ValuesTyped = vec![(value, type_)];
        while let Some((value, type_)) = work.pop() {
            let value = self.machine.force(self.writer, value)?;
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
                    if let Some((of, items)) = self.machine.region()[literal].list() {
                        let element = self.machine.region()[of]
                            .arguments()
                            .and_then(|given| self.machine.region().argument(given, 0))
                            .ok_or(Wrong::malformed())?;
                        match items {
                            ListItems::Each(items) => {
                                for position in 0..items.count() {
                                    let item = self.machine.region().argument(items, position);
                                    work.push((item.ok_or(Wrong::malformed())?, element));
                                }
                            }
                            ListItems::Repeated { item, .. } => work.push((item, element)),
                        }
                    }
                }
                Value::Tuple(tuple) => {
                    let Some(closure) = self.converting().settled_head(type_)?.tuple_type() else {
                        return Ok(false);
                    };
                    let telescope = self.converting().telescope_of(closure)?;
                    let fields = self.machine.region()[tuple].fields();
                    self.fields_in_hand(telescope, fields, &mut work)?;
                }
                Value::Rigid(_) | Value::Constructed(_) => {
                    // A former applied is a type. A constructor holds the
                    // parameters of its former, then its fields. A call of
                    // a member with no body, as a `ghost` external, is none
                    // of these: what it gives names no value the program
                    // holds.
                    let Some(node) = self.machine.constructor_of(self.writer, value)? else {
                        let former = value
                            .as_it_stands()
                            .member_applied(self.machine.region())
                            .is_some_and(|member| {
                                self.machine
                                    .declaration(self.writer, member.global())
                                    .and_then(luminus_terms::Declaration::former)
                                    .is_some()
                            });
                        if former {
                            continue;
                        }
                        return Ok(false);
                    };
                    let Some(former) = self
                        .converting()
                        .settled_head(type_)?
                        .member_applied(self.machine.region())
                    else {
                        return Ok(false);
                    };
                    let (Some(telescope), _) =
                        self.converting().fields_of(former, node.mention())?
                    else {
                        continue;
                    };
                    self.fields_in_hand(telescope, node.fields(), &mut work)?;
                }
                Value::Neutral(neutral) => {
                    let node = self.machine.region()[neutral];
                    let Some(_) = node
                        .elimination()
                        .and_then(crate::value::Elimination::projection)
                    else {
                        return Ok(false);
                    };
                    // A field in the program: of a type not erased.
                    if self.converting().held(None, type_, Held::Linear)? == Held::Ghost {
                        return Ok(false);
                    }
                    let of = match (node.of(), node.head()) {
                        (Some(of), _) => Value::Neutral(of),
                        (None, crate::value::Head::Local(local)) => Value::Local(local),
                        _ => return Ok(false),
                    };
                    let Some(of_type) = self.converting().type_of_waiting(of)? else {
                        return Ok(false);
                    };
                    work.push((of, of_type));
                }
                Value::Unknown(_) | Value::Suspended(_) | Value::Over(_) => return Ok(false),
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
        values: crate::value::Arguments,
        work: &mut ValuesTyped,
    ) -> Result<(), Refusal> {
        let closure = self.machine.region()[telescope.closure()];
        // The binders given before the first field, a constructor's
        // parameters, are no field.
        let first = telescope.given();
        while telescope.given() < telescope.count() {
            let position = telescope.given();
            let field = self
                .machine
                .region()
                .argument(values, position - first)
                .ok_or(Wrong::malformed())?;
            let type_ = self.converting().parameter(&telescope)?;
            let mark = self
                .machine
                .binder(self.writer, closure, position as usize)?
                .mark;
            if self.converting().held(mark, type_, Held::Linear)? != Held::Ghost {
                work.push((field, type_));
            }
            self.converting().give(&mut telescope, field)?;
        }
        Ok(())
    }

    /// Whether a local may be written where the walk stands
    /// (`language/syntax.md`, Blocks): where nothing is counted, nothing
    /// runs, so a write to a local bound where it is counted would change
    /// nothing after it. O(1).
    ///
    /// # Errors
    ///
    /// `ErasedWriteToOuter`.
    pub fn may_write(&self, local: Local) -> Result<(), Wrong> {
        if self.count.position_here().erased() && self.bound_where_counted(local) {
            return Err(Wrong::ErasedWriteToOuter);
        }
        Ok(())
    }

    #[must_use]
    pub fn bound_where_counted(&self, local: Local) -> bool {
        matches!(
            self.machine.region()[local].origin(),
            Origin::Bound(Holding::Held { .. })
                | Origin::Field {
                    holding: Holding::Held { .. },
                    ..
                }
                | Origin::Join { .. }
        )
    }

    /// How the value a part given `to` is a part of holds it, where the
    /// innermost position around stands so: a part a value is built of
    /// is held as that value is, and any other alone. The walk asks it as
    /// a rule enters the position, and the replay again where every class
    /// is known (`replay.rs`).
    ///
    /// # Errors
    ///
    /// What reading the class refuses, `Stuck` where it waits.
    fn enclosing(&mut self, around: Option<Standing>, to: Given) -> Rule<Held> {
        match around {
            // What the checker computes counts nothing of its parts, and
            // holds each as its class says.
            Some(Standing::Constant { .. }) | None => Ok(Held::Linear),
            Some(standing) if to.builds() => self.held_at(standing),
            Some(_) => Ok(Held::Linear),
        }
    }

    /// How a value given at a position that stands so is held, where it
    /// is not found from the value: `ghost` where the checker computes it,
    /// and alone where nothing says yet.
    pub(crate) fn held_at(&mut self, standing: Standing) -> Rule<Held> {
        match standing {
            Standing::Constant { .. } => Ok(Held::Ghost),
            Standing::Held {
                type_,
                mark,
                inside,
            } => self.converting().held(mark, type_, inside),
            Standing::Result { type_, inside } => self.converting().held(None, type_, inside),
            Standing::Untyped => Ok(Held::Linear),
        }
    }

    /// Where a part given `to` a binder of `type_` and `mark` stands, in
    /// a position where something is counted, inside a value held as
    /// `enclosing` says: none where nothing is counted of it, else the
    /// position it enters and how a value given there is held. A part of
    /// a value that is not held is not held either, and is counted: a
    /// call there runs. The walk asks it as a rule enters the position,
    /// and the replay again where every class is known (`replay.rs`). An
    /// argument is held as `held_given` says, which reads a `linear` mark
    /// the call refuses at this instance as none.
    ///
    /// # Errors
    ///
    /// What reading the class refuses, `Stuck` where it waits.
    pub(crate) fn held_standing(
        &mut self,
        in_tracked: bool,
        enclosing: Held,
        type_: Value,
        mark: Option<Class>,
        to: Given,
    ) -> Rule<Option<(Standing, Held)>> {
        let inside = to.held_inside(in_tracked, enclosing);
        let held = match to.is_argument() {
            true => self.converting().held_given(mark, type_, inside)?,
            false => self.converting().held(mark, type_, inside)?,
        };
        let unheld = to.builds() && enclosing == Held::Ghost;
        if held == Held::Ghost && to.erases_ghost(mark) && !unheld {
            return Ok(None);
        }
        Ok(Some((
            Standing::Held {
                type_,
                mark,
                inside,
            },
            held,
        )))
    }

    /// What a part the checker computes of a type computes: the value of
    /// a definition at the top level is computed where its type is
    /// `free`, and erased where it is `ghost` (`Computes::WhereFree`).
    ///
    /// # Errors
    ///
    /// What reading the class refuses, `Stuck` where it waits.
    pub(crate) fn computes_of(&mut self, type_: Value, computes: Computes) -> Rule<Computes> {
        Ok(match computes {
            Computes::WhereFree
                if self.converting().held(None, type_, Held::Linear)? == Held::Ghost =>
            {
                Computes::Never
            }
            other @ (Computes::Always
            | Computes::Meeting
            | Computes::UpToVariables
            | Computes::WhereFree
            | Computes::Never
            | Computes::Content) => other,
        })
    }

    /// How a value of `type_` given where the walk stands is held: one
    /// question of the position, for the rules and for a driver that
    /// chooses what to search for. Where nothing is counted it is held
    /// `ghost`; a value the checker computes is closed, and held so too.
    ///
    /// # Errors
    ///
    /// What reading the class of the type refuses, `Stuck` where it waits.
    pub fn value_held_here(&mut self, type_: Value) -> Rule<Held> {
        let standing = self.count.position_here().standing();
        self.value_held_at(standing, type_)
    }

    /// How a value of `type_` given at a position that stands so is held:
    /// none where nothing is counted.
    fn value_held_at(&mut self, standing: Option<Standing>, type_: Value) -> Rule<Held> {
        match standing {
            None | Some(Standing::Constant { .. }) => Ok(Held::Ghost),
            Some(Standing::Held {
                type_,
                mark,
                inside,
            }) => self.converting().held(mark, type_, inside),
            Some(Standing::Result { type_, inside }) => self.converting().held(None, type_, inside),
            Some(Standing::Untyped) => self.converting().held(None, type_, Held::Linear),
        }
    }

    /// The refusal of a value found for `unknown` where the program asks a
    /// value (`Obligation::Found`), where it is refused: one judged where
    /// it was made, or one the replay would judge, judged now. Whoever
    /// drives asks it where an unknown is still open at the end of a
    /// definition, where the replay of its statement never ran: the
    /// rules' refusal comes before saying that nothing fills it, which
    /// rests on it. O(the faults and the events of the log), on that path
    /// alone.
    ///
    /// # Errors
    ///
    /// What reading the class of the position's type refuses.
    pub fn found_refused(&mut self, unknown: Unknown) -> Rule<Option<Fault>> {
        if let Some(fault) = self.count.faults.about_found(unknown) {
            return Ok(Some(fault.clone()));
        }
        let owed = self.count.events.iter().find_map(|event| match *event {
            Event::Oblige(obligation @ Obligation::Found { unknown: of, .. }, place)
                if of == unknown =>
            {
                Some((obligation, place))
            }
            Event::Nothing
            | Event::Holding
            | Event::HoldsNothing
            | Event::EnterHeld { .. }
            | Event::EnterResult { .. }
            | Event::EnterConstant { .. }
            | Event::EnterSubject { .. }
            | Event::Leave
            | Event::Bind { .. }
            | Event::Use { .. }
            | Event::Begins
            | Event::MayNotEnd { .. }
            | Event::Front { .. }
            | Event::EndFront
            | Event::ErasedMention { .. }
            | Event::Copy { .. }
            | Event::Call { .. }
            | Event::Look { .. }
            | Event::Reason(_)
            | Event::Member(_)
            | Event::EndMember
            | Event::Leans { .. }
            | Event::Function { .. }
            | Event::EndFunction { .. }
            | Event::Branches
            | Event::Branch
            | Event::Unreached
            | Event::JoinEnds { .. }
            | Event::JoinCalled { .. }
            | Event::GivenBack { .. }
            | Event::Refine { .. }
            | Event::EndBranch { .. }
            | Event::EndBranches
            | Event::Oblige(..)
            | Event::Part { .. } => None,
        });
        let Some((obligation, place)) = owed else {
            return Ok(None);
        };
        let Some(kind) = self.judge(obligation)? else {
            return Ok(None);
        };
        Ok(Some(Fault {
            kind,
            local: None,
            path: Vec::new(),
            place,
            other: None,
            stuck: None,
            type_: obligation.type_(),
            found: Some(unknown),
        }))
    }

    /// Whether code runs where the walk stands, for a reader that decides
    /// it now and cannot owe it to the replay: what stands here is
    /// compiled as code (`Here::compiled_code`), and, in a function
    /// written inside a part the checker computes, the type of that part
    /// holds a code address (`Here::beside`), as the replay owes the body
    /// of such a function (`replay/compiled.rs`). O(1), and the walk of
    /// that type.
    ///
    /// # Errors
    ///
    /// The unknown that type waits on, and the bound of the check.
    pub fn code_runs_here(&mut self) -> Rule<bool> {
        let here = self.count.position_here();
        match here.beside() {
            Some(type_) if here.compiled_code() => self.holds_code(type_),
            Some(_) | None => Ok(here.compiled_code()),
        }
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
        self.work.alive(gave.attempt)?;
        self.count.walk_spent();
        let holds = Holds {
            verdict: gave.verdict,
            members: gave.members,
        };
        self.count.gives(&holds);
        Ok(())
    }

    /// Says that what a walk taken up typed stands nowhere, for `why`.
    ///
    /// # Errors
    ///
    /// `NewValueInsideExpression` where it is said a term and holds a call
    /// that is no term, or leans on a member not decided yet, where such a
    /// call may stand, which a statement would have to hold; `Misplaced` where the walk was taken
    /// up in an attempt given up.
    pub fn given_nowhere(&mut self, gave: WalkGave, why: Nowhere) -> Result<(), Wrong> {
        self.work.alive(gave.attempt)?;
        self.count.walk_spent();
        match (why, gave.verdict) {
            (Nowhere::Term, Verdict::Term) | (Nowhere::Jump, _) => Ok(()),
            (Nowhere::Term, _) if !gave.new_value_stands => Ok(()),
            (Nowhere::Term, Verdict::NoTerm | Verdict::Undecided) => {
                Err(Wrong::NewValueInsideExpression)
            }
        }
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
            self.count.entry(),
            self.raised(),
            self.work.attempt_now(),
            BeganBy::Began(number),
        )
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

    // tidy(decides positions_here): the binding logs whether it stands where the checker computes,
    // which the replay reads of it and not of where it stands
    fn bound_from(
        &mut self,
        local: Local,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Option<Value>,
        value: Option<u32>,
    ) {
        let place = self.count.place;
        let holding = if !self.count.positions.counted() {
            Holding::Erased
        } else {
            Holding::Held {
                mark,
                tracked: self.count.positions.in_tracked(),
            }
        };
        self.machine.values().set_origin(
            local,
            match from {
                Some(from) => Origin::Field { holding, from },
                None => Origin::Bound(holding),
            },
        );
        let refined = self.machine.region().refined();
        let computed = self.count.positions.here().computed();
        self.count.log(Event::Bind {
            local,
            mark,
            inside,
            field,
            value,
            place,
            refined,
            computed,
        });
    }

    /// Marks where a statement of the sequence in work begins, for the
    /// statements a driver binds in front of it (`Check::in_front`): the replay
    /// keeps how many positions stand there. O(1).
    pub fn statement_depth(&mut self) -> StatementDepth {
        if !self.count.positions.counted() {
            return StatementDepth(
                None,
                self.count.positions.erased_depth(),
                self.machine.region().locals_made(),
            );
        }
        self.count.push(Event::Begins);
        let event = self.count.events.len() as u32 - 1;
        StatementDepth(Some(event), 0, self.machine.region().locals_made())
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

    /// What a default of a binder of a callee that is not erased
    /// refuses: a binder that runs, and a token given one.
    fn default_refused(
        &mut self,
        mark: Option<Class>,
        type_: Value,
        given: bool,
    ) -> Rule<Option<FaultKind>> {
        Ok(match self.converting().held(mark, type_, Held::Linear)? {
            Held::Free | Held::Linear => Some(FaultKind::DefaultWhereItRuns),
            Held::Tracked if given => Some(FaultKind::DefaultWhereItRuns),
            Held::Tracked | Held::Ghost => None,
        })
    }

    // tidy(decides left_out_where_it_runs): the rules' refusal of a binder that runs, found
    fn judge(&mut self, obligation: Obligation) -> Rule<Option<FaultKind>> {
        Ok(match obligation {
            Obligation::Found {
                standing,
                type_,
                found,
                ..
            } => match self.value_held_at(Some(standing), type_)? {
                Held::Free | Held::Linear => Some(match found {
                    FoundFor::Hole => FaultKind::HoleWhereItRuns,
                    FoundFor::LeftOut => FaultKind::LeftOutWhereItRuns,
                }),
                Held::Tracked | Held::Ghost => None,
            },
            Obligation::Fits { mark, type_ } => self.converting().class_of(type_)?.refuses(mark),
            Obligation::Unchanged { mark, type_ } => self
                .converting()
                .class_of(type_)?
                .changed_by(mark)
                .then_some(FaultKind::MarkInsideChangesClass),
            Obligation::Belongs { type_, sort } => {
                (!self.converting().class_of(type_)?.belongs(sort))
                    .then_some(FaultKind::ClassDoesNotBelong)
            }
            Obligation::NotCounted { type_ } => self
                .converting()
                .class_of(type_)?
                .known_used_once()
                .then_some(FaultKind::CountedInGhostFunction),
            Obligation::Copied { type_ } => self
                .converting()
                .class_of(type_)?
                .known_used_once()
                .then_some(FaultKind::ConstantUsedOnce),
            Obligation::Computed { type_ } => self
                .converting()
                .settled_head(type_)?
                .sort_parts()
                .map(|_| FaultKind::ConstantTypeOutOfPlace),
            Obligation::Defaulted {
                kind,
                mark,
                type_,
                given,
            } => match self.converting().kind_owed(kind)? {
                Kind::Erased => None,
                Kind::Runs | Kind::Tracked | Kind::Checked => {
                    self.default_refused(mark, type_, given)?
                }
            },
            Obligation::DefaultedField {
                result,
                mark,
                type_,
                given,
            } => {
                let class = self.converting().class_of(result)?;
                if class.in_program == luminus_conversion::class::Answer::No
                    && class.used_once == luminus_conversion::class::Answer::No
                {
                    None
                } else {
                    self.default_refused(mark, type_, given)?
                }
            }
            // The walk first: the class of a function type costs its
            // nesting, and is asked only of a type that holds one.
            Obligation::Unchosen { kind, mark, type_ } => (self.converting().kind_owed(kind)?
                == Kind::Runs
                && self.holds_chosen(type_)?
                && self.converting().held(mark, type_, Held::Linear)? != Held::Ghost)
                .then_some(FaultKind::ChosenInProgram),
            Obligation::NoOpened { mark, type_ } => (self.holds_opened(type_)?
                && self.converting().held(mark, type_, Held::Linear)? != Held::Ghost)
                .then_some(FaultKind::OpenedPassed),
            Obligation::InProgram { type_ } => (self.converting().class_of(type_)?.in_program
                == luminus_conversion::class::Answer::No)
                .then_some(FaultKind::ClassDoesNotBelong),
            Obligation::CalledThrough { value } => {
                let forced = self.machine.force(self.writer, value)?;
                if let Some(unknown) = self.machine.flexible(forced) {
                    return Err(Refusal::Stuck(unknown));
                }
                // A member not decided yet is decided in the rules'
                // run, which states every one: it answers there.
                match self.known(value, &mut Vec::new())? {
                    luminus_work::entries::Verdict::Term
                    | luminus_work::entries::Verdict::Undecided => None,
                    luminus_work::entries::Verdict::NoTerm => {
                        Some(FaultKind::CalledThroughNotKnown)
                    }
                }
            }
        })
    }

    /// The kind found for binders and a result, each `type` that lacks
    /// constructors at the least class, and whether one was read.
    fn kind_judged(
        &mut self,
        binders: &[(Option<Class>, Value)],
        result: Value,
    ) -> (Rule<Kind>, bool) {
        let found = self.answered(|check| check.converting().kind_found(binders, result, true));
        let not_final = !found.is_final();
        (found.value(), not_final)
    }

    fn kind_kept(
        &mut self,
        question: KindQuestion,
        found: Rule<Kind>,
        not_final: bool,
    ) -> Rule<()> {
        match found {
            Err(Refusal::Stuck(on)) => self.kind_waits_on(question, on),
            Err(wrong) => return Err(wrong),
            Ok(kind) if not_final => {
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
            let (found, not_final) = check.kind_judged(&question.binders, question.result);
            check.kind_kept(question, found, not_final)
        })
    }

    /// The unknown the verdict of a call through a function type waits
    /// on, if it does: its kind (`kind_waits`), and where it runs the
    /// class of a binder or of the result, which says whether a call
    /// takes or gives a value used once (`takes_or_gives_used_once`). A
    /// driver asks before the rule of a call, and keeps its step where it
    /// waits. O(the binders).
    ///
    /// # Errors
    ///
    /// The bound of the check, and what reading the binders refuses.
    pub fn verdict_waits(&mut self, type_: Value) -> Result<Option<Unknown>, Wrong> {
        if let Some(unknown) = self.kind_waits(type_)? {
            return Ok(Some(unknown));
        }
        let runs = match self.converting().telescope(type_) {
            Ok(telescope) => self
                .converting()
                .telescope_kind(&telescope)
                .map(|kind| kind == Kind::Runs),
            Err(refusal) => Err(refusal),
        };
        // This question names the wait, which is its answer; what is no
        // function type is the rule's to refuse.
        let read = match runs {
            Ok(true) => self
                .converting()
                .takes_or_gives_used_once(type_)
                .map(|_| ()),
            Ok(false) => Ok(()),
            Err(refusal) => Err(refusal),
        };
        match read {
            Ok(()) => Ok(None),
            Err(Refusal::Stuck(unknown)) => Ok(Some(unknown)),
            Err(Refusal::Wrong(Wrong::NotAFunction) | Refusal::Differs(Wrong::NotAFunction, _)) => {
                Ok(None)
            }
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    /// The unknown the kind of a function type waits on, if it does: a
    /// driver asks before a rule that branches on the kind, and keeps
    /// its step where it waits.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    fn kind_waits(&mut self, type_: Value) -> Result<Option<Unknown>, Wrong> {
        // The unknown at the head is one the kind waits on: this question
        // names the wait, which is its answer.
        let settled = match self.converting().settled_head(type_) {
            Ok(settled) => settled,
            Err(Refusal::Stuck(unknown)) => return Ok(Some(unknown)),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
        };
        let Some(closure) = settled.function_type() else {
            return Ok(None);
        };
        let closure = self.machine.region()[closure];
        Ok(match self.converting().kind_now(closure)? {
            Kinding::Waits(unknown) => Some(unknown),
            Kinding::Is(_) | Kinding::Least(..) => None,
        })
    }
}

/// The value of a definition in work (`Check::definition_begins`): where
/// its constant standing was entered, the calls since, the definition
/// around, and its type.
pub struct DefinitionBegun {
    pub entry: Entry,
    pub mark: Raised,
    pub around: Option<(usize, u32)>,
    pub type_: Value,
}

/// Values, each with its type, still to read.
type ValuesTyped = Vec<(Value, Value)>;

impl CountKept {
    /// Where the count stands, for a part walked later: its record is
    /// opened here where it is not erased. O(1).
    pub fn count_stood(&mut self) -> CountStood {
        let splice = (self.positions.counted()).then(|| {
            let record = self.new_record(true);
            (self.place(record, false), record)
        });
        CountStood {
            splice,
            positions: self.positions.stood(),
            main: self.main,
            place: self.place,
            lambda: self.lambda,
        }
    }

    /// Where the count stands, for a reading that is taken back: as
    /// `count_stood`, with no record opened, since nothing it logs is
    /// kept but what it captures (`captures_kept`). O(1).
    fn count_standing(&self) -> CountStood {
        CountStood {
            splice: None,
            positions: self.positions.stood(),
            main: self.main,
            place: self.place,
            lambda: self.lambda,
        }
    }

    /// An entry made where the walk stands: where a mention of a local
    /// here may be a capture (`may_capture_here`), where the count stands
    /// is kept, and its solution is read there once it is given
    /// (`entry_stood`). O(1).
    pub fn entry_made_here(&mut self, unknown: Unknown) {
        if self.may_capture_here() {
            let stood = self.count_standing();
            self.entries_stood.push((unknown, stood));
        }
    }

    /// Keeps the captures a reading taken back noted where the count
    /// stood at `stood`, as captures of the lambda open there: a mention
    /// in a lambda the reading wrote is the solution's, and so a capture
    /// of the lambda the solution stands in, of a local made before that
    /// lambda began. Each is of the scope given, under its refinement, so
    /// it holds only what was made before the reading: the local, its
    /// path, where it stood, and that lambda's kind and result. O(the
    /// captures).
    pub fn captures_kept(
        &mut self,
        captures: Vec<Capture>,
        stood: &CountStood,
        (environment, refinement): (crate::value::Environment, Option<crate::value::Refinement>),
    ) {
        let Some(lambda) = stood
            .lambda
            .and_then(|number| self.lambdas.get(number as usize))
            .copied()
        else {
            return;
        };
        for capture in captures {
            if capture.local.made_since(lambda.locals) {
                continue;
            }
            self.captures.push(Capture {
                environment,
                refinement,
                kind: lambda.kind,
                result: lambda.result,
                ..capture
            });
        }
    }

    /// Stands the count where a part walked later stood, the events of
    /// its walk written into its record. O(1).
    pub fn count_resumes(&mut self, stood: &CountStood) -> CountResumed {
        let count = self;
        let resumed = CountResumed {
            positions: count.positions.resume(&stood.positions),
            main: std::mem::replace(&mut count.main, stood.main),
            place: std::mem::replace(&mut count.place, stood.place),
            lambda: std::mem::replace(&mut count.lambda, stood.lambda),
            splice: stood.splice,
        };
        if let Some((_, record)) = stood.splice {
            count.writing.push(record);
        }
        resumed
    }

    /// Where the driver last said what it walks stands (`at`), or where
    /// the walk taken up stood: none, zero, where it said nothing yet.
    #[must_use]
    pub fn standing_spot(&self) -> Spot {
        self.place
    }

    /// Says that the calls typed since a mark are bound: a statement in
    /// front of the one in work names what they give, or a function
    /// holds them in its body. O(1).
    pub fn bound_since(&mut self, mark: Raised) {
        self.new_values = mark.new;
        self.undecided.truncate(mark.undecided as usize);
    }

    /// Whether the part walked since it `began` needs a statement in
    /// front of the statement in work to name what it gives: `Term`
    /// where it stands where it is, since it holds no call that is no
    /// term or none may stand here, where the rules refuse it in place
    /// (rule 6 of `language/theory.md`, Rules); `NoTerm` where it gives a
    /// new value; `Undecided` where it does where a member not decided
    /// yet is an action. Read from the mark the `Began` holds, so the
    /// answer is of the part and of nothing typed before it. O(1).
    #[must_use]
    pub fn front_needed(&self, began: &Began) -> Verdict {
        if !self.position_here().new_value_stands() {
            return Verdict::Term;
        }
        self.verdict_since(began.raised())
    }

    pub(crate) fn log(&mut self, event: Event) {
        if self.positions.counted() {
            self.push(event);
        }
    }

    pub fn fault(&mut self, kind: FaultKind, local: Option<Local>, other: Option<Spot>) {
        self.faults.fault_at(self.place, kind, local, other);
    }

    /// What the subject was, said by the rule that was given it. Its
    /// position holds what its record logged since it was asked, so it is
    /// taken only while it is the innermost subject open in its record:
    /// those asked after it there and not taken are nothing from here on,
    /// and one taken out of its turn, after a subject asked before it in
    /// its record, is refused at the replay in every build (`misplaced`).
    /// A walk taken up later goes on in the record it stood in, so its
    /// subjects keep their turn there. O(the subjects asked after it).
    pub fn take_subject(&mut self, subject: &Subject, kind: SubjectKind) -> Option<u32> {
        let event = subject.0?;
        let Some(at) = self.subjects.iter().rposition(|&open| open == event) else {
            self.misplaced = true;
            return None;
        };
        let record = self.owner[event as usize];
        let after = self.subjects.split_off(at);
        let owner = &self.owner;
        self.subjects.extend(
            after
                .into_iter()
                .skip(1)
                .filter(|&open| owner[open as usize] != record),
        );
        if !self.positions.counted() {
            return None;
        }
        // A statement in front stands where its statement began, so a
        // position entered after that and before it is set aside while it
        // is written (`Event::Front`): one taken inside it would leave the
        // rest of the statement in a position it does not stand in.
        assert!(
            self.fronts
                .last()
                .is_none_or(|&(began, front)| event < began || event > front),
            "a subject entered before a statement in front is taken inside it"
        );
        self.events[event as usize] = Event::EnterSubject {
            kind,
            place: self.place,
        };
        self.push(Event::Leave);
        Some(event)
    }

    /// Says that the position entered since `mark`, the result of the
    /// function that is the value of the definition, holds what is
    /// written in it; nothing where none was entered, as for an erased
    /// one. O(1).
    pub fn hold_here(&mut self, mark: u32) {
        let serial = self.positions.serial();
        if self.positions.counted() && self.positions.innermost().is_some() && serial > mark {
            self.held.insert(serial);
        }
    }

    pub fn enter_erased(&mut self) {
        self.positions.enter_erased();
    }

    /// Enters an erased position that is a type: the type of a binder, a
    /// result, a motive, a hypothesis, what a statement or a `cast`
    /// states. A mention there is no capture (`language/syntax.md`, What
    /// no lambda captures).
    pub fn enter_type(&mut self) {
        self.positions.enter_type();
    }

    /// A field read of a path walked since `since`: the captures its
    /// walk noted, which are of the local the path starts at, are of that
    /// field alone, since a capture is a path. Whoever asks knows the
    /// part walked is a path by its term. O(the captures noted since).
    pub fn capture_narrowed(&mut self, since: Raised, field: u32) {
        for capture in self.captures.iter_mut().skip(since.captures as usize) {
            capture.path.push(field);
        }
    }

    /// Whether a mention of `local` where the walk stands would capture
    /// it: a lambda is open around the walk and the local was made before
    /// it began. The rule of a variable notes such a mention
    /// (`captured`), and the search for tokens asks it of each token in
    /// scope, since a lambda uses no token of the scope around it
    /// (`language/syntax.md`, Lambdas). O(1).
    pub fn made_outside_lambda(&self, local: Local) -> bool {
        self.innermost_lambda()
            .is_some_and(|lambda| !local.made_since(lambda.locals))
    }

    /// How many lambdas are open around the walk: a lambda's own body is
    /// where as many are open as where it began, and one more.
    pub fn lambdas_open(&self) -> usize {
        self.innermost_lambda()
            .map_or(0, |lambda| lambda.open as usize)
    }

    /// The position of the body of a function of result `type_`, in the
    /// body of a tracked function or not: its result is held as the
    /// field of a value held `tracked` there.
    pub(crate) fn result_standing(in_tracked: bool, type_: Value) -> Standing {
        let inside = if in_tracked {
            Held::Tracked
        } else {
            Held::Linear
        };
        Standing::Result { type_, inside }
    }

    /// What the position the walk stands at is (`here.rs`): the one
    /// answer every reader asks. O(the positions entered since the
    /// function around).
    #[must_use]
    // tidy(decides positions_here): the one answer to what the position the walk stands at is
    pub fn position_here(&self) -> Here {
        self.positions.here()
    }

    /// Enters a position that is not known to be erased.
    fn flow(&mut self, standing: Standing) {
        self.positions.enter(standing);
    }

    /// Enters the value of a name whose type is found from the value,
    /// and leaves it: the answer of the first is given to the second.
    pub fn enter_untyped(&mut self) -> bool {
        let counted = self.positions.counted();
        if counted {
            self.flow(Standing::Untyped);
        }
        counted
    }

    pub fn leave_untyped(&mut self, counted: bool) {
        if counted {
            self.positions.leave_counted();
        }
    }

    /// Says that a part walked stands here: its record is read here, for
    /// what it owes alone where nothing is counted (`Event::Part`). A
    /// record is placed once: a part a rule takes twice, as a subject and
    /// as a value, stands where it was first taken. O(1).
    pub fn stands(&mut self, logged: Logged) {
        if self.records[logged.record as usize].early {
            self.taken_where_placed_early(logged.record);
            return;
        }
        if logged.is_empty() || self.said(logged.record) {
            return;
        }
        let erased = !self.positions.counted();
        self.place(logged.record, erased);
    }

    /// Says that the events of a part walked stand nowhere: the uses it
    /// logged are none on any path. O(1).
    pub fn placed_nowhere(&mut self, logged: Logged) {
        if self.records[logged.record as usize].early {
            // The engine read it where it was walked.
            self.misplaced = true;
            return;
        }
        if logged.is_empty() || self.said(logged.record) {
            return;
        }
        self.records[logged.record as usize].stands = Stands::Nowhere;
        self.nowhere.push(logged.record);
    }

    /// The first take of a part the engine placed early: it stands there
    /// where its `Part` is the last event of the record it was opened
    /// inside, in a position as erased as where it opened. O(1).
    fn taken_where_placed_early(&mut self, record: u32) {
        let placed = self.records[record as usize];
        let Stands::At(part) = placed.stands else {
            return;
        };
        let here = self.records[placed.within as usize].last == part
            && placed.erased == (!self.positions.counted());
        if !here {
            self.misplaced = true;
        }
        self.records[record as usize].early = false;
        self.taken_early.push(record);
    }

    /// Says that a rule was told what a walk taken up gave (`walk_gave`).
    /// O(1).
    pub fn walk_spent(&mut self) {
        self.walks_unsaid = self.walks_unsaid.saturating_sub(1);
    }

    /// Says that what was just written holds what a sequence holds: a
    /// part bound in front of a statement of it was counted as bound
    /// there, and the sequence, as a part of what holds it, gives a new
    /// value, or one where a member not decided yet is an action.
    pub fn gives(&mut self, holds: &Holds) {
        match holds.verdict {
            Verdict::NoTerm => self.new_values += 1,
            Verdict::Undecided => self.undecided.extend_from_slice(&holds.members),
            Verdict::Term => {}
        }
    }

    /// Leaves the position entered last.
    pub fn leave(&mut self) {
        if self.positions.leave() {
            self.push(Event::Leave);
        }
    }

    /// The value of a definition that is a cell of static memory: what
    /// the checker computes is the content it starts with, of the type it
    /// holds, judged by its form alone (`Computes::Content`). O(1).
    pub fn content_ends(&mut self, entry: Entry, content: Value, held: Value) {
        if let Some(event) = entry.0
            && let Some(Event::EnterConstant {
                value,
                type_,
                computes,
                ..
            }) = self.events.get_mut(event as usize)
        {
            *value = Some(content);
            *type_ = held;
            *computes = Computes::Content;
        }
    }

    /// What the part of a constant standing computes to, and its type
    /// where it was found from the value.
    pub fn constant_ends(&mut self, entry: Entry, value: Value, type_: Value) {
        if let Some(event) = entry.0
            && let Some(Event::EnterConstant {
                value: given,
                type_: stated,
                ..
            }) = self.events.get_mut(event as usize)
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
    pub fn branch_fields_begin(&mut self, count: usize) {
        self.branch_fields = (self.events.len() as u32, count as u32);
    }

    /// What may not end stands here: refused where nothing runs, or in a
    /// tracked function, which the replay says where it is not known
    /// now.
    pub fn may_not_end_here(&mut self) {
        let place = self.place;
        if !self.positions.counted() || self.positions.in_tracked() {
            self.fault(FaultKind::MayNotEndErased, None, None);
        } else {
            self.log(Event::MayNotEnd { place });
        }
    }

    /// The static cell mentioned here, refused but as the whole value of
    /// a definition at the top level, whatever computes it. This is the
    /// one place it is refused: a value the checker computes that is
    /// stuck at a call of the cell rests on the mention refused here, and
    /// is not said again (`replay/closed.rs`). At the value of a
    /// definition, where it stood is kept, so that the value of that
    /// definition alone is read for the cell (`definition_computed`).
    /// O(1).
    pub fn static_mentioned(&mut self) {
        if self.at_value_of_definition() {
            let at = self.events.len() as u32;
            self.statics_at_value.push(at);
        } else {
            self.fault(FaultKind::StaticElsewhere, None, None);
        }
    }

    /// An `unbounded` loop whose function carries no `Obligations` of its
    /// thread with nothing owed, where code runs: one where nothing runs,
    /// or in a tracked function, is refused as what may not end.
    pub fn unbounded_owes(&mut self) {
        if self.positions.counted() && !self.positions.in_tracked() {
            self.fault(FaultKind::UnboundedOwes, None, None);
        }
    }

    /// Whether a part walked now, where nothing runs, may be bound in
    /// front of the statement that began at `depth`: that statement is
    /// one where nothing runs, and the part stands in no type it opened
    /// since. A part in a type, or in an erased argument of a statement
    /// that runs, has no statement there. O(1).
    #[must_use]
    pub fn erased_in_front_of(&self, depth: &StatementDepth) -> bool {
        self.positions.in_no_type_since(depth.1)
    }

    /// A call compiled here, of a function with instance binders, in the
    /// body of `member`: the replay asks whether it demands a copy
    /// (`statements/copies.rs`).
    pub fn copy_called(
        &mut self,
        function: Value,
        arguments: crate::value::Arguments,
        member: Option<luminus_terms::Member>,
    ) {
        let place = self.place;
        self.log(Event::Copy {
            function,
            arguments,
            member,
            place,
        });
    }

    pub fn erased_mention(&mut self) {
        let place = self.place;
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
    pub fn look(&mut self, tokens: Vec<Value>, runs: bool) {
        let place = self.place;
        let start = self.looked.len() as u32;
        self.looked.extend(tokens);
        let end = self.looked.len() as u32;
        self.push(Event::Look {
            start,
            end,
            runs,
            place,
        });
    }

    /// A reason the member in work is an action, where what is typed now
    /// runs: the replay says whether it does.
    pub fn reason(&mut self, reason: Reason, decided: Option<bool>) {
        if !self.positions.counted() || self.positions.in_tracked() {
            return;
        }
        match (reason, decided) {
            (_, Some(false)) => {}
            (_, Some(true)) => self.acted += 1,
            (Reason::Member(member), None) => self.leans.push(Leaned::Member(member)),
            (Reason::Own, None) => self.acted += 1,
        }
        self.push(Event::Reason(reason));
    }

    /// Says that the part walked next is given whole to a binder of a
    /// constructor, of a former or of a tuple, or that no such part
    /// starts here.
    pub fn given_starts(&mut self, built: bool) {
        self.built_at = (built && self.positions.counted()).then_some(self.events.len());
    }

    /// Whether what is typed now is the whole of a part given to a
    /// constructor or to a tuple: the name of a definition there is held,
    /// and runs nothing. It is, where nothing was logged since the part
    /// started.
    #[must_use]
    pub fn given_whole(&self) -> bool {
        self.built_at == Some(self.events.len())
    }

    /// Whether the walk of the statement in work logged an error where it
    /// stood (`Faults`): what the stages then fail to fill may rest
    /// on it. A read that makes nothing. O(the faults it logged).
    #[must_use]
    pub fn logged_an_error(&self) -> bool {
        self.faults.logged_an_error()
    }

    /// Takes the faults the walk of the statement in work logged
    /// (`Faults`), for a statement that fails to say.
    pub fn take_logged(&mut self) -> Vec<Fault> {
        self.faults.take_logged()
    }

    pub fn called_through_not_known(&mut self) {
        self.fault(FaultKind::CalledThroughNotKnown, None, None);
    }

    pub fn called_through_may_not_end(&mut self) {
        self.fault(FaultKind::CalledThroughMayNotEnd, None, None);
    }

    /// The end of a function: what its body ran, for a call through it.
    /// The calls of its body are those of the function, not of what
    /// holds it.
    pub fn function_ends(&mut self, begun: FunctionMark) -> Ran {
        let place = self.place;
        self.log(Event::EndFunction { place });
        self.main = begun.around_main;
        if begun.lambda
            && let Some(lambda) = self.innermost_lambda()
        {
            self.lambda = lambda.around;
            self.positions.lambda_ends(lambda.types);
        }
        self.positions.function_ends();
        self.bound_since(begun.raised);
        if self.acted > begun.surely {
            Ran::Action
        } else if self.leans.len() as u32 > begun.leans {
            Ran::Leans {
                start: begun.leans,
                end: self.leans.len() as u32,
            }
        } else {
            Ran::Nothing
        }
    }

    /// The end of the rest of a sequence a label made its body: what it
    /// runs is what the sequence runs, so its calls stay those of the
    /// sequence.
    pub fn rest_ends(&mut self) {
        let place = self.place;
        self.log(Event::EndFunction { place });
        self.positions.function_ends();
    }

    /// The members not decided yet of a range of those leaned on.
    pub(crate) fn leaned(&self, start: u32, end: u32) -> &[Leaned] {
        &self.leans[start as usize..end as usize]
    }

    /// The branches of a `match` begin.
    pub fn branches_begin(&mut self) {
        self.log(Event::Branches);
    }

    pub fn branch_begins(&mut self) {
        self.log(Event::Branch);
    }

    /// The function of the join point `local` ended.
    pub fn join_function_ends(&mut self, local: Local) {
        self.log(Event::JoinEnds { local });
    }

    /// A call of the join point `local`.
    pub fn join_point_called(&mut self, local: Local) {
        self.log(Event::JoinCalled { local });
    }

    /// A branch no value reaches: of a constructor that does not fit or
    /// is never built, or a default that stands for none.
    pub fn unreached_branch_begins(&mut self) {
        self.log(Event::Branch);
        self.log(Event::Unreached);
    }

    /// A variable the branch in work learns the value of, which the
    /// rule has defined: the replay defines it again where the branch
    /// stands, since a class may be asked there.
    pub fn refined(&mut self, local: Local, value: Value) {
        self.log(Event::Refine { local, value });
    }

    /// How many constructors fit the type of a subject taken apart, once
    /// its rule knows.
    pub fn subject_fits(&mut self, subject: Option<u32>, fitting: u32) {
        if let Some(event) = subject
            && let Some(Event::EnterSubject {
                kind: SubjectKind::Taken { constructors, .. },
                ..
            }) = self.events.get_mut(event as usize)
        {
            *constructors = fitting;
        }
    }

    /// Says that the branch in work is the default branch of the
    /// subject taken apart.
    pub fn default_begins(&mut self, subject: Option<u32>) {
        let Some(event) = subject else {
            return;
        };
        self.log(Event::GivenBack { subject: event });
    }

    pub fn branch_ends(&mut self) {
        let place = self.place;
        self.log(Event::EndBranch { place });
    }

    pub fn branches_end(&mut self) {
        self.log(Event::EndBranches);
    }

    /// Forgets the log of a member that is given up.
    pub fn discard_count(&mut self) {
        self.declaring = false;
        self.clear_log();
        self.faults.clear();
        self.positions.restart();
        self.held.clear();
        self.whole_around.clear();
        self.new_values = 0;
        self.sequences_holding = 0;
        self.undecided.clear();
    }

    /// The reasons the replays since the last call found for a member to
    /// be an action, in the order of the log: for the member in work, or
    /// for the member named, whose function stood around the reason
    /// (`member_inside`).
    pub fn take_reasons(&mut self) -> Vec<(Option<Member>, Reason)> {
        self.replayed.take_reasons()
    }
}

impl CountKept {
    /// The calls typed in a statement that ends and bound nowhere that
    /// lean on members not decided yet stand where the statement does:
    /// each member is leaned on at `spot`, refused where the end of the
    /// block finds it an action, as a call that is no term is refused
    /// where the statement ends. O(those members).
    pub fn statement_leans(&mut self, spot: Spot) {
        for leaned in std::mem::take(&mut self.undecided) {
            self.lean(leaned, spot);
        }
    }

    /// Nothing runs at the top level (`language/syntax.md`, Definitions):
    /// a call that is no term in the value of a definition is refused by
    /// the replay where it stands, as anywhere no such call may stand
    /// (`replay/runs.rs`), and one that leans on members not decided yet
    /// leans on them here.
    pub fn nothing_runs_since(&mut self, mark: Raised) {
        match self.verdict_since(mark) {
            Verdict::NoTerm => {}
            Verdict::Undecided => {
                let place = self.place;
                for member in self.undecided_since(mark).to_vec() {
                    self.lean(member, place);
                }
            }
            Verdict::Term => {}
        }
        self.bound_since(mark);
    }

    /// Enters the position of the body of a function.
    pub fn enter_result(&mut self, type_: Value) {
        if self.positions.counted() {
            let place = self.place;
            self.push(Event::EnterResult { type_, place });
            let in_tracked = self.positions.in_tracked();
            self.flow(CountKept::result_standing(in_tracked, type_));
        } else {
            self.positions.enter_erased();
        }
    }

    pub fn called(
        &mut self,
        place: Spot,
        kind: Kind,
        verdict: Verdict,
        members: &[Leaned],
        (runs_action, runs): (bool, bool),
        instruction: Option<Instructed>,
    ) {
        match verdict {
            Verdict::NoTerm if !self.positions.counted() => {
                self.fault(FaultKind::NoTermWhereNothingRuns, None, None);
                self.faults.logged_last();
            }
            Verdict::NoTerm => self.new_values += 1,
            Verdict::Undecided if !self.positions.counted() => {
                if !self.position_here().read_back() {
                    for &member in members {
                        self.lean(member, place);
                    }
                }
            }
            Verdict::Undecided => {
                self.undecided.extend_from_slice(members);
                let start = self.leans.len() as u32;
                self.leans.extend_from_slice(members);
                let end = self.leans.len() as u32;
                self.log(Event::Leans { start, end, place });
            }
            Verdict::Term => {}
        }
        let no_term = verdict == Verdict::NoTerm;
        let erased = kind == Kind::Erased;
        let checked = kind == Kind::Checked;
        // An observation runs nothing, and the atomic region places it.
        let observes = matches!(
            instruction,
            Some(Instructed::Named(Instruction::Observation, _))
        );
        if erased || no_term || checked || runs || observes {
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

    /// Tells whoever runs the rules that what stands here is refused
    /// where a member not decided yet is an action.
    pub fn lean_here(&mut self, leaned: Leaned) {
        let place = self.place;
        self.lean(leaned, place);
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait LogForRules<'s> {
    /// Closes the record of a walk taken up later and stands the count
    /// where it stood before. O(1) beside the parts it closes.
    fn count_resumed(&mut self, resumed: CountResumed);

    /// How many calls that are no term are typed and not bound: a mark
    /// for `verdict_since` and `bound_since`. O(1).
    #[must_use]
    fn raised(&self) -> Raised;

    /// What a walk taken up typed and did not bind, made in the attempt
    /// open now. O(1).
    fn walk_gave(
        &mut self,
        verdict: Verdict,
        members: Vec<Leaned>,
        new_value_stands: bool,
    ) -> WalkGave;

    /// Refuses a subject that gives a new value: a value a rule looks at
    /// has a name (`language/syntax.md`, Blocks).
    fn names_its_value(&self, subject: &Subject) -> Result<(), Wrong>;

    /// The value of a definition begins: it stands in a position of its
    /// own, where a function may have keys, and nothing runs at the top
    /// level (`definition_ends`).
    fn definition_begins(&mut self, type_: Value) -> DefinitionBegun;

    /// Opens a bracket of a driver (`Driver`). O(1).
    fn bracket_opens(&mut self) -> Opened;

    /// Closes a bracket: whether it was open still, which it is unless an
    /// attempt given up inside it took back its opening. A bracket that
    /// closes on another check than it opened on, which its code put in
    /// the place of the one lent, closes nothing, and that check stands
    /// in a bracket from then on (`bracket_open`). O(1).
    fn bracket_closes(&mut self, opened: Opened) -> bool;

    /// A mention of a local, at the rule of a variable that stands in
    /// `environment`: where a lambda is open around it, the local was made
    /// before the innermost began, and it stands in no type position, it
    /// is a capture, erased or not, judged when the member is whole.
    fn captured(&mut self, local: Local, environment: crate::value::Environment);

    /// The type of the body of the lambda opened last, under its binders.
    fn lambda_result(&mut self, result: Value);

    /// Enters the position of a part given to a binder.
    fn enter_held(&mut self, type_: Value, mark: Option<Class>, to: Given) -> Result<(), Wrong>;

    /// A value the checker finds, an unknown of type `type_`, stands here
    /// for what the source wrote as `_` or left out: refused where the
    /// program asks a value here, at once where the class is known and
    /// at the replay where it waits (`Obligation::Found`).
    ///
    /// # Errors
    ///
    /// What reading the class of the type refuses.
    fn found_here(&mut self, unknown: Unknown, type_: Value, found: FoundFor) -> Result<(), Wrong>;

    /// Opens a record of its own for a part (`Check::part`), which is
    /// read only where `stands` places it, or where the engine places it
    /// early, for one walked where its rule asked it. O(1).
    fn apart_begins(&mut self, where_asked: bool) -> Apart;

    /// Closes the record `apart_begins` opened: the events written in
    /// it, none where an attempt given up took back its opening. O(1).
    fn apart_ends(&mut self, apart: Apart) -> Option<Logged>;

    /// A local a rule bound, with the mark of its binder; `inside` is the
    /// subject it is a field of, and `field` the number of the field.
    fn bound(&mut self, local: Local, mark: Option<Class>, inside: Option<u32>, field: u32);

    /// A name a sequence binds to a value, with the mark of its binder:
    /// `entered` is where the position of the value was entered, so that
    /// the name is closed where its value is.
    fn bound_to(&mut self, local: Local, mark: Option<Class>, entered: Entry);

    /// A local whose value the checker computes: a key, a binder whose
    /// type is a sort or a family of types of a function that runs, or a
    /// constant of a sequence (`language/values.md`, Constants and
    /// keys). It is closed, and has the class of its type.
    fn bound_constant(&mut self, local: Local);

    /// Enters the position of a part the checker computes, of a type.
    /// Where it stands where code runs, what it computes to is asked at
    /// the replay (`constant.rs`); `constant_ends` gives it.
    fn enter_constant(&mut self, type_: Value, computes: Computes) -> Entry;

    fn bound_out_of(
        &mut self,
        local: Local,
        mark: Option<Class>,
        at: (Option<u32>, u32),
        from: Value,
    );

    /// The value of a definition at the top level, where a mention of
    /// the static cell stood at it (`stood`): the static cell there is a
    /// cell only where it is called. Its name alone, `f = static;`, would
    /// make cells wherever `f` is called, where no mention of the cell is
    /// refused, and is refused here. The value is read for the call as it
    /// stands, never computed: a definition that mentions no static cell
    /// at its value is not read at all. O(1).
    fn definition_computed(&mut self, value: Value, stood: bool);

    fn mention_local(&mut self, local: Local) -> Value;

    /// `join` says the function is that of a join point: its body may
    /// read what is around it, but no value used once (`join.rs`).
    fn function_begins(
        &mut self,
        kind: Kinded<Unknown>,
        framed: Framed,
        main: Option<Option<Global>>,
    ) -> FunctionMark;

    /// The end of a path whose value is of a type: where no constructor of
    /// it can be built, control never reaches it (rule 5 of Rules), and
    /// what the path leaves is excused.
    fn value_ends_path(&mut self, type_: Value);

    /// Asks what a rule owes of a class: now where the class is known, at
    /// the replay where it waits on an unknown, and when the block ends
    /// where it reads a `type` that lacks constructors.
    fn oblige(&mut self, obligation: Obligation) -> Result<(), Wrong>;

    /// Judges now what a term read aside owed of classes since `mark`,
    /// before the reading is taken back: the term is given to an open
    /// entry, so it stands in the block, and what its rules ask holds of
    /// it as the facts about levels it asked do (`give_checked`). A fault
    /// logged since refuses, and so does an obligation that judges one
    /// now, or that reads a `type` lacking constructors, since nothing
    /// keeps it past the reading. The answer is an unknown one of them
    /// waits on, where one does: whoever gave the term asks again once
    /// that is known. O(what was logged since).
    ///
    /// # Errors
    ///
    /// The fault, and `Given::Type` for an obligation not final.
    fn owed_since(&mut self, mark: Owing) -> Rule<Option<Unknown>>;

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
    fn kind_of(
        &mut self,
        binders: Vec<(Option<Class>, Value)>,
        result: Value,
    ) -> Rule<Kinded<Unknown>>;

    /// The kind a term holds, for a rule that branches on it.
    fn kind_value(&mut self, kind: Kinded<Unknown>) -> Rule<Kind>;

    /// The kind of a telescope as a term holds it: stated, or the
    /// unknown that stands for it.
    ///
    /// # Errors
    ///
    /// For a telescope of no function and no function type.
    fn kind_written(&self, telescope: &Telescope) -> Result<Kinded<Unknown>, Wrong>;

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
    fn kinds_owed(&mut self) -> Rule<()>;

    /// Takes a `Began` where a part is bound, or as unused: refused where
    /// it was made in an attempt given up, where one made after it is
    /// open still, or where the subject it was made of was taken. O(1).
    ///
    /// # Errors
    ///
    /// `Misplaced` where it is refused.
    fn began_taken(&mut self, began: &Began) -> Result<(), Wrong>;

    /// Asks, now that the block is whole, what the rules owed of a class
    /// that read a `type` that lacked constructors, and answers what is
    /// refused.
    ///
    /// # Errors
    ///
    /// The bound of the check, and a type no typed term has.
    fn settle_owed(&mut self) -> Result<Faults<'s>, Wrong>;
}

impl<'s> LogForRules<'s> for Counting<'_, 's> {
    fn count_resumed(&mut self, resumed: CountResumed) {
        if let Some((_, record)) = resumed.splice {
            self.count.writing.pop();
            self.parts_closed();
            self.count.close(record);
        }
        let count = &mut self.count;
        count.positions.resumed(resumed.positions);
        count.main = resumed.main;
        count.place = resumed.place;
        count.lambda = resumed.lambda;
    }

    fn raised(&self) -> Raised {
        Raised {
            new: self.count.new_values,
            undecided: self.count.undecided.len() as u32,
            attempt: self.work.attempt_now(),
            captures: self.count.captures.len() as u32,
        }
    }

    fn walk_gave(
        &mut self,
        verdict: Verdict,
        members: Vec<Leaned>,
        new_value_stands: bool,
    ) -> WalkGave {
        self.count.walks_unsaid += 1;
        WalkGave::new(verdict, members, self.work.attempt_now(), new_value_stands)
    }

    fn names_its_value(&self, subject: &Subject) -> Result<(), Wrong> {
        self.work.alive(subject.2)?;
        match self.count.verdict_since(subject.1) {
            // Where no such call may stand it is refused as one where
            // nothing runs, and this rests on that.
            Verdict::NoTerm if !self.count.position_here().new_value_stands() => Ok(()),
            Verdict::NoTerm => Err(Wrong::NewValueInsideExpression),
            Verdict::Term | Verdict::Undecided => Ok(()),
        }
    }

    fn definition_begins(&mut self, type_: Value) -> DefinitionBegun {
        let entry = self.enter_constant(type_, Computes::WhereFree);
        let mark = self.raised();
        let around = self.count.definition.replace(self.count.positions.depth());
        DefinitionBegun {
            entry,
            mark,
            around,
            type_,
        }
    }

    fn bracket_opens(&mut self) -> Opened {
        self.count.brackets += 1;
        Opened(self.count.brackets - 1, self.work.identity())
    }

    fn bracket_closes(&mut self, opened: Opened) -> bool {
        if opened.1 != self.work.identity() {
            self.count.replaced = true;
            return false;
        }
        let open = self.count.brackets == opened.0 + 1;
        if open {
            self.count.brackets -= 1;
        }
        open
    }

    fn captured(&mut self, local: Local, environment: crate::value::Environment) {
        let Some(lambda) = self.count.innermost_lambda() else {
            return;
        };
        if self.count.position_here().in_type() || local.made_since(lambda.locals) {
            return;
        }
        self.count.captures.push(Capture {
            local,
            path: Vec::new(),
            place: self.count.place,
            environment,
            refinement: self.machine.region().refined(),
            kind: lambda.kind,
            result: lambda.result,
        });
    }

    fn lambda_result(&mut self, result: Value) {
        if let Some(lambda) = self
            .count
            .lambda
            .and_then(|number| self.count.lambdas.get_mut(number as usize))
        {
            lambda.result = Some(result);
        }
    }

    fn enter_held(&mut self, type_: Value, mark: Option<Class>, to: Given) -> Result<(), Wrong> {
        if self.count.positions.counted() {
            let in_tracked = self.count.positions.in_tracked();
            // Where the class of the value around waits, it is held alone
            // here; the replay asks again once it is known.
            let enclosing = match self.enclosing(self.count.positions.innermost(), to) {
                Ok(held) => held,
                Err(Refusal::Stuck(_)) => Held::Linear,
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            };
            let standing = match self.held_standing(in_tracked, enclosing, type_, mark, to) {
                Ok(standing) => standing.map(|(standing, _)| standing),
                Err(Refusal::Stuck(_)) => Some(Standing::Held {
                    type_,
                    mark,
                    inside: to.held_inside(in_tracked, enclosing),
                }),
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            };
            if let Some(standing) = standing {
                self.count.push(Event::EnterHeld { type_, mark, to });
                self.count.flow(standing);
                return Ok(());
            }
        }
        self.count.positions.enter_erased();
        Ok(())
    }

    fn found_here(&mut self, unknown: Unknown, type_: Value, found: FoundFor) -> Result<(), Wrong> {
        let Some(standing) = self.count.position_here().standing() else {
            return Ok(());
        };
        self.oblige(Obligation::Found {
            standing,
            type_,
            found,
            unknown,
        })
    }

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

    fn bound(&mut self, local: Local, mark: Option<Class>, inside: Option<u32>, field: u32) {
        self.bound_from(local, mark, (inside, field), None, None);
    }

    fn bound_to(&mut self, local: Local, mark: Option<Class>, entered: Entry) {
        self.bound_from(local, mark, (None, 0), None, entered.0);
    }

    // tidy(decides origin_constant): the maker: a binder the checker computes
    // tidy(decides positions_here): the binding logs whether it stands where the checker computes,
    // which the replay reads of it and not of where it stands
    fn bound_constant(&mut self, local: Local) {
        let place = self.count.place;
        let origin = if !self.count.positions.counted() {
            Origin::Bound(Holding::Erased)
        } else {
            Origin::Constant
        };
        self.machine.values().set_origin(local, origin);
        let refined = self.machine.region().refined();
        let computed = self.count.positions.here().computed();
        self.count.log(Event::Bind {
            local,
            mark: None,
            inside: None,
            field: 0,
            value: None,
            place,
            refined,
            computed,
        });
    }

    fn enter_constant(&mut self, type_: Value, computes: Computes) -> Entry {
        if !self.count.positions.counted() {
            self.count.positions.enter_erased();
            return Entry(None);
        }
        // Where the class of the type waits, the replay reads it.
        let computes = self.computes_of(type_, computes).unwrap_or(computes);
        let entry = Entry(Some(self.count.events.len() as u32));
        let place = self.count.place;
        self.count.push(Event::EnterConstant {
            type_,
            value: None,
            computes,
            place,
        });
        self.count.flow(Standing::Constant {
            computes,
            type_: Some(type_),
        });
        entry
    }

    fn bound_out_of(
        &mut self,
        local: Local,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Value,
    ) {
        self.bound_from(local, mark, (inside, field), Some(from), None);
    }

    fn definition_computed(&mut self, value: Value, stood: bool) {
        if stood && !matches!(self.converting().static_called(value), Ok(Some(_))) {
            self.count.fault(FaultKind::StaticElsewhere, None, None);
        }
    }

    fn mention_local(&mut self, local: Local) -> Value {
        let place = self.count.place;
        self.count.log(Event::Use { local, place });
        self.machine.region()[local].type_()
    }

    fn function_begins(
        &mut self,
        kind: Kinded<Unknown>,
        framed: Framed,
        main: Option<Option<Global>>,
    ) -> FunctionMark {
        // A tracked function emits no code, so its type is `ghost` and a
        // position may erase it; yet a value of it is called where code
        // runs and moves tokens, so its body counts them wherever it
        // stands (`language/theory.md`, Three kinds of function). One
        // whose kind is not found yet is logged too, and the replay
        // erases its body where it is not tracked.
        let erased = self.count.positions.function_begins(kind);
        self.count.log(Event::Function {
            kind,
            framed,
            erased: erased > 0,
        });
        // A lambda captures; the function of a join point is code of the
        // one around it.
        let lambda = framed == Framed::Function;
        if lambda {
            // A lambda that stands in a type is in that type position
            // whole, so it captures nothing (`language/syntax.md`, What no
            // lambda captures).
            let types = self.count.positions.lambda_opens();
            let around = self.count.lambda;
            let open = self
                .count
                .innermost_lambda()
                .map_or(0, |lambda| lambda.open)
                + 1;
            self.count.lambda = Some(self.count.lambdas.len() as u32);
            self.count.lambdas.push(Lambda {
                locals: self.machine.region().locals_made(),
                kind,
                result: None,
                types,
                around,
                open,
            });
        }
        // A join point is code of the function around it, and leaves
        // what it leaves; any other function is the body of `main` or
        // none.
        let around_main = self.count.main;
        if framed == Framed::Function {
            self.count.main = main;
        }
        FunctionMark {
            around_main,
            surely: self.count.acted,
            leans: self.count.leans.len() as u32,
            raised: self.raised(),
            lambda,
        }
    }

    fn value_ends_path(&mut self, type_: Value) {
        if matches!(
            self.converting().built(type_),
            Ok(luminus_conversion::built::Built::Never)
        ) {
            self.count.log(Event::Unreached);
        }
    }

    fn oblige(&mut self, obligation: Obligation) -> Result<(), Wrong> {
        let place = self.count.place;
        if self.count.declaring {
            self.count.push(Event::Oblige(obligation, place));
            return Ok(());
        }
        match self.judge_whole(obligation) {
            Ok(Some(None)) => Ok(()),
            Ok(Some(Some(kind))) => {
                self.count.faults.obligation_fault(place, kind, &obligation);
                self.count.faults.logged_last();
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

    fn owed_since(&mut self, mark: Owing) -> Rule<Option<Unknown>> {
        if let Some(fault) = self.count.faults.since(mark.faults) {
            return Err(Wrong::Fault(fault.kind).into());
        }
        let waiting = self.count.events.get(mark.events..).unwrap_or_default();
        let owed = self.count.owed.get(mark.owed..).unwrap_or_default();
        let obligations: Vec<Obligation> = waiting
            .iter()
            .filter_map(|event| match event {
                Event::Oblige(obligation, _) => Some(*obligation),
                Event::Nothing
                | Event::Holding
                | Event::HoldsNothing
                | Event::EnterHeld { .. }
                | Event::EnterResult { .. }
                | Event::EnterConstant { .. }
                | Event::EnterSubject { .. }
                | Event::Leave
                | Event::Bind { .. }
                | Event::Use { .. }
                | Event::Begins
                | Event::MayNotEnd { .. }
                | Event::Front { .. }
                | Event::EndFront
                | Event::ErasedMention { .. }
                | Event::Copy { .. }
                | Event::Call { .. }
                | Event::Look { .. }
                | Event::Reason(_)
                | Event::Member(_)
                | Event::EndMember
                | Event::Leans { .. }
                | Event::Function { .. }
                | Event::EndFunction { .. }
                | Event::Branches
                | Event::Branch
                | Event::Unreached
                | Event::JoinEnds { .. }
                | Event::JoinCalled { .. }
                | Event::GivenBack { .. }
                | Event::Refine { .. }
                | Event::EndBranch { .. }
                | Event::EndBranches
                | Event::Part { .. } => None,
            })
            .chain(owed.iter().map(|(obligation, _)| *obligation))
            .collect();
        let mut waits = None;
        for obligation in obligations {
            match self.judge_whole(obligation) {
                Ok(Some(None)) => {}
                Ok(Some(Some(kind))) => return Err(Wrong::Fault(kind).into()),
                Ok(None) => return Err(Wrong::Given(luminus_work::run::Given::Type).into()),
                Err(Refusal::Stuck(unknown)) => waits = waits.or(Some(unknown)),
                Err(refusal) => return Err(refusal),
            }
        }
        Ok(waits)
    }

    fn kind_of(
        &mut self,
        binders: Vec<(Option<Class>, Value)>,
        result: Value,
    ) -> Rule<Kinded<Unknown>> {
        let (found, not_final) = self.kind_judged(&binders, result);
        if let (Ok(kind), false) = (&found, not_final) {
            return Ok(Kinded::Is(*kind));
        }
        let unknown = self.writer.kind_unknown();
        self.kind_entry_made(unknown);
        let question = KindQuestion {
            unknown,
            binders,
            result,
            refined: self.converting().refinement(),
        };
        self.kind_kept(question, found, not_final)?;
        Ok(Kinded::Waits(unknown))
    }

    fn kind_value(&mut self, kind: Kinded<Unknown>) -> Rule<Kind> {
        let unknown = match kind {
            Kinded::Is(kind) => return Ok(kind),
            Kinded::Waits(unknown) => unknown,
        };
        match self.converting().kind_standing(unknown) {
            Some(luminus_values::value::Standing::Final(kind)) => Ok(kind),
            Some(luminus_values::value::Standing::Least(_)) | None => Err(Refusal::Stuck(unknown)),
        }
    }

    fn kind_written(&self, telescope: &Telescope) -> Result<Kinded<Unknown>, Wrong> {
        match telescope.kind() {
            Some(kind) => Ok(Kinded::Is(kind)),
            None => {
                let closure = self.machine.region()[telescope.closure()];
                Ok(self.machine.shape(self.writer, closure)?.0)
            }
        }
    }

    fn kinds_owed(&mut self) -> Rule<()> {
        let mut owed = std::mem::take(&mut self.count.owed_kinds);
        // What the turns read of classes tells nothing to what is read
        // around them.
        let turns = self.answered(|check| -> Rule<()> {
            // A kind only rises, so each turn but the last raises one.
            for _ in 0..=owed.len() {
                let mut rose = false;
                for kind in &mut owed {
                    let found = check.converting().kind_found(
                        &kind.question.binders,
                        kind.question.result,
                        false,
                    )?;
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

    fn began_taken(&mut self, began: &Began) -> Result<(), Wrong> {
        self.work.alive(began.2)?;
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

    fn settle_owed(&mut self) -> Result<Faults<'s>, Wrong> {
        for (obligation, at) in std::mem::take(&mut self.count.owed) {
            match self.judge(obligation) {
                Ok(None) => {}
                Ok(Some(kind)) => self.count.faults.obligation_fault(at, kind, &obligation),
                Err(Refusal::Stuck(_)) => {
                    self.count.faults.fault_at(at, FaultKind::Waits, None, None)
                }
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            }
        }
        Ok(self.count.faults.take_found())
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait LogReadsForRules {
    /// Where the count stands in the source: the spot an event logged now
    /// blames. O(1).
    fn count_place(&self) -> Spot;

    /// Where the count stood at an entry made under a lambda, none for
    /// any other. The entries are kept in the order made, which is the
    /// order of their numbers. O(log the entries kept).
    fn entry_stood(&self, unknown: Unknown) -> Option<CountStood>;

    /// How many captures are noted: a point to take those noted after.
    /// O(1).
    fn captures_noted(&self) -> usize;

    /// The captures noted since `noted`. O(those).
    fn captures_since(&self, noted: usize) -> Vec<Capture>;

    /// Whether what was typed since a mark holds a call that is no term
    /// and is not bound: it gives a new value, it does where a member not
    /// decided yet is an action, or it is a term. O(1).
    #[must_use]
    fn verdict_since(&self, mark: Raised) -> Verdict;

    /// The members not decided yet that the calls typed since a mark
    /// lean on.
    #[must_use]
    fn undecided_since(&self, mark: Raised) -> &[Leaned];

    /// Whether the part walked now is the whole value of the definition
    /// in work. O(1).
    fn at_value_of_definition(&self) -> bool;

    /// Whether what is taken now is held by the definition in work
    /// (`holds.rs`): its value, or the result of the function that is
    /// its value, and what a branch or the end of a sequence there
    /// gives, which enter no position of their own. O(1).
    fn held_here(&self) -> bool;

    /// Marks the positions entered so far, for `hold_here`. O(1).
    fn positions_entered(&self) -> u32;

    /// Whether a mention of a local where the walk stands may be a
    /// capture (`captured`): a lambda is open around the walk and no type
    /// stands around. O(1).
    fn may_capture_here(&self) -> bool;

    /// How much the log holds: what a reader of a walk compares before
    /// and after it, to tell that the walk logged nothing (`LoggedSoFar`).
    /// O(1).
    fn logged_so_far(&self) -> LoggedSoFar;

    /// The position what is walked now stands in, for the stamp of a
    /// typed term. O(1).
    fn position(&self) -> Position;

    /// Where the next event of the log goes: a statement that binds a
    /// value takes it before it enters the position of the value.
    fn entry(&self) -> Entry;

    /// Whether a mention of the static cell stood at the value of a
    /// definition since the event `start`, the first of that value. O(1).
    fn static_at_value_since(&self, start: Option<u32>) -> bool;

    /// Whether a mention of the static cell stood at the value of a
    /// definition of what the log holds. O(1).
    fn static_at_value(&self) -> bool;

    /// The rule of a variable: it has the type of its binder, and it is
    /// used where it stands.
    /// Where the function in work is the body of `main`, the first thread
    /// its `Mask` names; none elsewhere, where nothing may be left.
    /// O(1).
    fn main_in_work(&self) -> Option<Option<Global>>;

    /// Whether a call here is compiled where its callee runs
    /// (`language/values.md`, Keys): it stands where code runs, which the
    /// positions around say. A value held `ghost` by the class of its type
    /// alone is no position where nothing is compiled. Nothing in the body
    /// of a tracked function or of a function the checker runs is
    /// compiled. A tracked callee, which emits no code, is told by where
    /// its arguments go (`Given::tracked_binder`). O(1).
    fn compiled_here(&self) -> bool;

    /// Whether a value the checker computed leaves its memory here
    /// (`language/values.md`, The checker's memory): it stands where it
    /// is counted, in code that runs or in a tracked function, whose
    /// tokens code takes, and in no computation of the checker. The one
    /// place that says where the checker's memory ends: an address or a
    /// token of it may stand only where this says no. O(1).
    fn leaves_the_checker(&self) -> bool;

    /// Where what a reading owes of classes stands now, to judge with
    /// `owed_since`. O(1).
    fn owing_now(&self) -> Owing;

    /// Whether a sequence that holds what may not end is walked, and
    /// whether a new value was named, since the member began: what its
    /// end reads. O(1).
    fn holding_and_new(&self) -> (bool, bool);

    /// Whether a bracket of a driver is open (`Driver`), or the check was
    /// put in the place of another inside one. O(1).
    fn bracket_open(&self) -> bool;
}

impl LogReadsForRules for CountKept {
    fn count_place(&self) -> Spot {
        self.place
    }

    fn entry_stood(&self, unknown: Unknown) -> Option<CountStood> {
        let stood = &self.entries_stood;
        stood
            .binary_search_by_key(&unknown.index(), |(made, _)| made.index())
            .ok()
            .map(|at| stood[at].1)
    }

    fn captures_noted(&self) -> usize {
        self.captures.len()
    }

    fn captures_since(&self, noted: usize) -> Vec<Capture> {
        self.captures.get(noted..).unwrap_or_default().to_vec()
    }

    fn verdict_since(&self, mark: Raised) -> Verdict {
        if self.new_values > mark.new {
            Verdict::NoTerm
        } else if self.undecided.len() as u32 > mark.undecided {
            Verdict::Undecided
        } else {
            Verdict::Term
        }
    }

    fn undecided_since(&self, mark: Raised) -> &[Leaned] {
        self.undecided
            .get(mark.undecided as usize..)
            .unwrap_or_default()
    }

    fn at_value_of_definition(&self) -> bool {
        self.definition == Some(self.positions.depth())
    }

    fn held_here(&self) -> bool {
        if !self.positions.counted() || self.positions.in_tracked() {
            return false;
        }
        self.at_value_of_definition() || self.held.contains(&self.positions.serial())
    }

    fn positions_entered(&self) -> u32 {
        self.positions.serials()
    }

    fn may_capture_here(&self) -> bool {
        self.innermost_lambda().is_some() && !self.position_here().in_type()
    }

    fn logged_so_far(&self) -> LoggedSoFar {
        LoggedSoFar {
            events: self.events.len(),
            lambdas: self.lambdas.len(),
            captures: self.captures.len(),
        }
    }

    fn position(&self) -> Position {
        if !self.positions.counted() {
            return Position::Erased;
        }
        Position::Counted(self.positions.serial())
    }

    fn entry(&self) -> Entry {
        Entry((self.positions.counted()).then_some(self.events.len() as u32))
    }

    fn static_at_value_since(&self, start: Option<u32>) -> bool {
        let Some(start) = start else {
            return false;
        };
        self.statics_at_value.last().is_some_and(|&at| at > start)
    }

    fn static_at_value(&self) -> bool {
        !self.statics_at_value.is_empty()
    }

    fn main_in_work(&self) -> Option<Option<Global>> {
        self.main
    }

    fn compiled_here(&self) -> bool {
        self.position_here().compiled()
    }

    fn leaves_the_checker(&self) -> bool {
        self.position_here().leaves_the_checker()
    }

    fn owing_now(&self) -> Owing {
        Owing {
            faults: self.faults.count(),
            events: self.events.len(),
            owed: self.owed.len(),
        }
    }

    fn holding_and_new(&self) -> (bool, bool) {
        (self.sequences_holding > 0, self.new_values > 0)
    }

    fn bracket_open(&self) -> bool {
        self.brackets > 0 || self.replaced
    }
}
