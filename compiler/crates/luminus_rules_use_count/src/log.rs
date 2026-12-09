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
//! **What a path used.** The search asks it inside the statement in
//! work, often inside a part not placed yet: one bound in front of its
//! statement once it is walked, a scrutinee whose rows choose where it
//! stands, or an operand whose rule is chosen after it is typed. The
//! search's driver answers (`replay/search.rs`): it runs the engine over
//! the log past what is finished, reading a part not placed yet where
//! the engine would place it, and goes back on the engine's trail. The
//! answer steers a search, which the replay checks
//! (`paths/questions.rs`).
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
//! **Its files.** This file holds the types of the log and what the count
//! keeps (`CountKept`); its methods are in the files of `log/`, which
//! read its fields: what makes, lends, marks and takes back what the
//! count keeps (`kept.rs`), the events the walk writes (`writes.rs`),
//! what the walk asks of conversion where it stands (`counting.rs`), what
//! the rules above the count call (`rules.rs`), and where the walk stands
//! (`position.rs`), a part of its own.
//!
//! Time: O(1) for each event logged; a subject taken costs the subjects
//! asked after it and still open; a question of the
//! path costs the uses of its local (`spent`). Space: one event for each
//! part written in a counted position, each use by its local, and each
//! subject open.

use crate::action::ActionForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::BuiltForRules;
use luminus_rules_conversion::rules_only::ClassForRules;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::KindsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_terms::Unknown;
use luminus_terms::{Class, ConstructorNumber, Instruction, Kind, Kinded, Member};

use crate::action::{FunctionMark, Ran, Reason};
use crate::evaluate::Kinding;
use crate::here::{Here, Standing};
use crate::layer::Counting;
use crate::memos::CountMemos;
use crate::value::{Global, Holding, ListItems, Local, Mention, Origin, RigidNode, Value};
use luminus_rules_block_in_work::entries::Leaned;
use luminus_rules_block_in_work::entries::Verdict;
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{KindQuestion, Refusal, Wrong};
use luminus_rules_conversion::class::{Answered, Held};
use luminus_rules_conversion::layer::Aside;
use luminus_rules_conversion::telescope::Telescope;
use luminus_structures::Set;

use crate::faults::Fault;

mod counting;
mod kept;
mod position;
mod rules;
mod writes;

mod walk_left;

pub use rules::{LogForRules, LogReadsForRules};
pub use walk_left::WalkLeft;

/// What a value the checker finds stands for in the source: a `_` it
/// wrote, or a binder a call leaves out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FoundFor {
    Hole,
    LeftOut,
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
pub struct Opened(u32, luminus_rules_block_in_work::kept::Identity);

/// A record opened for a part walked apart, and where its events begin.
#[derive(Debug)]
pub struct Apart {
    record: u32,
    start: u32,
    opened: Opened,
}

/// Where a statement of the sequence in work began: the event that marks
/// it in the log, where something is counted (`Check::statement_depth`),
/// how many erased positions stood around it, how many locals the
/// region held then, and how many calls not bound, and members they lean
/// on, stood raised then. Only `statement_depth` makes one, for one
/// statement: it is not `Copy`, so a driver gives it to the frame of the
/// statement it marks, and copies it only out of that frame
/// (`Check::in_front`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StatementDepth(
    pub(crate) Option<u32>,
    u32,
    crate::value::LocalsMade,
    (u32, u32),
);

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
    /// A constructor a `match` gives no branch is never built (rule 5 of
    /// Rules), where what that read is only the least so far of the
    /// block in work: a member declared ahead, or a definition whose
    /// cycle is not whole (`built.rs`). It is asked again where the
    /// block is whole, and anything but `Never` there wants the branch.
    Unbuilt {
        former: RigidNode,
        number: ConstructorNumber,
        constructor: Mention,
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
            Self::CalledThrough { .. } | Self::Unbuilt { .. } => None,
        }
    }

    /// The fault of the obligation where it fails, blaming `place`: with
    /// the type it was owed of, and the unknown a value found stands for.
    pub(crate) fn fault_at(&self, place: Spot, kind: FaultKind) -> Fault {
        Fault {
            kind,
            local: None,
            path: Vec::new(),
            place,
            other: None,
            stuck: None,
            type_: self.type_(),
            found: if let Self::Found { unknown, .. } = *self {
                Some(unknown)
            } else {
                None
            },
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
        /// Where the parts its value reads began, where they were walked
        /// before it: the arguments of a call that stands as its value
        /// (`constant_of_call`).
        since: Option<u32>,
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
    /// The last event of `within` when it opened: one walked where its
    /// rule asked it stands after it (`where_asked`).
    after: u32,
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
    /// Its stamp, from the stamps of the events: a record taken back and
    /// made again in its place has another (`search.rs`).
    made: u32,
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
    fn opened(within: u32, after: u32, where_asked: bool, erased: bool, made: u32) -> Self {
        Self {
            first: NONE,
            last: NONE,
            within,
            after,
            stands: Stands::Open,
            open: true,
            where_asked,
            erased,
            early: false,
            made,
        }
    }

    /// The member's record, which is open until the member is whole.
    const MEMBER: Self = Self {
        first: NONE,
        last: NONE,
        within: 0,
        after: NONE,
        stands: Stands::Open,
        open: true,
        where_asked: true,
        erased: false,
        early: false,
        made: 0,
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
    /// Where the walk stands (`log/position.rs`).
    walk: position::WalkPosition,
    /// What the walk and the replay refuse (`faults.rs`).
    faults: crate::faults::Faults,
    /// Each statement bound in front in work, innermost last
    /// (`Check::in_front`).
    fronts: Vec<InFront>,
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
    /// The answers the search's choices rest on, for the replay to check
    /// (`paths/questions.rs`), which a cut of the log takes back by their
    /// stamps.
    answers: crate::paths::answers::Answers,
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
/// body stands outside of, the lambda around it, how many are open
/// inside it, itself among them, and whether a walk taken up later
/// stands in it, a part that waits or an entry made there, whose walk
/// may capture through it once its walk is over.
#[derive(Clone, Copy, Debug)]
struct Lambda {
    locals: crate::value::LocalsMade,
    kind: Kinded<Unknown>,
    result: Option<Value>,
    types: crate::here::LambdaTypes,
    around: Option<u32>,
    open: u32,
    waited: bool,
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

/// How much the log holds where a walk begins: its events, the lambdas
/// begun and the captures noted, which `CountKept::logged_since` reads
/// after the walk.
#[derive(Clone, Copy, Debug)]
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
    walk: position::WalkPosition,
    faults: crate::faults::FaultsMark,
    fronts: Vec<InFront>,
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
    built_at: Option<usize>,
    whole_around: Vec<bool>,
    replayed: crate::replay::ReplayedMark,
    declaring: bool,
    owed_kinds: usize,
    owed: usize,
    lambdas: usize,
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

impl Default for CountKept {
    fn default() -> Self {
        Self::new()
    }
}

/// Where the count stood at a mark: its log, what it kept of the bodies
/// it read, and the leans noted.
pub struct CountKeptMark {
    log: CountMark,
    memos: crate::memos::CountMemosMark,
    leans_at: usize,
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
    walk: position::WalkStood,
}

impl CountStood {
    /// The `Part` event that stands for the part in the log, none where
    /// it is erased.
    pub fn stands_at(&self) -> Option<u32> {
        self.splice.map(|(part, _)| part)
    }
}

/// What the statement a part walked later stood in had raised there: the
/// calls that are no term typed and not bound, and the members not
/// decided yet they lean on (`CountKept::raised_stood`). The walk taken
/// up stands there again for them, as it does in the bodies and under
/// the refinement it stood in: what a later statement raised is not read
/// by the subjects of the statement the walk stood in, and what the walk
/// raises is told to that statement alone, by what it gave (`WalkGave`).
#[derive(Clone, Debug)]
pub struct RaisedStood {
    new_values: u32,
    undecided: Vec<Leaned>,
}

/// A statement bound in front in work (`CountKept::front_begins`). It
/// stands where its statement began: the positions entered between the
/// two events are set aside while it is written, and a part walked later
/// in it stands, for the calls not bound, where its statement began,
/// with what the statement in front raised since (`raised_stood`).
#[derive(Clone, Copy, Debug)]
struct InFront {
    /// The event its statement began at.
    began: u32,
    /// Its own `Event::Front`.
    front: u32,
    /// How many calls not bound and members they lean on stood where its
    /// statement began.
    beginning: (u32, u32),
    /// How many stood where the statement in front began.
    at_front: (u32, u32),
}

/// What the count stood in before a walk taken up later, to stand in
/// again once it ends (`Counting::count_resumes`): where the walk was
/// taken up, and what the statement there had raised.
pub struct CountResumed {
    walk: position::WalkPosition,
    splice: Option<(u32, u32)>,
    around: RaisedStood,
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
