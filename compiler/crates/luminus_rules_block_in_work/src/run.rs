//! What a rule answers, and the bounds a check runs within.
//!
//! tidy(costless): types: what a rule answers and the limits of a check

use luminus_structures::Stacks;
use luminus_terms::Unknown;
pub use luminus_values::limits::Budget;
use luminus_values::limits::{Bounds, Shortcut};
use std::fmt::Debug;

use crate::value::Value;

/// The question of the kind of a function type that states none
/// (`log.rs`, `kind_of`), kept while the classes it reads wait: the
/// unknown that stands for the kind, the mark and the type of each
/// binder, and the result.
#[derive(Clone, Debug)]
pub struct KindQuestion {
    pub unknown: Unknown,
    pub binders: Vec<(Option<luminus_terms::Class>, Value)>,
    pub result: Value,
    /// The refinement in force where it was asked, under which it is
    /// asked again (`Check::kind_asked`).
    pub refined: Option<crate::value::Refinement>,
}

impl KindQuestion {
    /// The unknown that stands for the kind asked.
    pub fn unknown(&self) -> Unknown {
        self.unknown
    }
}

/// A type found and the type expected that do not fit (`Refusal::Differs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Differ {
    pub found: Value,
    pub expected: Value,
    /// Where the two differ at a value stuck on a member that failed, the
    /// evidence that its error was said: whoever blames the refusal says
    /// nothing of its own.
    pub failed: Option<luminus_terms::Failed>,
}

/// Why a rule refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wrong {
    /// The check passed this budget. Nothing is accepted at the bound.
    Bound(Budget),
    /// A term that no typed term reduces to: a variable with no binder, a
    /// call of what is no function, a `match` on what is no constructor.
    /// It holds the rule that read it so.
    Malformed(luminus_universe_levels::Malformed),
    /// A mention of a member that is not declared where it is read.
    Undeclared,
    /// A typed part given to a rule in another place than the one it
    /// was made for. A fault of whoever drives the rule: no term is
    /// wrong. A `Typed` is a value the driver holds across its own code,
    /// and where it is taken is a position of the walk, which no type
    /// names; so each place is checked where the part is taken:
    /// - in another position of the count of uses than the one the rule
    ///   entered for it, a part made with no walk of its own
    ///   (`typed.rs`, `take_place`), or kept twice where it was counted
    ///   (`Check::again`);
    /// - under other binders than those it was written under: an unknown
    ///   filled (`Check::fill_unknown`), a type given a function
    ///   (`Check::function_of`), a statement written in front
    ///   (`scope.rs`, `statement_term`), a statement reserved in front
    ///   settled (`Check::settle_reserved`), a binding set aside
    ///   (`Check::decide_late`);
    /// - with the events of a walk apart not placed, to fill an unknown
    ///   (`Check::fill_unknown`);
    /// - taken elsewhere than where the replay placed it early, or given
    ///   up after it was (`replay.rs`, `settle`).
    Misplaced,
    /// A part walked that no rule took and none gave up: its events
    /// would be counted nowhere while its term may stand in the block
    /// (`log.rs`, `part_dropped`). A fault of whoever drives the rules:
    /// no term is wrong. A `Typed` that carries a record is dropped by
    /// the driver as any value is: Rust has no type a value must be
    /// consumed of, and the term it holds may stand in the block through
    /// its value, which a solution writes back, so dropping it does not
    /// drop what is owed.
    PartDropped,
    /// A member settled while a bracket is open (`log.rs`, `Driver`):
    /// by the driver's code inside it, which is given the check, or after
    /// an attempt given up opened again one closed since, where a
    /// checkpoint made inside the bracket was taken back outside it. The
    /// events logged inside stand where nothing placed them yet. A fault
    /// of whoever drives the rules: no term is wrong.
    LeftOpen,
    /// A constant of the definition, which each copy is given
    /// (`Check::is_constant`), that the replay finds no closed binder
    /// (`replay/closed.rs`): every constant is closed, and the two
    /// answers disagree. A fault of the rules: no term is wrong.
    ConstantNotClosed,
    /// A block mentions a block the rules did not admit.
    NotAdmitted,
    /// A statement of the block failed, and left a member that stands
    /// for nothing (`Check::failed`), or a check that keeps no levels
    /// ends: the block is not admitted.
    Failed,
    /// A call inside a cycle of calls is not smaller by the lists the
    /// block states, or a member of the cycle is mentioned and not
    /// called (`termination.rs`).
    Recursion,
    /// A definition the block states ends holds an `unbounded` loop, or
    /// mentions one it states may not end (`termination.rs`).
    MayNotEnd,
    /// What a block states of where its members were written does not
    /// hold together: a body written after its cycle was closed.
    Position,
    /// The type found is not the type expected.
    Mismatch,
    /// A value a proposer applied a member or a function to is not of
    /// the type of its binder (`writer/applied.rs`): a fault of whoever
    /// proposed it, a goal or a value no rule types.
    Unfitted,
    /// A decided hole whose goal is no goal form, or whose certificate
    /// does not refute what its goal and its hypotheses read
    /// (`decided.rs`).
    NotRefuted,
    /// A form of evidence holds a part its rule did not read: a
    /// hypothesis no step of its certificate names, a fact no part of
    /// its judgment's walk is answered by, a proof that related values
    /// give one value where the `match` owes none (`asked.rs`).
    Unread,
    NotAType,
    NotAFunction,
    /// A call gives more or fewer arguments than the function has binders.
    ArgumentCount,
    /// A function stands where no function type is expected.
    FunctionUnexpected,
    /// A function binds more or fewer names than its type.
    BinderCount,
    /// A function is not of the kind of its type.
    Kind,
    /// A binder of a function does not have the mark its type gives it.
    Mark,
    /// A key out of its place (`language/values.md`, What is chosen at
    /// compile time): on a function that is not the whole value of a
    /// definition, on a field of a tuple type, or of a type that names a
    /// binder before it that runs. Or a binder that is not one where the
    /// function type has one, or one where it has none.
    KeyOutOfPlace,
    /// A copy a definition of the block demands owes what it does not
    /// give at its values (`copies.rs`): a constant stuck, a binder with
    /// no layout, a binder erased that a declared function takes, or what
    /// does not cross to C.
    CopyFails(crate::run::CopyStopped),
    /// An instance binder of a cycle of the block is given an argument
    /// that grows from a binder it reaches again (`copies.rs`,
    /// `Cycles`): the cycle would make copies without end. Where the
    /// argument is given.
    InstanceGrows(Spot),
    /// The scrutinee of a `match` is not of a `type`.
    NotAnInductive,
    /// The value in a cell a `match` on its address reads is not a name,
    /// a path or a constructor: no branch could say which constructor
    /// the cell holds.
    UnnamedInCell,
    /// The branches of a `match` are not in the order of the
    /// constructors of the type, or name none of them.
    BranchCount,
    /// A constructor that fits the type of the scrutinee has no branch:
    /// its number.
    MissingBranch(luminus_terms::ConstructorNumber),
    /// The type a branch states for a hypothesis is not the `Equal` of
    /// the equation its unification left.
    HypothesisType,
    /// The constructor of a statement that takes a value apart does not
    /// fit the type of the value.
    NeverFits,
    /// A sequence that takes a value apart stands where no type is
    /// expected of it.
    SequenceUnexpected,
    /// A type of the block stands where it may not in a field of a
    /// constructor: not strictly positive, or in an index.
    Positivity,
    /// A field of a `type` whose type mentions a former of its thread
    /// (`language/concurrency.md`, Masks).
    OfItsThreadStored,
    /// A branch binds more or fewer names than the constructor has fields.
    FieldCount,
    /// A tuple stands where no tuple type is expected.
    TupleUnexpected,
    /// A value is taken apart by its fields, and its type is neither a
    /// tuple type nor a `type` of one constructor.
    /// The address of a field that has no cell: one erased or
    /// `tracked` (`language/memory.md`, A record in a cell).
    NoCell,
    /// The `field` of a call of `outer` is in normal form no address of
    /// a field (`language/memory.md`, The record of a field).
    NotAFieldAddress,
    /// The type an address of a field states is not the cell of the
    /// field (`luminus_rules_typing`, `fields.rs`).
    CellType,
    /// A view of an address of no some-type, at values not of its
    /// binders or at a type stated that is not the value's at them, or a
    /// move of a view whose two accesses are not one cell at the view
    /// (`luminus_rules_typing`, `views.rs`).
    View,
    /// A cut whose pieces are not what the cut of its access gives, or
    /// of a content that is no constructor of `Content` (`luminus_rules_typing`,
    /// `cut_and_mend.rs`).
    Cut,
    /// A mend whose pieces are not what the cut of its content gives, a
    /// token not the one the shell names, or a content changed below the
    /// whole (`luminus_rules_typing`, `cut_and_mend.rs`).
    Mend,
    /// A tag read through a token that is no access or shell at a cell
    /// holding the value read, or through a shell whose tag a field may
    /// cover (`tags.rs`).
    Tag,
    NotARecord,
    /// A `match` on a value whose type has eta: it is taken apart by its
    /// fields.
    RecordMatched,
    /// The type of a former does not end in a sort.
    FormerType,
    /// The result a constructor writes is not its `type` at the
    /// constructor's own leading binders (`language/syntax.md`, Inductive
    /// types), with the two where the rule has them.
    ConstructorResult,
    /// A member is stated to give a proof, and the result of its type is
    /// not known to be a proposition.
    ProofNotShown,
    /// A member stated to be a name the rules know has not the shape
    /// the rule reads (`known.rs`).
    KnownShape,
    /// The walk of a judgment of memory the rules trust to prove its
    /// definition holds at a type where the definition computes otherwise
    /// (`Converting::definition_agrees`): a fault of the rules, refused
    /// where it would be trusted.
    JudgedAgainstDefinition,
    /// An erased call whose callee was an unknown where it ended was
    /// filled with `held`, which stands only on a value in hand, and no
    /// program can name (`Typing::take_mentions`): a fault of the rules.
    HeldThroughUnknown,
    /// A number stands at a type that is neither the `Natural` nor an
    /// integer type of a closed sign and width.
    NoNumber,
    /// A number is not a value of its integer type.
    DoesNotFit,
    /// A number written where a `Part` is expected is not above zero.
    PartNotAboveZero,
    /// A content asked forgotten in its cell is not of class `free`: a
    /// value used once, or none of the program, cannot die in its cell.
    NotForgettable,
    /// The type of `main` is none of the three a program may run.
    WrongMain,
    /// A local bound where it is counted is written where nothing is
    /// counted: nothing runs there, so the write changes nothing after it.
    ErasedWriteToOuter,
    /// A list stands where no `List` is expected.
    ListUnexpected,
    /// A lemma a block states it reads a rule of computation from
    /// states none, or is no member of another block (`rules_of_computation.rs`).
    NoRule,
    /// A rule asked a member of the library by a row that a role of the
    /// run answers, and no member before the block answers it: its
    /// declaration is later in its module, failed, or was not given
    /// (`stated.rs`, `RowsInForce::member`).
    Unanswered,
    /// A rule asked a member of the library by a row, and the block
    /// states a mention of another member than the row answers, or one
    /// where no member answers (`known.rs`, `stated_read`).
    NotStatedAsRead,
    /// A definition that is stated to be no action has a reason to be
    /// one (`action.rs`).
    ActionNotStated,
    /// A definition is stated to be an action, and nothing it mentions
    /// where it runs shows it at its rank.
    ActionNotWitnessed,
    /// A part a rule looks at, or gives to a binder, holds a call that is
    /// no term: what such a call gives has a name, bound by a statement.
    NewValueInsideExpression,
    /// A fact about universe levels that does not hold: it closes a
    /// cycle, or the block does not state it (`level.rs`,
    /// `luminus_universe_levels`).
    Level,
    /// An open entry was not given a value (`entries.rs`, `Check::fill_entry`,
    /// `give_checked`).
    Given(Given),
    /// The classes or the count of uses refuse (`log.rs`).
    Fault(FaultKind),
}

/// Why an open entry is not given a value (`Check::fill_entry`,
/// `give_checked`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Given {
    /// It is no open entry of a type: none was made, it is the kind of a
    /// function type, or it was made in an attempt given up.
    NotOpen,
    /// It was given a value already.
    Twice,
    /// The value reads a binder opened after the entry was made.
    OutOfScope,
    /// The value is not of the entry's type, read in the entry's scope.
    Type,
}

/// Why a rule gives no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// It waits on this unknown.
    Stuck(Unknown),
    Wrong(Wrong),
    /// A type found that does not fit the type expected, with the two:
    /// `Mismatch`, or `Unfitted` where the checker built the value. The
    /// one place a fit refuses gives them (`Check::fitted_after`), and a
    /// part given back for a cast carries them (`Mismatched`), so whoever
    /// blames the refusal names them.
    Differs(Wrong, Differ),
}

impl Refusal {
    /// The same refusal of a value the checker built and gave a binder:
    /// a mismatch is `Unfitted`, with the two types where it has them.
    #[must_use]
    pub fn unfitted(self) -> Self {
        match self {
            Self::Wrong(Wrong::Mismatch) => Self::Wrong(Wrong::Unfitted),
            Self::Differs(Wrong::Mismatch, differ) => Self::Differs(Wrong::Unfitted, differ),
            refusal @ (Self::Stuck(_) | Self::Wrong(_) | Self::Differs(..)) => refusal,
        }
    }

    /// The same refusal with no value of the region: the two types a
    /// mismatch carries are dropped. What leaves an attempt given up is
    /// bare, since the values the attempt made are released.
    #[must_use]
    pub fn bare(self) -> Self {
        match self {
            Self::Differs(wrong, _) => Self::Wrong(wrong),
            refusal @ (Self::Stuck(_) | Self::Wrong(_)) => refusal,
        }
    }

    /// The refusal of a rule asked of values that hold no unknown not
    /// solved, as a `Wrong`: a wait there is malformed.
    #[must_use]
    pub fn where_nothing_waits(self) -> Wrong {
        match self {
            Self::Wrong(wrong) | Self::Differs(wrong, _) => wrong,
            Self::Stuck(_) => Wrong::malformed(),
        }
    }

    /// Whether it is a mismatch, with its two types or none.
    pub fn is_mismatch(&self) -> bool {
        matches!(
            self,
            Self::Wrong(Wrong::Mismatch) | Self::Differs(Wrong::Mismatch, _)
        )
    }
}

impl From<luminus_values::limits::Wrong> for Refusal {
    fn from(wrong: luminus_values::limits::Wrong) -> Self {
        Self::Wrong(wrong.into())
    }
}

impl From<Wrong> for Refusal {
    fn from(wrong: Wrong) -> Self {
        Self::Wrong(wrong)
    }
}

impl Wrong {
    /// `Malformed`, refused where the caller stands. O(1).
    #[must_use]
    #[track_caller]
    #[inline]
    pub fn malformed() -> Self {
        Self::Malformed(luminus_universe_levels::Malformed::here())
    }

    /// What the levels refuse, as a rule refuses it.
    pub fn of_levels(wrong: luminus_universe_levels::Wrong) -> Self {
        match wrong {
            luminus_universe_levels::Wrong::Malformed(malformed) => Self::Malformed(malformed),
            luminus_universe_levels::Wrong::Steps => Self::Bound(Budget::Steps),
            luminus_universe_levels::Wrong::Stack => Self::Bound(Budget::Stack),
            luminus_universe_levels::Wrong::Level => Self::Level,
        }
    }
}

impl From<luminus_values::limits::Wrong> for Wrong {
    fn from(wrong: luminus_values::limits::Wrong) -> Self {
        match wrong {
            luminus_values::limits::Wrong::Bound(budget) => Self::Bound(budget),
            luminus_values::limits::Wrong::Malformed(malformed) => Self::Malformed(malformed),
            luminus_values::limits::Wrong::Undeclared => Self::Undeclared,
        }
    }
}

/// The bounds of one check, and how it runs within them. A bound only
/// refuses: no answer depends on one, and none depends on the tuning.
/// Each bound is a budget of the run (`Budget`), spent on one definition
/// at a time: a definition marked `budget(n)` is checked within `n`
/// times each (`Limits::times`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The steps of evaluation and of conversion.
    pub steps: u64,
    /// The bytes of stack the walks of the check may grow to, beyond the
    /// stack of the thread it began on
    /// (`luminus_structures::GrowingStack`). A walk that nests once for
    /// each level of a term or of a value is refused past it.
    pub stack: usize,
    /// The bytes of values the region of the check and the stack of the
    /// machine may hold once what nothing reaches is dropped
    /// (`collect.rs`). It is asked while the machine runs.
    pub space: usize,
    /// How many definitions a value written back may open one inside
    /// another to leave a scope (`writer/quote.rs`): where a local out of
    /// the scope stands under a call, the call is opened, and opening may
    /// meet another such call, without end where a definition recurses
    /// on what stays out of the scope. A quote past it is refused. It also
    /// bounds how many readings of one `type` a walk of a type holds open,
    /// one inside another (`luminus_rules_conversion`, `types/walk.rs`).
    pub unfoldings: u32,
    /// The operations on the words of its numbers the arithmetic makes
    /// for one goal and every goal asked while it is, proof by cases
    /// included (`luminus_decision_procedures`, `simplex.rs`, `Tableau::operations`):
    /// what a pivot costs grows with its numbers and rows, so a count of
    /// pivots bounds no time.
    pub operations: u64,
    /// The merges the closure of decided equality makes for one goal
    /// (`luminus_decision_procedures`, `closure.rs`), and the instances of the rules
    /// with a condition one search of it tries (`luminus_checker_theories`,
    /// `conditional.rs`).
    pub merges: u64,
    /// The branches a proof by cases of decided equality makes for one
    /// goal, at every depth (`luminus_checker_theories`, `equality/`).
    pub splits: u32,
    /// How the check runs. It is no bound: no answer depends on it.
    pub tuning: Tuning,
}

impl Limits {
    /// The value of a budget.
    #[must_use]
    fn of(&self, budget: Budget) -> u64 {
        match budget {
            Budget::Steps => self.steps,
            Budget::Stack => u64::try_from(self.stack).unwrap_or(u64::MAX),
            Budget::Space => u64::try_from(self.space).unwrap_or(u64::MAX),
            Budget::Unfoldings => u64::from(self.unfoldings),
            Budget::Operations => self.operations,
            Budget::Merges => self.merges,
            Budget::Splits => u64::from(self.splits),
        }
    }

    /// The same limits with a budget set to `value`, or to the most its
    /// field holds.
    #[must_use]
    pub fn with(mut self, budget: Budget, value: u64) -> Self {
        let size = |value: u64| usize::try_from(value).unwrap_or(usize::MAX);
        let small = |value: u64| u32::try_from(value).unwrap_or(u32::MAX);
        match budget {
            Budget::Steps => self.steps = value,
            Budget::Stack => self.stack = size(value),
            Budget::Space => self.space = size(value),
            Budget::Unfoldings => self.unfoldings = small(value),
            Budget::Operations => self.operations = value,
            Budget::Merges => self.merges = value,
            Budget::Splits => self.splits = small(value),
        }
        self
    }

    /// Each budget `factor` times, or the most its field holds: those of
    /// a definition marked `budget(factor)` (`language/syntax.md`,
    /// Definitions).
    #[must_use]
    pub fn times(self, factor: u64) -> Self {
        Budget::ALL.into_iter().fold(self, |limits, budget| {
            limits.with(budget, limits.of(budget).saturating_mul(factor))
        })
    }
}

/// What changes the work of a check and none of its answers. The tests
/// run each program with every field at its extremes, and compare.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tuning {
    /// When a collection runs.
    pub collection: Collection,
    /// Which shortcuts the rules take.
    pub shortcuts: Shortcuts,
    /// The sizes the stacks of a walk start from.
    pub stacks: Stacks,
    /// The order whoever runs the rules with unknowns takes up what a
    /// solution woke in.
    pub woken: Woken,
    /// When whoever runs the rules with unknowns replays the count.
    pub replayed: Replayed,
    /// Whether whoever runs the rules reads the events of a form against
    /// the order of the text, and says a fault where one comes out of it.
    pub events: Events,
}

/// Whether the checker reads the events of a form against the order the
/// text gives them (`luminus_checker_state`, `events.rs`). Read, it says
/// a fault of the compiler where one comes out of that order, and
/// changes no answer: a program that passes passes either way.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Events {
    /// Nothing is logged.
    #[default]
    Unread,
    /// Each event is logged and read against the text's order.
    Read,
}

/// When the checker replays the count of a definition: the engine
/// reads each event once either way, in the order of the source, so no
/// answer depends on it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Replayed {
    /// Each statement of a sequence the definition is, once it is
    /// finished, and the rest once the definition is whole.
    #[default]
    AtEachStatement,
    /// The whole definition, once it is whole.
    Whole,
}

/// When what a solution woke is taken up: a step that waited on an
/// unknown is asked again once the unknown is solved, and no answer
/// depends on when. Which is taken first is not the run's: the steps are
/// taken in the order written (`luminus_checker_state`, `unknowns.rs`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Woken {
    /// At the next drain, as soon as the step may go on.
    #[default]
    AtOnce,
    /// Held until the statement or the part around it ends, outside an
    /// attempt: a step that meets an unknown waits for
    /// it, and none is taken up early to keep a rule from meeting one.
    /// Held to the end of the definition instead, it would leave a
    /// signature open where its body is read, which needs it whole, as
    /// Lean and Agda finish a header before its body.
    AtStatementEnd,
}

/// The shortcuts of the rules, each of which saves work and changes no
/// answer: with one off, the rule takes the plain path it stands for.
/// Each is read at the one place it is taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shortcuts {
    /// What is kept by its key alone is read again: what a term reads,
    /// whether a member is an action by its type, whether a `type` needs
    /// a tag, the binders a function type calls through, the positions of
    /// a member skipped by conversion, and what the checker keeps
    /// across steps of its walk. Off, each is found again where it is
    /// asked. What is shared rather than answered (the instance of a
    /// path, the level of a site) is not a shortcut.
    pub kept: bool,
    /// A member mentioned under one reading is one value (`luminus_values`, `eliminate.rs`,
    /// `member`). Off, each mention evaluated is a new neutral or rigid.
    pub mentions: bool,
    /// A term a rule asks in an environment is its one value, the
    /// suspension an argument of it is (`Nodes::suspended`), and the
    /// machine reads that suspension where a subject it reads at once
    /// has one (`luminus_values`, `machine.rs`, One value of a term). Off, a rule's term
    /// is evaluated again where it is asked, and the machine enters each
    /// subject. A term read twice as an argument is one suspension either
    /// way: the reading of numbers rests on it (`luminus_rules_conversion`, `reader.rs`).
    pub values: bool,
    /// Two values found one are read again as one (`Region::pairs`).
    pub pairs: bool,
    /// The type found for a term is read again (`Region::types`).
    pub types: bool,
    /// The type found for a value that waits is read again
    /// (`Region::neutral_types`).
    pub neutral_types: bool,
    /// What an elimination gave on the weak head of what it eliminates is
    /// read again (`KeptAnswers::through`).
    pub through: bool,
    /// What the walk of a type found, its class among them, is read
    /// again (`Region::walked`).
    pub walked: bool,
    /// A call of a function the rules compute and the block defines is
    /// computed in binary on closed numbers (`numbers.rs`). Off, the
    /// definition answers. A function computed with no definition is
    /// computed either way, and each is still read as a head of the
    /// arithmetic of conversion: those are rules, and no shortcut.
    pub computing: bool,
    /// Two values known to be of a proposition or a token type are equal
    /// before either is opened (`luminus_rules_conversion`, `one_value.rs`, `single`). Off, they are
    /// compared by their parts, and by their type where the parts differ.
    pub single: bool,
    /// A neutral found to open no further is not opened again while
    /// nothing it read changed (`KeptAnswers::stuck`).
    pub stuck: bool,
    /// The head conversion compares a value that holds a case at, and
    /// whether it is a `match` that waits, is read again
    /// (`luminus_rules_conversion`, `opened.rs`, `compared_head`).
    pub compared_heads: bool,
    /// A call of a declared member computed, or found to compute nothing,
    /// is read again by the shape of the call (`luminus_rules_conversion`,
    /// `equation.rs`, `called_value`). Off, it is computed again wherever
    /// it is opened.
    pub called: bool,
    /// The answer of a condition of a rule, proved or refuted at a level
    /// of the search, is read again by the parts and branches below it
    /// (`luminus_checker_goals`, `conditions_kept.rs`). Off, each
    /// condition is asked where it is met.
    pub conditions: bool,
    /// The linear form of a value conversion reads as a number is read
    /// again, and two are compared by finding their atoms
    /// (`luminus_rules_conversion`, `linear_forms.rs`). Off, each
    /// comparison reads both values again, with no form kept.
    pub linear_forms: bool,
    /// The hypotheses a goal of decided arithmetic is given stay read for
    /// the next goal of its question, which reads only those after the
    /// prefix the two share (`luminus_checker_goals`,
    /// `hypotheses_read.rs`). Off, each goal reads its hypotheses from
    /// nothing.
    pub hypotheses: bool,
}

impl Shortcuts {
    /// Every shortcut taken.
    pub const ALL: Self = Self {
        kept: true,
        mentions: true,
        values: true,
        pairs: true,
        types: true,
        neutral_types: true,
        through: true,
        walked: true,
        computing: true,
        single: true,
        stuck: true,
        compared_heads: true,
        called: true,
        conditions: true,
        linear_forms: true,
        hypotheses: true,
    };
    /// None taken.
    pub const NONE: Self = Self {
        kept: false,
        mentions: false,
        values: false,
        pairs: false,
        types: false,
        neutral_types: false,
        through: false,
        walked: false,
        computing: false,
        single: false,
        stuck: false,
        compared_heads: false,
        called: false,
        conditions: false,
        linear_forms: false,
        hypotheses: false,
    };
}

impl Default for Shortcuts {
    fn default() -> Self {
        Self::ALL
    }
}
/// When what a run of the machine made and nothing reaches is dropped
/// (`collect.rs`). With both numbers at zero a collection runs at every
/// turn of the machine, which is how the tests show that no rule holds
/// a value a collection moves. `during` changes no answer, the bound of
/// space included: that bound is asked at fixed turns and after a
/// collection. `after` says how much a run may leave that nothing
/// reaches, which the check then holds to its end, so the bound of
/// space is said for one `after`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Collection {
    /// During a run: once the run made this many nodes, and four times
    /// what the collection before left, so the passes of a run that
    /// frees little cost a part of what it made.
    pub during: usize,
    /// At the end of a run: where the run made more nodes than this.
    pub after: usize,
}

impl Default for Collection {
    fn default() -> Self {
        Self {
            during: 1 << 16,
            after: 1 << 8,
        }
    }
}

impl Default for Limits {
    /// Two gigabytes of stack: what a term nested a hundred thousand
    /// levels takes at the largest level measured, 21 kilobytes in a
    /// build that is not optimized (a `match` inside a branch of a
    /// `match`, where a checker drives the rules).
    fn default() -> Self {
        Self {
            steps: 1 << 28,
            stack: 2 << 30,
            space: 16 << 30,
            unfoldings: 1 << 10,
            operations: 1 << 26,
            merges: 1_000_000,
            splits: 64,
            tuning: Tuning::default(),
        }
    }
}

impl Limits {
    /// What evaluation spends and how it runs, of these limits
    /// (`luminus_values`, `Bounds`).
    #[must_use]
    pub(crate) fn bounds(&self) -> Bounds {
        let shortcuts = self.tuning.shortcuts;
        let collection = self.tuning.collection;
        Bounds::new(
            (self.steps, self.stack, self.space),
            self.tuning.stacks,
            (collection.during, collection.after),
        )
        .with(Shortcut::Kept, shortcuts.kept)
        .with(Shortcut::Mentions, shortcuts.mentions)
        .with(Shortcut::Values, shortcuts.values)
        .with(Shortcut::Through, shortcuts.through)
        .with(Shortcut::Stuck, shortcuts.stuck)
        .with(Shortcut::Computing, shortcuts.computing)
    }
}

/// What a rule answers: its result, or why it refuses.
pub type Rule<T> = Result<T, Refusal>;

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
    /// A binder that runs is left out of its call, and the checker found
    /// it (`language/syntax.md`, Application, What is left out).
    LeftOutWhereItRuns,
    /// A `_` stands where the program asks a value (`language/syntax.md`,
    /// Application, Holes).
    HoleWhereItRuns,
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
    /// A `match` gives no branch to a constructor that can be built,
    /// which was known only once the block was whole (`Obligation`,
    /// `Unbuilt`).
    BranchOwed,
    /// A mark the type cannot have.
    MarkDoesNotFit,
    /// A `free type` with a field used once (`language/syntax.md`,
    /// Inductive types, The class of a `type`).
    FreeTypeFieldUsedOnce,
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
    /// The search's driver answered whether a slot was spent at a point
    /// otherwise than the replay reads it there (`luminus_rules_use_count`,
    /// `paths/questions.rs`, the certificate): a fault of the compiler.
    PathsParted,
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
    /// A constant of a type known to be used once: a constant is copied
    /// wherever it is read, into every call (`language/values.md`,
    /// Constants and keys).
    ConstantUsedOnce,
    /// `constant` before a type, where a value is written: the type
    /// `constant T` stands only at the head of the type of a binder or of
    /// a result (`language/values.md`, Constants and keys, Grammar).
    ConstantTypeOutOfPlace,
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
    /// An `unbounded` loop whose function carries no `Obligations` of its
    /// thread with nothing owed, which its entry and each call of its
    /// name take (`language/syntax.md`, May not end).
    UnboundedOwes,
    /// The static cell mentioned anywhere but as the whole value of a
    /// definition at the top level (`language/values.md`,
    /// `memory.static`).
    StaticElsewhere,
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
    /// something runs that is no operation on values, no resolution of a
    /// prophecy and no one atomic instruction: another call that runs, a
    /// second instruction,
    /// a loop; or a call that runs takes one (`language/concurrency.md`,
    /// Invariants). `other` is where the `Opened` was given.
    StepWhereOpened,
    /// A function type that runs takes or gives an `Opened`: only tracked
    /// functions pass one on.
    OpenedPassed,
    /// While the `Opened` of a `.Sequential(cells)` invariant is held, an
    /// instruction on memory is not a sequential one at one of `cells`.
    InstructionNotAdmitted,
    /// An observation of a wait stands where no atomic region holds, before
    /// the region's one instruction, or a second time for it
    /// (`language/concurrency.md`, A turn that waits).
    ObservationOutsideStep,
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

pub fn refusal<E: From<Refusal>>(wrong: Wrong) -> E {
    Refusal::Wrong(wrong).into()
}

/// Where the driver stands in what it walks, a number it gives
/// (`Check::at`): the count keeps it with what it logs, and gives it back
/// with each fault, lean and site. What the number names is the driver's:
/// the checker's packs a place of the source, and the driver of
/// a finished term gives none, zero.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Spot(pub u64);

/// What stops a copy, as a reason of a refusal names it
/// (`Wrong::CopyFails`): each is its own error (LUS2029, LUS6002,
/// LUS6008).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CopyStopped {
    Stuck,
    NoLayout,
    Erases,
}
