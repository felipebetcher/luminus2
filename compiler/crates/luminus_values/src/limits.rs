//! The bounds a check runs within, and the tuning, which changes how it
//! runs and no answer. A bound only refuses: past one the answer is
//! that the check stopped (`Wrong::Bound`).
//!
//! What evaluation refuses is a `Wrong`: a bound passed, a term that is
//! not what its rule wrote, or a member read that is not declared. The
//! rules refuse more, and read these as theirs.

use luminus_structures::Stacks;

/// What evaluation refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wrong {
    /// A bound of the check was passed.
    Bound(Budget),
    /// A term or a value is not what its rule made it: no rule wrote it.
    Malformed,
    /// A member read is not declared yet.
    Undeclared,
}

impl Wrong {
    /// What the levels refuse, as evaluation refuses it. A level refused
    /// is the rules' to say; here it is malformed.
    #[must_use]
    pub fn of_levels(wrong: luminus_levels::Wrong) -> Self {
        match wrong {
            luminus_levels::Wrong::Malformed | luminus_levels::Wrong::Level => Self::Malformed,
            luminus_levels::Wrong::Steps => Self::Bound(Budget::Steps),
            luminus_levels::Wrong::Stack => Self::Bound(Budget::Stack),
        }
    }
}

/// One budget of the run (`language/errors.md`, Limits): a field of
/// `Limits`, and a name the command sets it by. Passing one is LUS9002,
/// and the diagnostic names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Budget {
    /// `Limits::steps`.
    Steps,
    /// `Limits::stack`.
    Stack,
    /// `Limits::space`.
    Space,
    /// `Limits::unfoldings`.
    Unfoldings,
    /// `Limits::operations`.
    Operations,
    /// `Limits::merges`.
    Merges,
    /// `Limits::splits`.
    Splits,
}

impl Budget {
    /// Every budget, in the order of the fields of `Limits`.
    pub const ALL: [Self; 7] = [
        Self::Steps,
        Self::Stack,
        Self::Space,
        Self::Unfoldings,
        Self::Operations,
        Self::Merges,
        Self::Splits,
    ];

    /// The name the command sets it by: `--budget steps=N`.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Steps => "steps",
            Self::Stack => "stack",
            Self::Space => "space",
            Self::Unfoldings => "unfoldings",
            Self::Operations => "operations",
            Self::Merges => "merges",
            Self::Splits => "splits",
        }
    }

    /// The budget of a name, where there is one.
    #[must_use]
    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|budget| budget.name() == name)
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
    /// on what stays out of the scope. A quote past it is refused.
    pub unfoldings: u32,
    /// The operations on the words of its numbers the arithmetic makes
    /// for one goal and every goal asked while it is, proof by cases
    /// included (`luminus_decide`, `simplex.rs`, `Tableau::operations`):
    /// what a pivot costs grows with its numbers and rows, so a count of
    /// pivots bounds no time.
    pub operations: u64,
    /// The merges the closure of decided equality makes for one goal
    /// (`luminus_decide`, `closure.rs`), and the instances of the rules
    /// with a condition one search of it tries (`luminus_checker`,
    /// `conditional.rs`).
    pub merges: u64,
    /// The branches a proof by cases of decided equality makes for one
    /// goal, at every depth (`luminus_checker`, `equality.rs`).
    pub splits: u32,
    /// How the check runs. It is no bound: no answer depends on it.
    pub tuning: Tuning,
}

impl Limits {
    /// The value of a budget.
    #[must_use]
    pub fn of(&self, budget: Budget) -> u64 {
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

/// The order what a solution woke is taken up in: a step that waited on
/// an unknown is asked again once the unknown is solved, and no answer
/// depends on the order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Woken {
    /// The last woken first, so a step taken up nests under the one that
    /// woke it.
    #[default]
    LastFirst,
    /// The first woken first.
    FirstFirst,
    /// Held until the statement around it ends, outside an attempt, and
    /// then the first woken first: a step that meets an unknown waits for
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
    /// A member mentioned under one reading is one value (`evaluate.rs`,
    /// `member`). Off, each mention evaluated is a new neutral or rigid.
    pub mentions: bool,
    /// A term a rule asks in an environment is its one value, the
    /// suspension an argument of it is (`Region::suspended`), and the
    /// machine reads that suspension where a subject it reads at once
    /// has one (`evaluate.rs`, One value of a term). Off, a rule's term
    /// is evaluated again where it is asked, and the machine enters each
    /// subject. A term read twice as an argument is one suspension either
    /// way: the reading of numbers rests on it (`reading.rs`).
    pub values: bool,
    /// Two values found one are read again as one (`Region::pairs`).
    pub pairs: bool,
    /// The type found for a term is read again (`Region::types`).
    pub types: bool,
    /// The type found for a value that waits is read again
    /// (`Region::neutral_types`).
    pub neutral_types: bool,
    /// What an elimination gave on the weak head of what it eliminates is
    /// read again (`Region::through`).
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
    /// before either is opened (`convert.rs`, `single`). Off, they are
    /// compared by their parts, and by their type where the parts differ.
    pub single: bool,
    /// A neutral found to open no further is not opened again while
    /// nothing it read changed (`Region::stuck`).
    pub stuck: bool,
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
