//! Who runs the rules, and what a rule answers.

use luminus_structures::Stacks;
use std::fmt::Debug;
use std::hash::Hash;

use std::sync::Arc;

use luminus_terms::{Block, Declaration, Import, Member, OneKind, Read, Site, Stating, Term};

use crate::rules::check::Check;
use crate::rules::convert::No;
use crate::rules::count::FaultKind;
use crate::rules::level::Level;
use crate::rules::rules_in_force::{Rules, Symbol};
use crate::rules::typed::Writing;
use crate::rules::undecided::{Blocked, Difference};
use crate::rules::value::{Environment, Instance, Value};

/// Who runs the rules: the kernel over a frozen block, or an elaborator
/// over the block it is writing, with its unknowns.
///
/// `'s` is how long the blocks a check reads are held.
pub trait Run<'s>: Sized {
    /// What an unknown is. The kernel's has no value.
    type Unknown: Copy + Eq + Ord + Hash + Debug;

    /// Where a use stands, for whoever writes an error: the kernel's has
    /// one value.
    type Place: Copy + Debug + Default;

    /// Where the terms of the block in work are read.
    type Root: Read<Unknown = Self::Unknown>;

    fn root(&self) -> &Self::Root;

    /// Who writes the node of each rule: the builder of the block in
    /// work, or `Reads` for a run over a finished block (`typed.rs`).
    type Writing: Writing<Unknown = Self::Unknown>;

    fn writing(&mut self) -> &mut Self::Writing;

    /// The level of the binder of a local in scope, for a run that
    /// writes the block in work: in the scope now, or in that of an
    /// unknown. None where it is not in scope there, and for a run that
    /// reads, whose terms say their variables. O(1).
    fn level_of(
        &self,
        _local: crate::rules::value::Local<Self::Unknown>,
        _seen_from: Option<Self::Unknown>,
    ) -> Option<u32> {
        None
    }

    /// A value written back as a term of the scope now, for a node a rule
    /// writes that states it (`Check::stated`). A run that reads writes
    /// none.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    /// `naming` holds locals the rule bound whose binders whoever runs
    /// the rules has not brought into its scope yet, each with the level
    /// of its binder.
    fn written_back(
        _check: &mut Check<'s, Self>,
        _value: Value<Self::Unknown>,
        _type_: Value<Self::Unknown>,
        _naming: &[(crate::rules::value::Local<Self::Unknown>, u32)],
    ) -> Result<Term, Refusal<Self::Unknown>> {
        Err(Wrong::Malformed.into())
    }

    /// The type of an unknown, for the kernel's driver run over a term of
    /// the block in work: none for a run that has no unknown.
    fn unknown_type(&self, _unknown: Self::Unknown) -> Option<Value<Self::Unknown>> {
        None
    }

    /// Told of a site the writer made for a sort or a mention, where it
    /// stands in the source.
    fn site_made(&mut self, _site: Site) {}

    /// Told of an unknown the writer made to stand for a term written
    /// under fewer binders, solved to it already (`Writing::raise`).
    fn made(&mut self, _unknown: Self::Unknown, _type_: Value<Self::Unknown>) {}

    /// The block and the member a slot of the imports of the block in work
    /// names.
    fn imported(&self, import: Import) -> (&'s Arc<Block>, Member);

    /// What a member of the block in work is, where a mention may read it.
    fn declared(&self, member: Member) -> Option<Declaration> {
        self.root().declaration(member)
    }

    /// The term an unknown was solved to, of the block in work, under the
    /// binders the unknown was made under.
    fn solution(&self, unknown: Self::Unknown) -> Option<Term>;

    /// Whether a definition of the block in work is an action; none
    /// where whoever writes the block has not decided yet. A rule then
    /// goes on as if it were none, and says where it leaned on that
    /// (`leans`, `Check::relied`).
    fn acts(&self, member: Member) -> Option<bool> {
        Some(self.root().acts(member).is_action())
    }

    /// Whether what a verdict leaned on makes the call a new value; none
    /// where it is not decided yet. A statement reserved in front is one
    /// once its part was walked and found to give a new value, or to lean
    /// on what is decided so. The kernel's run reserves none.
    fn decided(&self, leaned: crate::rules::action::Leaned<Self::Unknown>) -> Option<bool> {
        match leaned {
            crate::rules::action::Leaned::Member(member) => self.acts(member),
            crate::rules::action::Leaned::Reserved(_) => None,
        }
    }

    /// Whether the cycle of calls of a definition of the block in work
    /// is whole where the rules stand: its body and the bodies of all it
    /// mentions are written and seen to end (`termination.rs`). Only
    /// then does it unfold inside its block.
    fn whole(&self, member: Member) -> bool;

    /// Whether a `type` of the block in work has every constructor it
    /// will have. A run that writes the block answers no while the type
    /// is declared ahead or its constructors are being written: its
    /// class is then not final.
    fn former_whole(&self, _member: Member) -> bool {
        true
    }

    /// A new unknown to stand for the kind of a function type that is
    /// not found yet; none for who has no unknown, to whom every class
    /// is known where a function type is written.
    fn kind_unknown(&mut self) -> Option<Self::Unknown> {
        None
    }

    /// The answer of the one rule that asks a type found to fit a type
    /// expected (`Check::fits`): the two types where they differ, none
    /// where they fit or wait. The rule refuses with a bare `Mismatch`,
    /// so a run that writes errors keeps the two to name them where the
    /// refusal is blamed; the kernel's run keeps nothing.
    fn fitted(_check: &mut Check<'s, Self>, _differ: Option<Differ<Self::Unknown>>) {}

    /// Where the kernel's driver begins to walk a term of the block in
    /// work, before it reads it, with the type it is checked against: a
    /// run that tries alternatives of the term walks them here
    /// (`oracle/tries.rs`). Nothing for every other run.
    fn walks(
        _check: &mut Check<'s, Self>,
        _term: Term,
        _environment: Environment,
        _expected: Option<Value<Self::Unknown>>,
    ) {
    }

    /// The kind an unknown stands for, with whether it is final: one
    /// that is not is the least kind so far of a function type that
    /// reads a `type` of the block that lacks constructors. None while
    /// the classes it rests on wait on an unknown.
    fn kind_found(&self, _unknown: Self::Unknown) -> Option<(luminus_terms::Kind, bool)> {
        None
    }

    /// Told the kind an unknown stands for, and whether it is final.
    fn kind_stands(&mut self, _unknown: Self::Unknown, _kind: luminus_terms::Kind, _last: bool) {}

    /// Told that the kind an unknown stands for waits on `on`: the
    /// question is asked again (`Check::kind_asked`) once that one is
    /// solved.
    fn kind_waits(&mut self, _question: KindQuestion<Self::Unknown>, _on: Self::Unknown) {}

    /// Told that what stands at a place is refused where a member not
    /// decided yet is an action: a call of it where nothing runs. Only
    /// who answers `acts` with none is told.
    fn leans(&mut self, _leaned: crate::rules::action::Leaned<Self::Unknown>, _place: Self::Place) {
    }

    /// Told each time a rule reads a part of a member of another block.
    /// Every such read goes through here, so whoever keeps what a block
    /// read of the others keeps it from this.
    fn read(&self, _block: &'s Arc<Block>, _member: Member, _part: Part) {}

    /// The rules of computation in force for the block in work that
    /// hold those on a head; none where no rule is in force on it. The
    /// rules on a head are all stated in the file of the head
    /// (`language/theory.md`, Rules of computation), so whoever runs the
    /// rules for a file finds them by the head and merges nothing.
    fn rules(&self, _head: Symbol) -> Option<&'s Rules> {
        None
    }

    /// Whether any rule of computation may be in force: where none is,
    /// no stuck call is looked at.
    fn any_rules(&self) -> bool {
        false
    }

    /// The address every check names the block in work by, once it is
    /// frozen and shared; zero for a block still being written, which no
    /// rule names.
    fn address(&self) -> usize {
        0
    }

    /// Asked for the mention, in the block in work, of the member it
    /// states it read beside its terms (`Block::rules`) in the role
    /// `stating` of the member `member` of `block`: the lemma of a rule
    /// of computation about to read a call, whose two sides are read
    /// under that mention; what reads the number of an integer of a
    /// fixed type (`equality.rs`); `from_bits` (`floats.rs`); a word of
    /// `rep` (`rep.rs`); a fraction type and its laws (`reading.rs`);
    /// `layout`, which names no member (`named` none, `copies.rs`). The
    /// rule checks what it is given (`Check::stated`). None where the
    /// block states no such mention, and the rule that asked then reads
    /// less.
    fn stated(
        &mut self,
        _stating: Stating,
        _named: Option<(&'s Arc<Block>, Member)>,
    ) -> Option<Term> {
        None
    }

    /// Asked whether `lower + steps <= upper` holds between two levels,
    /// none being the lowest level (`level.rs`). The kernel looks the fact
    /// up in what the block states; whoever records the levels of a block
    /// keeps it, and answers no where it closes a cycle. Whoever keeps no
    /// level answers yes.
    ///
    /// # Errors
    ///
    /// What reading the path of a level refuses.
    fn fact(
        _check: &mut Check<'s, Self>,
        _lower: Option<Level>,
        _steps: u32,
        _upper: Option<Level>,
    ) -> Result<bool, Wrong> {
        Ok(true)
    }

    /// Asked whether two mentions of `member`, which read two instances,
    /// are one mention: their levels are then equal, or the left ones at
    /// most the right ones, by the variance of each.
    ///
    /// # Errors
    ///
    /// What reading the path of an instance refuses.
    fn one(
        _check: &mut Check<'s, Self>,
        _left: Instance,
        _right: Instance,
        _kind: OneKind,
        _member: Member,
    ) -> Result<bool, Wrong> {
        Ok(true)
    }

    /// Told that the sort of a `type` stands at this level, which its
    /// block defines as the `max` of the levels of its fields.
    fn definable(_check: &mut Check<'s, Self>, _level: Level) {}

    /// Asked to keep `lower + steps` as a part of the `max` that the
    /// sort of a `type`, at the level `sort`, is defined as: the level of
    /// a field. Yes where the sort is being defined and the part is kept;
    /// the rule asks `fact` otherwise.
    ///
    /// # Errors
    ///
    /// What reading the path of a level refuses.
    fn field(
        _check: &mut Check<'s, Self>,
        _lower: Option<Level>,
        _steps: u32,
        _sort: Level,
    ) -> Result<bool, Wrong> {
        Ok(false)
    }

    /// A mark of the facts kept so far, for a comparison that is tried.
    fn facts_mark(&mut self) -> usize {
        0
    }

    /// Forgets the facts kept since a mark: the comparison that asked
    /// them was given up.
    fn facts_undo(&mut self, _mark: usize) {}

    /// Asked for `Content(held)`, where an `Array(held, n)` is to fit a
    /// `List` of a type that is an unsolved unknown: whoever has
    /// unknowns writes it from the `Content` of its library. None where
    /// it has none, and the fit is then not shown. The kernel's own run
    /// meets no unknown and never asks.
    ///
    /// # Errors
    ///
    /// What making the value refuses.
    fn content_of(
        _check: &mut Check<'s, Self>,
        _held: Value<Self::Unknown>,
    ) -> Result<Option<Value<Self::Unknown>>, Wrong> {
        Ok(None)
    }

    /// `List(Content(held))`, the type a `match` takes an array of `held`
    /// at (`Check::matched_type`), as whoever writes terms writes it from
    /// its library, so a term written over it states its levels at its
    /// own sites. None where the run writes no term: the kernel's own run
    /// reads it off the companions the role `Array` states.
    ///
    /// # Errors
    ///
    /// What making the value refuses.
    fn cells_of(
        _check: &mut Check<'s, Self>,
        _held: Value<Self::Unknown>,
    ) -> Result<Option<Value<Self::Unknown>>, Wrong> {
        Ok(None)
    }
}

/// What a rule reads of a member of another block.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Part {
    /// Which kind of member it is, and for a constructor its number.
    Kind,
    /// Its declared type.
    Type,
    /// The body of a definition: it was unfolded.
    Body,
    /// The constructors of a former.
    Constructors,
    /// Whether a definition is an action.
    Acts,
    /// The rules of computation on it: a call of it was stuck.
    Rules,
}

/// What comparing two values answers. "Not yet" and "no" are two
/// answers: `Apart` holds only where nothing the comparison read waits on
/// an unknown, so it stays true whatever is solved later.
///
/// `A` is what an answer that they differ holds. Conversion's holds
/// nothing but that they differ (`No`); the question of where two types
/// differ holds the pairs blocked beside (`undecided.rs`, `Beside`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Conversion<U, A = No> {
    Equal,
    /// They differ, whatever is solved later: made only by
    /// `Check::different`, which gives `Blocked` where what was read
    /// met an unknown not solved yet.
    Apart(A),
    /// Not known until what the pairs wait on is solved: the two convert
    /// exactly where every pair does (`undecided.rs`).
    Blocked(Blocked<U>),
}

impl<U, A> Conversion<U, A> {
    /// Whether the two differ, whatever is solved later.
    pub fn differs(&self) -> bool {
        matches!(self, Self::Apart(_))
    }

    /// Whether the two are one.
    pub fn is_equal(&self) -> bool {
        matches!(self, Self::Equal)
    }
}

impl<U, A: Difference<U>> Conversion<U, A> {
    /// Whether a comparison of several pairs that must all hold ends at
    /// this answer: at a pair apart, but where the question goes on past
    /// every pair apart (`Difference::GOES_ON`).
    pub(crate) fn ends(&self) -> bool {
        !A::GOES_ON && self.differs()
    }
}

/// The question of the kind of a function type that states none
/// (`count.rs`, `kind_of`), kept while the classes it reads wait: the
/// unknown that stands for the kind, the mark and the type of each
/// binder, and the result.
#[derive(Clone, Debug)]
pub struct KindQuestion<U> {
    pub(crate) unknown: U,
    pub(crate) binders: Vec<(Option<luminus_terms::Class>, Value<U>)>,
    pub(crate) result: Value<U>,
}

impl<U: Copy> KindQuestion<U> {
    /// The unknown that stands for the kind asked.
    pub fn unknown(&self) -> U {
        self.unknown
    }
}

/// A type found and the type expected that do not fit (`Run::fitted`).
#[derive(Clone, Copy, Debug)]
pub struct Differ<U> {
    pub found: Value<U>,
    pub expected: Value<U>,
}

/// Why a rule refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wrong {
    /// The check passed this budget. Nothing is accepted at the bound.
    Bound(Budget),
    /// A term that no typed term reduces to: a variable with no binder, a
    /// call of what is no function, a `match` on what is no constructor.
    Malformed,
    /// A mention of a member that is not declared where it is read.
    Undeclared,
    /// A typed part given to a rule in another position of the count
    /// of uses than the one the rule entered for it, or kept twice
    /// where it was counted (`typed.rs`). A fault of whoever drives the
    /// rule: no term is wrong.
    Misplaced,
    /// A part walked that no rule took and none gave up: its events
    /// would be counted nowhere while its term may stand in the block
    /// (`count.rs`, `part_dropped`). A fault of whoever drives the rules:
    /// no term is wrong.
    PartDropped,
    /// A block mentions a block the kernel did not admit.
    NotAdmitted,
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
    CopyFails,
    /// An instance binder of a cycle of the block is given an argument
    /// that grows from a binder it reaches again (`copies.rs`,
    /// `Cycles`): the cycle would make copies without end.
    InstanceGrows,
    /// The scrutinee of a `match` is not of a `type`.
    NotAnInductive,
    /// The branches of a `match` are not in the order of the
    /// constructors of the type, or name none of them.
    BranchCount,
    /// A constructor that fits the type of the scrutinee has no branch:
    /// its number.
    MissingBranch(u32),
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
    /// field (`cells.rs`).
    CellType,
    /// A cut whose pieces are not what the cut of its access gives, or
    /// of a content that is no constructor of `Content` (`cells.rs`).
    Cut,
    /// A mend whose pieces are not what the cut of its content gives, a
    /// token not the one the shell names, or a content changed below the
    /// whole (`cells.rs`).
    Mend,
    NotARecord,
    /// A `match` on a value whose type has eta: it is taken apart by its
    /// fields.
    RecordMatched,
    /// The type of a former does not end in a sort.
    FormerType,
    /// The type of a constructor does not end in its former at the
    /// constructor's own leading binders.
    ConstructorResult,
    /// A member is stated to give a proof, and the result of its type is
    /// not known to be a proposition.
    ProofNotShown,
    /// A member stated to be a name the rules know has not the shape
    /// the rule reads (`known.rs`).
    KnownShape,
    /// A number stands at a type that is neither the `Natural` nor an
    /// integer type of a closed sign and width.
    NoNumber,
    /// A number is not a value of its integer type.
    DoesNotFit,
    /// A list stands where no `List` is expected.
    ListUnexpected,
    /// A lemma a block states it reads a rule of computation from
    /// states none, or is no member of another block (`computation.rs`).
    NoRule,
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
    /// cycle, or the block does not state it (`level.rs`).
    Level,
    /// The classes or the count of uses refuse (`count.rs`).
    Fault(FaultKind),
}

/// Why a rule gives no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal<U> {
    /// It waits on this unknown.
    Stuck(U),
    Wrong(Wrong),
}

impl<U> From<Wrong> for Refusal<U> {
    fn from(wrong: Wrong) -> Self {
        Self::Wrong(wrong)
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
    /// (`luminus_decide`, `closure.rs`).
    pub merges: u64,
    /// The branches a proof by cases of decided equality makes for one
    /// goal, at every depth (`luminus_elaborator`, `equality.rs`).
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

/// When the elaborator replays the count of a definition: the engine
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
    /// a member skipped by conversion, and what the elaborator keeps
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
    /// `match`, where an elaborator drives the rules).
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
