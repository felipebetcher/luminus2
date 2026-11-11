//! Who runs the rules, and what a rule answers.

use std::fmt::Debug;
use std::hash::Hash;

use std::sync::Arc;

use luminus_terms::{Block, Declaration, Import, Member, Read, Term};

use crate::check::Check;
use crate::count::FaultKind;
use crate::value::Value;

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

    /// Told that what stands at a place is refused where a member not
    /// decided yet is an action: a call of it where nothing runs. Only
    /// who answers `acts` with none is told.
    fn leans(&mut self, _member: Member, _place: Self::Place) {}

    /// Told each time a rule reads a part of a member of another block.
    /// Every such read goes through here, so whoever keeps what a block
    /// read of the others keeps it from this.
    fn read(&self, _block: &'s Arc<Block>, _member: Member, _part: Part) {}

    /// Compares two values where the head of `flexible` is the unsolved
    /// `unknown`. Whoever has unknowns solves here, or answers that the
    /// comparison waits on one.
    ///
    /// # Errors
    ///
    /// What the comparisons it makes refuse.
    fn flexible(
        check: &mut Check<'s, Self>,
        unknown: Self::Unknown,
        flexible: Value<Self::Unknown>,
        other: Value<Self::Unknown>,
    ) -> Result<Conversion<Self::Unknown>, Wrong>;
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
}

/// What comparing two values answers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Conversion<U> {
    Equal,
    Different,
    /// Not known until this unknown is solved.
    Stuck(U),
}

impl<U> Conversion<U> {
    /// The answer for two comparisons that must both hold: one difference
    /// decides, and otherwise the first that waits.
    pub(crate) fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Different, _) | (_, Self::Different) => Self::Different,
            (Self::Equal, other) => other,
            (stuck, _) => stuck,
        }
    }
}

/// Why a rule refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wrong {
    /// The check reached its bound of steps or of depth. Nothing is
    /// accepted at the bound.
    Bound,
    /// A term that no typed term reduces to: a variable with no binder, a
    /// call of what is no function, a `match` on what is no constructor.
    Malformed,
    /// A mention of a member that is not declared where it is read.
    Undeclared,
    /// A block mentions a block the kernel did not admit.
    NotAdmitted,
    /// The type found is not the type expected.
    Mismatch,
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
    /// The scrutinee of a `match` is not of a `type`.
    NotAnInductive,
    /// A `match` has more or fewer branches than the type has constructors.
    BranchCount,
    MissingBranch,
    /// A branch binds more or fewer names than the constructor has fields.
    FieldCount,
    /// A tuple stands where no tuple type is expected.
    TupleUnexpected,
    /// A value is taken apart by its fields, and its type is neither a
    /// tuple type nor a `type` of one constructor.
    NotARecord,
    /// A `match` on a value whose type has eta: it is taken apart by its
    /// fields.
    RecordMatched,
    /// The type of a former does not end in a sort.
    FormerType,
    /// The type of a constructor does not end in its former at the
    /// constructor's own leading binders.
    ConstructorResult,
    /// A definition that is stated to be no action has a reason to be
    /// one (`action.rs`).
    ActionNotStated,
    /// A definition is stated to be an action, and nothing it mentions
    /// where it runs shows it at its rank.
    ActionNotWitnessed,
    /// A part a rule looks at, or gives to a binder, holds a call that is
    /// no term: what such a call gives has a name, bound by a statement.
    NewValueInsideExpression,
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

/// The bounds of one check.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// The steps of evaluation and of conversion.
    pub steps: u64,
    /// How deep the rules nest. A level of nesting takes about two
    /// kilobytes of the stack of the thread that runs the check.
    pub depth: u32,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            steps: 1 << 28,
            depth: 400,
        }
    }
}
