//! The answers conversion and the walk of a type keep beside the region
//! of values, which follow the refinements and the position as the
//! answers of evaluation do (`luminus_values`, `answers.rs`): the pairs
//! found one, the types found for terms and for neutrals, what the walk
//! of a type found, what a call of a declared member computed to by the
//! shape of the call, whether a `type` needs a tag, the positions
//! conversion skips of a member, and the linear form of a value read as
//! a number (`reader.rs`, `LinearForm`). Each is an `Answers`, kept with what it
//! read.
//!
//! The region tells each refinement that comes into force or ends, and
//! each move of the position (`Follows`), so no rule has to remember to.
//! A checkpoint marks the answers and the shapes with the region, and a
//! rollback takes back what was kept and shaped since (`mark`, `back`).
//!
//! Time: O(1) to keep and to read; the shape of a call, O(its
//! arguments), each value shaped once from the shapes of its parts; a
//! rollback O(what was kept and shaped since its mark). Space: one entry
//! for each answer and each value shaped.

use luminus_structures::Part;
use luminus_terms::{Member, Read, Term};
use luminus_values::answers::{Answers, AnswersMark, Cyclic, Stable, Waiting};
use luminus_values::shape::{Shapes, ShapesMark};
use luminus_values::value::{
    Environment, Follows, Neutral, Pair, RegionMark, Source, Value, Values,
};

use crate::comparison::undecided::BlockedNode;
use crate::types::walk::{Asked, Kept};

/// The answers conversion and the walk keep for one check.
pub(crate) struct ConversionMemos {
    /// The pairs of values a comparison found one (`machine.rs`).
    pairs: Answers<Pair, (), Stable>,
    /// The type found for a term in an environment (`finished/walk.rs`).
    /// A walk that logged something to the count is not kept: it logs
    /// it again wherever it stands.
    types: Answers<(Term, Environment), Value, Stable>,
    /// The type found for a neutral (`type_of_waiting.rs`, `type_of_waiting`).
    neutral_types: Answers<Neutral, Value, Stable>,
    /// The head conversion compares a neutral that holds a case at, and
    /// whether it is a `match` that waits: the neutral itself where it
    /// is, else its weak head (`opened.rs`, `compared_head`).
    compared_heads: Answers<Neutral, (Value, bool), Waiting>,
    /// What conversion left blocked (`undecided.rs`): each a pair or two
    /// lists joined, which a `Blocked` names.
    blocked: Vec<BlockedNode>,
    /// What the walk of a type found of a property, where the property
    /// is kept (`walk.rs`). A walk that takes a premise to hold reads
    /// nothing kept (`Property::comparing`).
    walked: Answers<(Asked, Value), Kept, Cyclic<Waiting>>,
    /// What a call of a declared member computed to, by the number of
    /// the shape of the call in `shapes` (`equation.rs`, `called_value`).
    called: Answers<u32, Computed, Stable>,
    /// That a call of a declared member computes to nothing, by the number
    /// of the shape of the call: a waiting answer, which an unknown solved
    /// or a variable a refinement defines may change (`equation.rs`,
    /// `called_value`).
    uncomputed: Answers<u32, (), Waiting>,
    /// The shapes of the calls `called` is keyed by, each value shaped
    /// once.
    // tidy(table): no answer: the shapes of the calls `called` is keyed by, taken back with a
    // checkpoint given up
    shapes: Shapes,
    /// The shapes of the goals the driver keeps proofs by
    /// (`luminus_checker_goals`, `proofs_kept.rs`), read as the atoms of
    /// the arithmetic are: two mentions of one member under two readings
    /// are one shape, which the proof kept tells apart where it is judged
    /// again at the hole that reads it.
    // tidy(table): no answer: the shapes of the goals proofs are kept by, taken back with a
    // checkpoint given up
    goal_shapes: Shapes,
    /// Whether a `type` needs a tag, by its block and its member
    /// (`constructors.rs`).
    tags: Answers<(Source, Member), bool, Stable>,
    /// For each member read, where its skipped positions start among
    /// `skipped_positions`, how many binders it has, and whether one is
    /// skipped (`one_value.rs`).
    skipped: Answers<(Source, Member), (u32, u32, bool), Stable>,
    /// Whether each binder of those members is declared of a proposition
    /// or of a token type.
    skipped_positions: Vec<bool>,
    /// The linear form of a value read at a sort, where conversion reads
    /// it as a number (`reader.rs`, `LinearForm`), by its place in `forms`.
    linear_forms: Answers<(Value, u8), u32, Waiting>,
    /// The forms `linear_forms` names, each made once.
    forms: Vec<std::rc::Rc<crate::arithmetic::reader::LinearForm>>,
}

/// What a call of a declared member computed to, and the call it was
/// computed for, which a field its equation leaves to the call names
/// (`equation.rs`, `left_to_call`).
#[derive(Clone, Copy)]
pub(crate) struct Computed {
    pub(crate) value: Value,
    pub(crate) call: Value,
}

/// What the answers were at a mark (`ConversionMemos::mark`).
pub(crate) struct ConversionMemosMark {
    pairs: AnswersMark,
    types: AnswersMark,
    neutral_types: AnswersMark,
    compared_heads: AnswersMark,
    blocked: usize,
    walked: AnswersMark,
    called: AnswersMark,
    uncomputed: AnswersMark,
    shapes: ShapesMark,
    goal_shapes: ShapesMark,
    tags: AnswersMark,
    skipped: AnswersMark,
    skipped_positions: usize,
    linear_forms: AnswersMark,
    forms: usize,
}

/// One table of answers among those conversion keeps, named by a type of
/// its own, so that one `get` and one `keep` serve every table
/// (`ConversionMemos::get`). Only this module lends a table
/// (`Lend`): whoever names one keeps and reads answers, and takes
/// nothing back by hand.
pub(crate) trait Table {
    /// What an answer is kept by.
    type Key: Copy + Eq + std::hash::Hash;
    /// The answer kept.
    type Answer: Copy;
    /// How long an answer lasts (`luminus_values`, `Lasting`).
    type Lasting: luminus_values::answers::Lasting;
    /// The table among the memos.
    fn of(
        memos: &mut ConversionMemos,
        _: Lend,
    ) -> &mut Answers<Self::Key, Self::Answer, Self::Lasting>;
}

/// That this module lends a table: made here alone.
pub(crate) struct Lend(());

macro_rules! tables {
    ($($(#[$doc:meta])* $name:ident: $field:ident, $key:ty => $answer:ty, $lasting:ty;)*) => {
        $(
            $(#[$doc])*
            pub(crate) enum $name {}

            impl Table for $name {
                type Key = $key;
                type Answer = $answer;
                type Lasting = $lasting;
                fn of(memos: &mut ConversionMemos, _: Lend) -> &mut Answers<$key, $answer, $lasting> {
                    &mut memos.$field
                }
            }
        )*
    };
}

tables! {
    /// The pairs of values a comparison found one.
    Pairs: pairs, Pair => (), Stable;
    /// The type found for a term in an environment.
    Types: types, (Term, Environment) => Value, Stable;
    /// The type found for a neutral.
    NeutralTypes: neutral_types, Neutral => Value, Stable;
    /// The head conversion compares a neutral that holds a case at.
    ComparedHeads: compared_heads, Neutral => (Value, bool), Waiting;
    /// What the walk of a type found of a property.
    Walked: walked, (Asked, Value) => Kept, Cyclic<Waiting>;
    /// What a call of a declared member computed to.
    Called: called, u32 => Computed, Stable;
    /// That a call of a declared member computes to nothing.
    Uncomputed: uncomputed, u32 => (), Waiting;
    /// Whether a `type` needs a tag.
    Tags: tags, (Source, Member) => bool, Stable;
    /// Where the skipped positions of a member start, how many, and
    /// whether one is skipped.
    Skipped: skipped, (Source, Member) => (u32, u32, bool), Stable;
    /// The linear form of a value read at a sort, by its place.
    LinearForms: linear_forms, (Value, u8) => u32, Waiting;
}

impl ConversionMemos {
    /// The answer a table keeps for a key, where what it read still
    /// holds: `unsolved` says whether an unknown is still not solved.
    /// O(1), besides the unknowns it hangs on.
    pub(crate) fn get<T: Table>(
        &mut self,
        key: T::Key,
        unsolved: impl Fn(luminus_terms::Unknown) -> bool,
    ) -> Option<luminus_values::answers::Kept<T::Answer>> {
        T::of(self, Lend(())).get(key, unsolved)
    }

    /// Keeps an answer in a table, with what it read. O(1).
    pub(crate) fn keep_answer<T: Table>(
        &mut self,
        key: T::Key,
        answer: T::Answer,
        reads: Option<luminus_values::answers::Reads>,
    ) where
        T::Lasting: luminus_values::answers::Acyclic,
    {
        T::of(self, Lend(())).keep(key, answer, reads);
    }

    /// Keeps what the walk of a type found, once it settled. O(1).
    pub(crate) fn keep_walked(
        &mut self,
        key: (Asked, Value),
        answer: Kept,
        reads: Option<luminus_values::answers::Reads>,
        settled: luminus_structures::Settled,
    ) {
        self.walked.keep_settled(key, answer, reads, settled);
    }

    /// Where the pairs found one stand, to give up those kept since
    /// (`pairs_back`). O(1).
    pub(crate) fn pairs_mark(&self) -> AnswersMark {
        self.pairs.mark()
    }

    /// Gives up the pairs found one since a mark. O(those).
    pub(crate) fn pairs_back(&mut self, mark: AnswersMark) {
        self.pairs.truncate(mark);
    }

    /// The shapes of the calls `called` is keyed by.
    pub(crate) fn shapes(&mut self) -> &mut Shapes {
        &mut self.shapes
    }

    /// The shapes of the goals the driver keeps proofs by.
    pub(crate) fn goal_shapes(&mut self) -> &mut Shapes {
        &mut self.goal_shapes
    }

    /// Keeps a node of what conversion left blocked, and gives its
    /// number. O(1).
    pub(crate) fn block(&mut self, node: BlockedNode) -> usize {
        self.blocked.push(node);
        self.blocked.len() - 1
    }

    /// The node of what conversion left blocked at a number. O(1).
    pub(crate) fn blocked(&self, at: usize) -> Option<&BlockedNode> {
        self.blocked.get(at)
    }

    /// Keeps whether each binder of a member is skipped, and gives where
    /// they start. O(the binders).
    pub(crate) fn skip_positions(&mut self, positions: Vec<bool>) -> u32 {
        let start = self.skipped_positions.len() as u32;
        self.skipped_positions.extend(positions);
        start
    }

    /// Whether the binder at a place among the skipped positions is
    /// skipped. O(1).
    pub(crate) fn skipped_at(&self, at: u32) -> bool {
        self.skipped_positions[at as usize]
    }

    /// Keeps a linear form, and gives its place. O(1).
    pub(crate) fn keep_form(
        &mut self,
        form: std::rc::Rc<crate::arithmetic::reader::LinearForm>,
    ) -> u32 {
        self.forms.push(form);
        (self.forms.len() - 1) as u32
    }

    /// The linear form at a place. O(1).
    pub(crate) fn form(&self, at: u32) -> std::rc::Rc<crate::arithmetic::reader::LinearForm> {
        self.forms[at as usize].clone()
    }
}

impl Default for ConversionMemos {
    fn default() -> Self {
        Self::new()
    }
}

impl ConversionMemos {
    pub(crate) fn new() -> Self {
        Self {
            pairs: Answers::new(),
            types: Answers::new(),
            neutral_types: Answers::new(),
            compared_heads: Answers::new(),
            blocked: Vec::new(),
            walked: Answers::new(),
            called: Answers::new(),
            uncomputed: Answers::new(),
            shapes: Shapes::exact(),
            goal_shapes: Shapes::of_atoms(),
            tags: Answers::new(),
            skipped: Answers::new(),
            skipped_positions: Vec::new(),
            linear_forms: Answers::new(),
            forms: Vec::new(),
        }
    }
}

/// Every field is named, so one added does not build until it says how
/// it comes back: an answer by its mark, and what only grows by its
/// length. The region's own mark tells these answers of each refinement
/// it ends before they come back (`ValuesBeside`). O(1) to mark and to
/// keep; going back O(what was kept since).
impl Part for ConversionMemos {
    type Mark = ConversionMemosMark;

    fn mark(&mut self) -> ConversionMemosMark {
        let Self {
            pairs,
            types,
            neutral_types,
            compared_heads,
            blocked,
            walked,
            called,
            uncomputed,
            shapes,
            goal_shapes,
            tags,
            skipped,
            skipped_positions,
            linear_forms,
            forms,
        } = self;
        ConversionMemosMark {
            pairs: pairs.mark(),
            types: types.mark(),
            neutral_types: neutral_types.mark(),
            compared_heads: compared_heads.mark(),
            blocked: blocked.len(),
            walked: walked.mark(),
            called: called.mark(),
            uncomputed: uncomputed.mark(),
            shapes: shapes.mark(),
            goal_shapes: goal_shapes.mark(),
            tags: tags.mark(),
            skipped: skipped.mark(),
            skipped_positions: skipped_positions.len(),
            linear_forms: linear_forms.mark(),
            forms: forms.len(),
        }
    }

    fn keep(&mut self, _: ConversionMemosMark) {}

    fn back(&mut self, mark: ConversionMemosMark) {
        let Self {
            pairs,
            types,
            neutral_types,
            compared_heads,
            blocked,
            walked,
            called,
            uncomputed,
            shapes,
            goal_shapes,
            tags,
            skipped,
            skipped_positions,
            linear_forms,
            forms,
        } = self;
        pairs.back(mark.pairs);
        types.back(mark.types);
        neutral_types.back(mark.neutral_types);
        compared_heads.back(mark.compared_heads);
        blocked.truncate(mark.blocked);
        walked.back(mark.walked);
        called.back(mark.called);
        uncomputed.back(mark.uncomputed);
        shapes.back(mark.shapes);
        goal_shapes.back(mark.goal_shapes);
        tags.back(mark.tags);
        skipped.back(mark.skipped);
        // An answer kept before the mark names positions before it.
        skipped_positions.truncate(mark.skipped_positions);
        linear_forms.back(mark.linear_forms);
        // An answer kept before the mark names forms before it.
        forms.truncate(mark.forms);
    }
}

/// The region of values and the answers conversion keeps beside it, one
/// part: taking the region back tells the answers of each refinement it
/// ends (`Follows`), and only then do the answers come back to their own
/// mark (`ConversionMemos`). O(1) to mark beside the region's mark;
/// going back O(what changed since).
pub(crate) struct ValuesBeside<'a> {
    pub(crate) region: Values<'a>,
    pub(crate) memos: &'a mut ConversionMemos,
}

/// Where the region and the answers beside it stood at a mark.
pub(crate) struct ValuesBesideMark {
    region: RegionMark,
    memos: ConversionMemosMark,
}

impl Part for ValuesBeside<'_> {
    type Mark = ValuesBesideMark;

    fn mark(&mut self) -> ValuesBesideMark {
        ValuesBesideMark {
            region: self.region.checkpoint(),
            memos: self.memos.mark(),
        }
    }

    fn keep(&mut self, mark: ValuesBesideMark) {
        self.region.commit(mark.region);
        self.memos.keep(mark.memos);
    }

    fn back(&mut self, mark: ValuesBesideMark) {
        self.region.rollback(mark.region, self.memos);
        self.memos.back(mark.memos);
    }
}

/// Every table is named, so one added does not build until it says that
/// it follows the refinements and the position; what only grows by its
/// length follows neither.
impl Follows for ConversionMemos {
    fn entered(&mut self) {
        let Self {
            pairs,
            types,
            neutral_types,
            compared_heads,
            blocked: _,
            walked,
            called,
            uncomputed,
            shapes: _,
            goal_shapes: _,
            tags,
            skipped,
            skipped_positions: _,
            linear_forms,
            forms: _,
        } = self;
        pairs.enter();
        types.enter();
        neutral_types.enter();
        compared_heads.enter();
        walked.enter();
        called.enter();
        uncomputed.enter();
        tags.enter();
        skipped.enter();
        linear_forms.enter();
    }

    fn lifted(&mut self) {
        let Self {
            pairs,
            types,
            neutral_types,
            compared_heads,
            blocked: _,
            walked,
            called,
            uncomputed,
            shapes: _,
            goal_shapes: _,
            tags,
            skipped,
            skipped_positions: _,
            linear_forms,
            forms: _,
        } = self;
        pairs.lift();
        types.lift();
        neutral_types.lift();
        compared_heads.lift();
        walked.lift();
        called.lift();
        uncomputed.lift();
        tags.lift();
        skipped.lift();
        linear_forms.lift();
    }

    /// The answers that read a member of the block in work go.
    fn position_moved(&mut self) {
        let Self {
            pairs,
            types,
            neutral_types,
            compared_heads,
            blocked: _,
            walked,
            called,
            uncomputed,
            shapes: _,
            goal_shapes: _,
            tags,
            skipped,
            skipped_positions: _,
            linear_forms,
            forms: _,
        } = self;
        pairs.forget_positional();
        types.forget_positional();
        neutral_types.forget_positional();
        compared_heads.forget_positional();
        walked.forget_positional();
        called.forget_positional();
        uncomputed.forget_positional();
        tags.forget_positional();
        skipped.forget_positional();
        linear_forms.forget_positional();
    }
}

impl crate::layer::Converting<'_, '_> {
    /// The answer a table keeps for a key, where no unknown it read was
    /// solved since. O(1), besides the unknowns it hangs on.
    pub(crate) fn kept_answer<T: Table>(
        &mut self,
        key: T::Key,
    ) -> Option<luminus_values::answers::Kept<T::Answer>> {
        let writer = &*self.writer;
        self.kept
            .memos_mut()
            .get::<T>(key, |unknown| writer.solution(unknown).is_none())
    }
}

/// What of the answers conversion keeps the layers of the rules above it
/// ask, and whoever drives the rules cannot: `luminus_rules` does not
/// re-export it.
pub trait MemosForRules<'s> {
    /// The type kept for a term in an environment, where it still holds:
    /// no unknown it read was solved since. O(1) expected.
    fn type_kept(
        &mut self,
        key: (Term, Environment),
    ) -> Option<luminus_values::answers::Kept<Value>>;
}

impl<'s> MemosForRules<'s> for crate::layer::Converting<'_, 's> {
    fn type_kept(
        &mut self,
        key: (Term, Environment),
    ) -> Option<luminus_values::answers::Kept<Value>> {
        self.kept_answer::<Types>(key)
    }
}
