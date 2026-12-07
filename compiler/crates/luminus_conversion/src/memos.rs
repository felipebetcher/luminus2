//! The answers conversion and the walk of a type keep beside the region
//! of values, which follow the refinements and the position as the
//! answers of evaluation do (`luminus_values`, `answers.rs`): the pairs
//! found one, the types found for terms and for neutrals, what the walk
//! of a type found, what a call of a declared member computed to by the
//! shape of the call, whether a `type` needs a tag, and the positions
//! conversion skips of a member. Each is an `Answers`, kept with what it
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
    pub(crate) pairs: Answers<Pair, (), Stable>,
    /// The type found for a term in an environment (`finished/walk.rs`).
    /// A walk that logged something to the count is not kept: it logs
    /// it again wherever it stands.
    pub(crate) types: Answers<(Term, Environment), Value, Stable>,
    /// The type found for a neutral (`type_of_waiting.rs`, `type_of_waiting`).
    pub(crate) neutral_types: Answers<Neutral, Value, Stable>,
    /// The head conversion compares a neutral that holds a case at, and
    /// whether it is a `match` that waits: the neutral itself where it
    /// is, else its weak head (`opened.rs`, `compared_head`).
    pub(crate) compared_heads: Answers<Neutral, (Value, bool), Waiting>,
    /// What conversion left blocked (`undecided.rs`): each a pair or two
    /// lists joined, which a `Blocked` names.
    pub(crate) blocked: Vec<BlockedNode>,
    /// What the walk of a type found of a property, where the property
    /// is kept (`walk.rs`). A walk that takes a premise to hold reads
    /// nothing kept (`Property::comparing`).
    pub(crate) walked: Answers<(Asked, Value), Kept, Cyclic<Waiting>>,
    /// What a call of a declared member computed to, by the number of
    /// the shape of the call in `shapes` (`equation.rs`, `called_value`).
    pub(crate) called: Answers<u32, Computed, Stable>,
    /// The shapes of the calls `called` is keyed by, each value shaped
    /// once.
    // tidy(table): no answer: the shapes of the calls `called` is keyed by, taken back with a
    // checkpoint given up
    pub(crate) shapes: Shapes,
    /// Whether a `type` needs a tag, by its block and its member
    /// (`constructors.rs`).
    pub(crate) tags: Answers<(Source, Member), bool, Stable>,
    /// For each member read, where its skipped positions start among
    /// `skipped_positions`, how many binders it has, and whether one is
    /// skipped (`one_value.rs`).
    pub(crate) skipped: Answers<(Source, Member), (u32, u32, bool), Stable>,
    /// Whether each binder of those members is declared of a proposition
    /// or of a token type.
    pub(crate) skipped_positions: Vec<bool>,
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
    shapes: ShapesMark,
    tags: AnswersMark,
    skipped: AnswersMark,
    skipped_positions: usize,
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
            shapes: Shapes::exact(),
            tags: Answers::new(),
            skipped: Answers::new(),
            skipped_positions: Vec::new(),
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
            shapes,
            tags,
            skipped,
            skipped_positions,
        } = self;
        ConversionMemosMark {
            pairs: pairs.mark(),
            types: types.mark(),
            neutral_types: neutral_types.mark(),
            compared_heads: compared_heads.mark(),
            blocked: blocked.len(),
            walked: walked.mark(),
            called: called.mark(),
            shapes: shapes.mark(),
            tags: tags.mark(),
            skipped: skipped.mark(),
            skipped_positions: skipped_positions.len(),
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
            shapes,
            tags,
            skipped,
            skipped_positions,
        } = self;
        pairs.back(mark.pairs);
        types.back(mark.types);
        neutral_types.back(mark.neutral_types);
        compared_heads.back(mark.compared_heads);
        blocked.truncate(mark.blocked);
        walked.back(mark.walked);
        called.back(mark.called);
        shapes.back(mark.shapes);
        tags.back(mark.tags);
        skipped.back(mark.skipped);
        // An answer kept before the mark names positions before it.
        skipped_positions.truncate(mark.skipped_positions);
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

impl Follows for ConversionMemos {
    fn entered(&mut self) {
        self.pairs.enter();
        self.types.enter();
        self.neutral_types.enter();
        self.compared_heads.enter();
        self.walked.enter();
        self.called.enter();
        self.tags.enter();
        self.skipped.enter();
    }

    fn lifted(&mut self) {
        self.pairs.lift();
        self.types.lift();
        self.neutral_types.lift();
        self.compared_heads.lift();
        self.walked.lift();
        self.called.lift();
        self.tags.lift();
        self.skipped.lift();
    }

    /// The answers that read a member of the block in work go.
    fn position_moved(&mut self) {
        self.pairs.forget_positional();
        self.types.forget_positional();
        self.neutral_types.forget_positional();
        self.compared_heads.forget_positional();
        self.walked.forget_positional();
        self.called.forget_positional();
        self.tags.forget_positional();
        self.skipped.forget_positional();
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
        let writer = &*self.writer;
        self.kept
            .memos
            .types
            .get(key, |unknown| writer.solution(unknown).is_none())
    }
}
