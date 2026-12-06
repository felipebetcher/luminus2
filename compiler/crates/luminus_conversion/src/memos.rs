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

use luminus_terms::{Member, Term};
use luminus_values::answers::{Answers, AnswersMark, Cyclic, Stable, Waiting};
use luminus_values::shape::{Shapes, ShapesMark};
use luminus_values::value::{Environment, Follows, Neutral, Pair, Source, Value};

use crate::comparison::undecided::BlockedNode;
use crate::types::walk::{Asked, Kept};

/// The answers conversion and the walk keep for one check.
pub struct ConversionMemos {
    /// The pairs of values a comparison found one (`machine.rs`).
    // tidy(table): an answer read again, kept by `Answers::keep` with what it read (`Reads`): a
    // stable answer lives while the refinements and the position it read hold, and a checkpoint
    // given up takes it back
    pub pairs: Answers<Pair, (), Stable>,
    /// The type found for a term in an environment (`typing/forms.rs`).
    // tidy(table): an answer read again, as `pairs`: the type found for a term in an environment
    pub types: Answers<(Term, Environment), Value, Stable>,
    /// The type found for a neutral (`type_of_waiting.rs`, `type_of_waiting`).
    // tidy(table): an answer read again, as `pairs`: the type found for a neutral
    pub neutral_types: Answers<Neutral, Value, Stable>,
    /// The head conversion compares a neutral that holds a case at, and
    /// whether it is a `match` that waits: the neutral itself where it
    /// is, else its weak head (`opened.rs`, `compared_head`).
    // tidy(table): an answer read again, as `pairs`, and as a waiting answer also hangs on each
    // unknown it met and is not read under a refinement that came in after it (`Waiting`)
    pub compared_heads: Answers<Neutral, (Value, bool), Waiting>,
    /// What conversion left blocked (`undecided.rs`): each a pair or two
    /// lists joined, which a `Blocked` names.
    pub blocked: Vec<BlockedNode>,
    /// What the walk of a type found of a property, where the property
    /// is kept (`walk.rs`).
    // tidy(table): an answer read again, as `compared_heads`; and a walk that takes a premise to
    // hold keeps nothing and reads nothing kept (`Property::comparing`)
    pub walked: Answers<(Asked, Value), Kept, Cyclic<Waiting>>,
    /// What a call of a declared member computed to, by the number of
    /// the shape of the call in `shapes` (`equation.rs`, `called_value`).
    // tidy(table): an answer read again, as `pairs`: what a call of a declared member computed to
    pub called: Answers<u32, Computed, Stable>,
    /// The shapes of the calls `called` is keyed by, each value shaped
    /// once.
    // tidy(table): no answer: the shapes of the calls `called` is keyed by, taken back with a
    // checkpoint given up
    pub shapes: Shapes,
    /// Whether a `type` needs a tag, by its block and its member
    /// (`constructors.rs`).
    // tidy(table): an answer read again, as `pairs`: whether a `type` needs a tag
    pub tags: Answers<(Source, Member), bool, Stable>,
    /// For each member read, where its skipped positions start among
    /// `skipped_positions`, how many binders it has, and whether one is
    /// skipped (`one_value.rs`).
    // tidy(table): an answer read again, as `pairs`: the positions of a member conversion skips
    pub skipped: Answers<(Source, Member), (u32, u32, bool), Stable>,
    /// Whether each binder of those members is declared of a proposition
    /// or of a token type.
    pub skipped_positions: Vec<bool>,
}

/// What a call of a declared member computed to, and the call it was
/// computed for, which a field its equation leaves to the call names
/// (`equation.rs`, `left_to_call`).
#[derive(Clone, Copy)]
pub struct Computed {
    pub value: Value,
    pub call: Value,
}

/// What the answers were at a checkpoint (`ConversionMemos::mark`).
pub struct ConversionMemosMark {
    answers: [AnswersMark; 8],
    shapes: ShapesMark,
    blocked: usize,
    skipped_positions: usize,
}

impl Default for ConversionMemos {
    fn default() -> Self {
        Self::new()
    }
}

impl ConversionMemos {
    pub fn new() -> Self {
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

    /// From here to the matching `back`, what is kept is noted. O(1).
    pub fn mark(&mut self) -> ConversionMemosMark {
        ConversionMemosMark {
            answers: [
                self.pairs.mark(),
                self.types.mark(),
                self.neutral_types.mark(),
                self.compared_heads.mark(),
                self.walked.mark(),
                self.called.mark(),
                self.tags.mark(),
                self.skipped.mark(),
            ],
            shapes: self.shapes.mark(),
            blocked: self.blocked.len(),
            skipped_positions: self.skipped_positions.len(),
        }
    }

    /// Takes back what was kept since a mark. O(what was kept since).
    pub fn back(&mut self, mark: ConversionMemosMark) {
        let [
            pairs,
            types,
            neutral_types,
            compared_heads,
            walked,
            called,
            tags,
            skipped,
        ] = mark.answers;
        self.pairs.truncate(pairs);
        self.types.truncate(types);
        self.neutral_types.truncate(neutral_types);
        self.compared_heads.truncate(compared_heads);
        self.walked.truncate(walked);
        self.called.truncate(called);
        self.shapes.truncate(mark.shapes);
        self.blocked.truncate(mark.blocked);
        self.tags.truncate(tags);
        self.skipped.truncate(skipped);
        // An answer kept before the mark names positions before it.
        self.skipped_positions.truncate(mark.skipped_positions);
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
