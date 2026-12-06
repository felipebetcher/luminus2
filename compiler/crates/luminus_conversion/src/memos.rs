//! The answers conversion and the walk of a type keep beside the region
//! of values, which follow the refinements and the position as the
//! answers of evaluation do (`luminus_values`, `answers.rs`): the pairs
//! found one, the types found for terms and for neutrals, what the walk
//! of a type found, what a call of a declared member computed to by the
//! shape of the call; and the tables read once of a member by its key:
//! whether a `type` needs a tag, and the positions conversion skips.
//!
//! The region tells each refinement that comes into force or ends, and
//! each move of the position (`Follows`), so no rule has to remember to.
//! A checkpoint marks the answers, the shapes and the tables read of a
//! member with the region, and a rollback takes back what was kept,
//! shaped and read since (`mark`, `back`): a table read of a member may
//! read an unknown the attempt given up solved.
//!
//! Time: O(1) to keep and to read; the shape of a call, O(its
//! arguments), each value shaped once from the shapes of its parts; a
//! rollback O(what was kept and shaped since its mark). Space: one entry
//! for each answer, each member read and each value shaped.

use luminus_structures::Map;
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
    // tidy(table): an answer read again: whether a `type` needs a tag, read off its constructors by
    // its key alone; a checkpoint given up takes back what was read since its mark, which may have
    // read an unknown it solved
    pub tags: Map<(Source, Member), bool>,
    /// For each member read, where its skipped positions start among
    /// `skipped_positions`, how many binders it has, and whether one is
    /// skipped (`one_value.rs`).
    // tidy(table): an answer read again: the positions of a member conversion skips, read off its
    // declaration by its key alone; nothing is kept where a parameter meets an unknown not solved,
    // the position moved clears it, and a checkpoint given up takes back what was read since its
    // mark
    pub skipped: Map<(Source, Member), (u32, u32, bool)>,
    /// Whether each binder of those members is declared of a proposition
    /// or of a token type.
    pub skipped_positions: Vec<bool>,
    /// How many times the position moved and cleared `skipped`: a mark
    /// taken before a clear takes back all that stands.
    moves: u32,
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
    answers: [AnswersMark; 6],
    shapes: ShapesMark,
    blocked: usize,
    tags: usize,
    skipped: usize,
    skipped_positions: usize,
    moves: u32,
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
            tags: Map::default(),
            skipped: Map::default(),
            skipped_positions: Vec::new(),
            moves: 0,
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
            ],
            shapes: self.shapes.mark(),
            blocked: self.blocked.len(),
            tags: self.tags.len(),
            skipped: self.skipped.len(),
            skipped_positions: self.skipped_positions.len(),
            moves: self.moves,
        }
    }

    /// Takes back what was kept since a mark. O(what was kept since).
    pub fn back(&mut self, mark: ConversionMemosMark) {
        let [pairs, types, neutral_types, compared_heads, walked, called] = mark.answers;
        self.pairs.truncate(pairs);
        self.types.truncate(types);
        self.neutral_types.truncate(neutral_types);
        self.compared_heads.truncate(compared_heads);
        self.walked.truncate(walked);
        self.called.truncate(called);
        self.shapes.truncate(mark.shapes);
        self.blocked.truncate(mark.blocked);
        // A key is inserted where it is not held, so what was read since
        // the mark stands past it; where the position moved since, all
        // that stands was read since.
        self.tags.truncate(mark.tags);
        let (skipped, positions) = if self.moves == mark.moves {
            (mark.skipped, mark.skipped_positions)
        } else {
            (0, 0)
        };
        self.skipped.truncate(skipped);
        self.skipped_positions.truncate(positions);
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
    }

    fn lifted(&mut self) {
        self.pairs.lift();
        self.types.lift();
        self.neutral_types.lift();
        self.compared_heads.lift();
        self.walked.lift();
        self.called.lift();
    }

    /// The answers that read a member of the block in work go, and so do
    /// the positions conversion skips, which are read off members by
    /// their key alone.
    fn position_moved(&mut self) {
        self.pairs.forget_positional();
        self.types.forget_positional();
        self.neutral_types.forget_positional();
        self.compared_heads.forget_positional();
        self.walked.forget_positional();
        self.called.forget_positional();
        self.skipped.clear();
        self.skipped_positions.clear();
        self.moves = self.moves.wrapping_add(1);
    }
}
