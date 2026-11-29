//! The answers conversion and the walk of a type keep beside the region
//! of values, which follow the refinements and the position as the
//! answers of evaluation do (`luminus_values`, `answers.rs`): the pairs
//! found one, the types found for terms and for neutrals, what the walk
//! of a type found; and the tables read once of a member by its key:
//! whether a `type` needs a tag, and the positions conversion skips.
//!
//! The region tells each refinement that comes into force or ends, and
//! each move of the position (`Follows`), so no rule has to remember to.
//! A checkpoint marks the answers with the region, and a rollback takes
//! back what was kept since (`mark`, `back`). The tables keyed by what
//! their key alone says are left to grow.
//!
//! Time: O(1) to keep and to read; a rollback O(what was kept since its
//! mark). Space: one entry for each answer and each member read.

use luminus_structures::Map;
use luminus_terms::{Member, Term};
use luminus_values::answers::{Answers, AnswersMark, Stable, Waiting};
use luminus_values::value::{Environment, Follows, Neutral, Pair, Source, Value};

use crate::conversion::undecided::BlockedNode;
use crate::conversion::walk::{Asked, Kept};

/// The answers conversion and the walk keep for one check.
pub(crate) struct ConversionMemos {
    /// The pairs of values a comparison found one (`convert.rs`).
    pub(crate) pairs: Answers<Pair, (), Stable>,
    /// The type found for a term in an environment (`typing/forms.rs`).
    pub(crate) types: Answers<(Term, Environment), Value, Stable>,
    /// The type found for a neutral (`convert.rs`, `type_of_waiting`).
    pub(crate) neutral_types: Answers<Neutral, Value, Stable>,
    /// What conversion left blocked (`undecided.rs`): each a pair or two
    /// lists joined, which a `Blocked` names.
    pub(crate) blocked: Vec<BlockedNode>,
    /// What the walk of a type found of a property, where the property
    /// is kept (`walk.rs`).
    pub(crate) walked: Answers<(Asked, Value), Kept, Waiting>,
    /// Whether a `type` needs a tag, by its block and its member
    /// (`constructors.rs`).
    pub(crate) tags: Map<(Source, Member), bool>,
    /// For each member read, where its skipped positions start among
    /// `skipped_positions`, how many binders it has, and whether one is
    /// skipped (`convert.rs`).
    pub(crate) skipped: Map<(Source, Member), (u32, u32, bool)>,
    /// Whether each binder of those members is declared of a proposition
    /// or of a token type.
    pub(crate) skipped_positions: Vec<bool>,
}

/// What the answers were at a checkpoint (`ConversionMemos::mark`).
pub(crate) struct ConversionMemosMark {
    answers: [AnswersMark; 4],
    blocked: usize,
}

impl ConversionMemos {
    pub(crate) fn new() -> Self {
        Self {
            pairs: Answers::new(),
            types: Answers::new(),
            neutral_types: Answers::new(),
            blocked: Vec::new(),
            walked: Answers::new(),
            tags: Map::default(),
            skipped: Map::default(),
            skipped_positions: Vec::new(),
        }
    }

    /// From here to the matching `back`, what is kept is noted. O(1).
    pub(crate) fn mark(&mut self) -> ConversionMemosMark {
        ConversionMemosMark {
            answers: [
                self.pairs.mark(),
                self.types.mark(),
                self.neutral_types.mark(),
                self.walked.mark(),
            ],
            blocked: self.blocked.len(),
        }
    }

    /// Takes back what was kept since a mark. O(what was kept since).
    pub(crate) fn back(&mut self, mark: ConversionMemosMark) {
        let [pairs, types, neutral_types, walked] = mark.answers;
        self.pairs.truncate(pairs);
        self.types.truncate(types);
        self.neutral_types.truncate(neutral_types);
        self.walked.truncate(walked);
        self.blocked.truncate(mark.blocked);
    }
}

impl Follows for ConversionMemos {
    fn entered(&mut self) {
        self.pairs.enter();
        self.types.enter();
        self.neutral_types.enter();
        self.walked.enter();
    }

    fn lifted(&mut self) {
        self.pairs.lift();
        self.types.lift();
        self.neutral_types.lift();
        self.walked.lift();
    }

    /// The answers that read a member of the block in work go, and so do
    /// the positions conversion skips, which are read off members by
    /// their key alone.
    fn position_moved(&mut self) {
        self.pairs.forget_positional();
        self.types.forget_positional();
        self.neutral_types.forget_positional();
        self.walked.forget_positional();
        self.skipped.clear();
        self.skipped_positions.clear();
    }
}
