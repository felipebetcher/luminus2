//! What the rules keep beside the region of values: the answers they
//! found, which follow the refinements and the position as the answers
//! of evaluation do (`luminus_values`, `answers.rs`), and the tables of
//! what they read once of a member or a term.
//!
//! The region tells each refinement that comes into force or ends, and
//! each move of the position (`Follows`), so no rule has to remember to.
//! A checkpoint of the check marks these with the region, and a rollback
//! takes back what was kept since (`mark`, `back`).
//!
//! Time: O(1) to keep and to read; a rollback O(what was kept since its
//! mark). Space: one entry for each answer and each member or term read.

use luminus_structures::Map;
use luminus_terms::{Member, Term};
use luminus_values::answers::{Answers, AnswersMark, Stable, Waiting};
use luminus_values::value::{Environment, Follows, Neutral, Pair, Source, Value};

use crate::count::action::Ran;
use crate::work::entries::Leaned;

/// The answers and the tables the rules keep for one check.
pub(crate) struct Memos {
    /// What the values of bindings hold that may not end, by
    /// `LocalNode::holding`.
    pub(crate) holdings: Vec<crate::typing::holds::Holding>,
    /// The pairs of values a comparison found one (`convert.rs`).
    pub(crate) pairs: Answers<Pair, (), Stable>,
    /// The type found for a term in an environment (`forms.rs`).
    pub(crate) types: Answers<(Term, Environment), Value, Stable>,
    /// The type found for a neutral (`convert.rs`, `type_of_waiting`).
    pub(crate) neutral_types: Answers<Neutral, Value, Stable>,
    /// What conversion left blocked (`undecided.rs`): each a pair or two
    /// lists joined, which a `Blocked` names.
    pub(crate) blocked: Vec<crate::conversion::undecided::BlockedNode>,
    /// What the walk of a type found of a property, where the property
    /// is kept (`walk.rs`).
    pub(crate) walked:
        Answers<(crate::conversion::walk::Asked, Value), crate::conversion::walk::Kept, Waiting>,
    /// What the body of each function of the block in work ran, where it
    /// ran an action or leans on a member not decided yet (`action.rs`).
    pub(crate) ran: Map<Term, Ran>,
    /// What `ran` held for each key kept while a checkpoint is open,
    /// for its rollback.
    ran_before: Vec<(Term, Option<Ran>)>,
    /// Whether a declared function is an action by its type, by its block
    /// and its member.
    pub(crate) by_type: Map<(Source, Member), bool>,
    /// Whether a `type` needs a tag, by its block and its member
    /// (`matching.rs`).
    pub(crate) tags: Map<(Source, Member), bool>,
    /// The binders the type of a function calls through, for each
    /// function type read: a range of `called_positions`.
    pub(crate) called: Map<(Source, Term), (u32, u32)>,
    pub(crate) called_positions: Vec<u32>,
    /// For each member read, where its skipped positions start among
    /// `skipped_positions`, how many binders it has, and whether one is
    /// skipped (`convert.rs`).
    pub(crate) skipped: Map<(Source, Member), (u32, u32, bool)>,
    /// Whether each binder of those members is declared of a proposition
    /// or of a token type.
    pub(crate) skipped_positions: Vec<bool>,
    /// The members the provisional bindings lean on.
    pub(crate) provisional: Vec<Leaned>,
    /// How many checkpoints are open.
    checkpoints: u32,
}

/// What the memos were at a checkpoint (`Memos::mark`).
pub(crate) struct MemosMark {
    answers: [AnswersMark; 4],
    blocked: usize,
    ran: usize,
    provisional: Vec<Leaned>,
}

impl Memos {
    pub(crate) fn new() -> Self {
        Self {
            holdings: Vec::new(),
            pairs: Answers::new(),
            types: Answers::new(),
            neutral_types: Answers::new(),
            blocked: Vec::new(),
            walked: Answers::new(),
            ran: Map::default(),
            ran_before: Vec::new(),
            by_type: Map::default(),
            tags: Map::default(),
            called: Map::default(),
            called_positions: Vec::new(),
            skipped: Map::default(),
            skipped_positions: Vec::new(),
            provisional: Vec::new(),
            checkpoints: 0,
        }
    }

    /// Keeps what the body of a function ran, noted for a rollback.
    pub(crate) fn keep_ran(&mut self, function: Term, ran: Ran) {
        let before = self.ran.insert(function, ran);
        if self.checkpoints > 0 {
            self.ran_before.push((function, before));
        }
    }

    /// From here to the matching `back` or `commit`, what is kept is
    /// noted. The tables that answer for what their key alone says
    /// (`by_type`, `tags`, `called`, `skipped`, and the vectors their
    /// answers point into) are left to grow. O(what the bindings in work
    /// lean on).
    pub(crate) fn mark(&mut self) -> MemosMark {
        self.checkpoints += 1;
        MemosMark {
            answers: [
                self.pairs.mark(),
                self.types.mark(),
                self.neutral_types.mark(),
                self.walked.mark(),
            ],
            blocked: self.blocked.len(),
            ran: self.ran_before.len(),
            provisional: self.provisional.clone(),
        }
    }

    /// Takes back what was kept since a mark. O(what was kept since).
    pub(crate) fn back(&mut self, mark: MemosMark) {
        let [pairs, types, neutral_types, walked] = mark.answers;
        self.pairs.truncate(pairs);
        self.types.truncate(types);
        self.neutral_types.truncate(neutral_types);
        self.walked.truncate(walked);
        self.blocked.truncate(mark.blocked);
        for (function, before) in self.ran_before.drain(mark.ran..).rev() {
            match before {
                Some(ran) => self.ran.insert(function, ran),
                None => self.ran.remove(&function),
            };
        }
        self.provisional = mark.provisional;
        self.close();
    }

    /// Keeps what was kept since a mark.
    pub(crate) fn commit(&mut self) {
        self.close();
    }

    fn close(&mut self) {
        self.checkpoints -= 1;
        if self.checkpoints == 0 {
            self.ran_before.clear();
        }
    }
}

impl Follows for Memos {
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
