//! The hypotheses the levels of one question share read
//! (`HypothesesRead`): the reading of decided arithmetic
//! (`luminus_checker_theories`, `held.rs`) of the hypotheses a goal is
//! given, kept for the goals asked after it in the same question. A goal
//! one level down is given the hypotheses of the level above and one
//! more, so it reads that one alone: the levels of the search read each
//! hypothesis once, where each read all of them again before.
//!
//! **What the sources do.** An incremental SMT solver keeps its problem
//! across the questions asked of one context: what a context asserts is
//! added at a level, and popping the level takes it back (de Moura and
//! Bjørner, "Z3: An Efficient SMT Solver", 2008, its push and pop; the
//! SMT-LIB `push` and `pop`). Here a level is a hypothesis given, and
//! a goal pops to the longest prefix it shares with what is read.
//!
//! **Why it reads as a fresh reading does.** A goal reads the
//! hypotheses it is given in their order, then what the checker states
//! of their atoms, then its numbers and its statement. What is kept is
//! the first part alone, taken back to the last hypothesis given where
//! the goal is done (`back_to_given`), so the next goal reads its own
//! statement over the same problem a reading of its hypotheses from
//! nothing makes. That holds while a reading of a hypothesis reads the
//! same. So a hypothesis whose type holds an unknown is read again by
//! each goal, since what is solved meanwhile changes what it states; the
//! reading is kept for one question alone (`SearchKept::question_ends`),
//! under one refinement, since a branch's refinement may make two atoms
//! one (`SearchKept::hypotheses_read`); and an attempt given up drops it
//! (`SearchKept::back`): the attempt's values are taken back and their
//! handles given again, which the tables of the reading keyed by value
//! would read as the values they held (`luminus_values`, `shape.rs`).
//!
//! Time: a goal compares its hypotheses with those read, O(the
//! hypotheses given), and reads those after the prefix they share;
//! taking back is O(what was read since). Space: one reading, and a
//! mark of it for each hypothesis given.

use luminus_rules::{HeldMark, HeldReading, Refinement, Value};
use luminus_structures::Set;

/// The hypotheses given to the goals of one question, read into one
/// problem in the order given, each once.
pub struct HypothesesRead {
    reading: HeldReading,
    /// The refinement in force where they were read.
    refinement: Option<Refinement>,
    /// Where the reading stood with nothing read.
    empty: HeldMark,
    /// Each hypothesis given, in order, with where the reading stood
    /// after it.
    given: Vec<Given>,
    /// Each hypothesis read, by its place in the reading: those given,
    /// then what the goal in work read after them.
    hypotheses: Vec<(Value, Value)>,
    /// The hypotheses read, each once.
    // tidy(table): no answer: the hypotheses the problem read, so each is read once
    read: Set<(Value, Value)>,
}

/// A hypothesis given, and where the reading stood after it.
struct Given {
    hypothesis: (Value, Value),
    /// Whether its type held no unknown, so that it reads the same
    /// whatever is solved later: one that held one is read again.
    settled: bool,
    after: HeldMark,
    /// How many hypotheses were read with it.
    read: usize,
}

impl HypothesesRead {
    /// Nothing read, under `refinement`.
    #[must_use]
    pub fn new(refinement: Option<Refinement>) -> Self {
        let mut reading = HeldReading::new();
        let empty = reading.mark();
        Self {
            reading,
            refinement,
            empty,
            given: Vec::new(),
            hypotheses: Vec::new(),
            read: Set::default(),
        }
    }

    /// Keeps, of the hypotheses read, the longest prefix `given` begins
    /// with, and takes back the rest. How many of `given` are read.
    /// O(the prefix compared) beside what is taken back.
    pub fn begin(&mut self, given: &[(Value, Value)]) -> usize {
        let shared = self
            .given
            .iter()
            .zip(given)
            .take_while(|(read, asked)| read.settled && read.hypothesis == **asked)
            .count();
        self.truncate(shared);
        shared
    }

    /// The refinement in force where it was read.
    pub(crate) fn refinement(&self) -> Option<Refinement> {
        self.refinement
    }

    /// Whether a hypothesis is new to the reading: noted read, and its
    /// place the next; one read already is not read again.
    pub fn is_new(&mut self, hypothesis: (Value, Value)) -> bool {
        if !self.read.insert(hypothesis) {
            return false;
        }
        self.hypotheses.push(hypothesis);
        true
    }

    /// A hypothesis given is read (`is_new` and the reading of it): the
    /// next goal may keep it.
    pub fn given_read(&mut self, hypothesis: (Value, Value), settled: bool) {
        self.given.push(Given {
            hypothesis,
            settled,
            after: self.reading.mark(),
            read: self.hypotheses.len(),
        });
    }

    /// Takes back what was read after the last hypothesis given: what
    /// the goal in work read of its own. O(what it read).
    pub(crate) fn back_to_given(&mut self) {
        self.truncate(self.given.len());
    }

    /// Keeps the first `given` hypotheses given and what was read with
    /// them, and takes back the rest. O(what is taken back).
    fn truncate(&mut self, given: usize) {
        self.given.truncate(given);
        let (mark, read) = match self.given.last() {
            Some(last) => (last.after, last.read),
            None => (self.empty, 0),
        };
        self.reading.back(mark);
        for hypothesis in self.hypotheses.drain(read..) {
            self.read.remove(&hypothesis);
        }
    }

    /// The reading.
    #[must_use]
    pub fn reading(&self) -> &HeldReading {
        &self.reading
    }

    /// The reading, to read into.
    pub fn reading_mut(&mut self) -> &mut HeldReading {
        &mut self.reading
    }

    /// Each hypothesis read, by its place.
    #[must_use]
    pub fn hypotheses(&self) -> &[(Value, Value)] {
        &self.hypotheses
    }
}
