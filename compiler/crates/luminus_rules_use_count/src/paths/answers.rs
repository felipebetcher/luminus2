//! The answers the search's choices rest on, kept for the replay to
//! check (`questions.rs`, The certificate): each at the point its path
//! was read to, in the order they were kept, so that a cut of the log
//! takes back the last ones first.
//!
//! Time: O(1) for each method. Space: an answer for each question that
//! stands.

use crate::value::Local;
use luminus_rules_block_in_work::run::Spot;
use luminus_structures::Map;

/// The answers kept for the replay to check (`questions.rs`, The
/// certificate), by the point each was read to, and those points in the
/// order the answers were kept.
#[derive(Default)]
pub(crate) struct Answers {
    // tidy(table): no answer: the answers left for the replay to check, by the point they stand
    // at; cut with the log
    at: Map<Point, Vec<Answer>>,
    kept: Vec<Point>,
}

impl Answers {
    /// Keeps an answer at the point it was read to. O(1).
    pub(crate) fn keep(&mut self, point: Point, answer: Answer) {
        self.at.entry(point).or_default().push(answer);
        self.kept.push(point);
    }

    /// The stamp of the answer kept last. O(1).
    pub(crate) fn last_stamp(&self) -> Option<u32> {
        let point = self.kept.last()?;
        Some(self.at.get(point)?.last()?.stamp)
    }

    /// Takes back the answer kept last. O(1).
    pub(crate) fn pop_last(&mut self) {
        if let Some(point) = self.kept.pop()
            && let Some(kept) = self.at.get_mut(&point)
        {
            kept.pop();
        }
    }

    /// The answers kept at a point, those a cut took back among them.
    /// O(1).
    pub(crate) fn at_point(&self, point: Point) -> &[Answer] {
        self.at.get(&point).map_or(&[], Vec::as_slice)
    }
}

/// An answer left at the point the path was read to (`questions.rs`, The
/// certificate): the stamp of the last event logged then, what
/// was asked and answered; and, where what it read is in a part walked
/// apart inside the record being written and placed nowhere yet, the
/// outermost such part, which stands where it comes to be placed
/// (`walked_apart`).
#[derive(Clone, Debug)]
pub(crate) struct Answer {
    pub(crate) stamp: u32,
    pub(crate) local: Local,
    pub(crate) path: Vec<u32>,
    pub(crate) walked_apart: Option<u32>,
    pub(crate) asked: Asked,
}

/// What a question asked, with its answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Asked {
    /// Where the slot of the local at the path was spent: by any use
    /// where `whole`, else by one that read a field of the local on the
    /// way; of the uses before the binding of `before`, where given.
    Spent {
        whole: bool,
        before: Option<Local>,
        spent: Option<Spot>,
    },
    /// Whether the log binds the local.
    Bound(bool),
}

impl Asked {
    /// Whether two answers agree: of a slot, whether it was spent.
    pub(crate) fn agrees(self, other: Self) -> bool {
        match (self, other) {
            (Self::Spent { spent, .. }, Self::Spent { spent: other, .. }) => {
                spent.is_some() == other.is_some()
            }
            _ => self == other,
        }
    }
}

/// Where a path was read to. A part walked later stands at the `Part`
/// that marks it, before what the part holds (`Marked`); otherwise the
/// path goes to where the log is written, the end of the record being
/// written with all it comes to hold (`Ending`), as the records its walk
/// logged are placed in it, some after the question.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Point {
    Marked(u32),
    Ending(u32),
}
