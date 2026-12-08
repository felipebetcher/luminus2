//! What the path to where the search stands used: the search's questions
//! of the count of a statement in work, and the answers its choices rest
//! on, kept for the replay to check.
//!
//! The rules' count judges a statement once it is finished; the search
//! asks inside the statement in work, where parts are walked whose place
//! a rule says only when it takes them. The search's driver answers
//! (`replay/search.rs`): it reads the log in placement order onto the
//! engine the replay runs, past what is finished, and goes back on the
//! engine's trail to where what it read no longer stands. So a question
//! is answered by the rules of the count themselves, the uses' slots
//! (`replay/uses.rs`) and where control gets (`skeleton.rs`), and no
//! second reading of the log answers it.
//!
//! Each question is given where the search stands: none for where the
//! walk stands, or the mark of a part walked later, for the one search
//! answered there, which the checker keeps (`luminus_checker_state`,
//! `path_index.rs`, `StandingAt`). A use of a part walked later stands
//! where that part was marked, before what follows the mark though it
//! was logged after, as the final run reads it.
//!
//! **The count judges.** An answer here is a proposal: what the search
//! takes on the strength of it is logged as any part, and the replay of
//! the count of the finished statement refuses a token used twice or one
//! left (`replay.rs`). A wrong answer is then an error of the compiler in
//! a program that is right, never a wrong program accepted.
//!
//! **The certificate.** Each answer is left at the point the path was
//! read to, with the stamp of the last event logged then (`Answer`,
//! `Point`): the mark of a part walked later, or the record being
//! written, with the part walked apart and placed nowhere yet that holds
//! what the answer read, which stands where it comes to be placed; where
//! it comes to be placed nowhere, it holds nothing counted, and the
//! answer is read at its point as if the part were empty. The replay
//! reads the slot asked when it gets there, counting only the uses logged
//! by that stamp, and says a difference as a fault of the compiler
//! (`replay.rs`, `certify`). Whether an event stands on the path is not
//! kept: it chooses which paths the walk tries, and says nothing the
//! replay reads. An answer stands while the event it was given after
//! does: a checkpoint taken back cuts the log, and the answers past the
//! cut with it.
//!
//! Time: a question, that of the driver (`replay/search.rs`); keeping an
//! answer, O(the path and the records around the event it read), and
//! O(log of the events) for each answer a cut took back. Space: an answer
//! for each question that stands.

use crate::layer::Counting;
use crate::log::{CountKept, Event};
use crate::replay::search::Question;
use crate::value::Local;
use luminus_rules_block_in_work::run::Spot;
use luminus_structures::Map;

/// Where the binding of a local stands, in the order the count reads the
/// log: the time of the binding on the uses' clock (`replay/uses.rs`),
/// then its event. A binding of a part walked later, as the moves of a
/// request that waited, stands before what follows that part's mark,
/// though it was logged after.
pub type Order = (u32, u32);

/// The answers kept for the replay to check (the certificate, the top of
/// the module), by the point each was read to, and those points in the
/// order the answers were kept.
#[derive(Default)]
pub(crate) struct Answers {
    // tidy(table): no answer: the answers left for the replay to check, by the point they stand
    // at; cut with the log
    at: Map<Point, Vec<Answer>>,
    kept: Vec<Point>,
}

/// An answer left at the point the path was read to (the certificate,
/// the top of the module): the stamp of the last event logged then, what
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
    /// The length of the path of the part a statement on the path opened
    /// into names.
    Opened(Option<usize>),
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

impl Counting<'_, '_> {
    /// Where the path to where the search stands used `local`, or a part
    /// of it that holds the field path `path`: a use of the local, or of
    /// a field read of it on the way to the path, that stands on the path
    /// and not in an earlier branch of a `match` whose branches are still
    /// being walked. The search stands at `standing`, the mark of a part
    /// walked later it fills, or, with none, where the walk stands.
    pub fn path_spent(
        &mut self,
        local: Local,
        path: &[u32],
        standing: Option<u32>,
    ) -> Option<Spot> {
        self.spent_said(local, path, (true, None), standing)
    }

    /// As `path_spent`, of a use that stands before `before`: tokens a
    /// look takes together are in hand together where none was used
    /// before the last of them was bound.
    pub fn path_spent_before(
        &mut self,
        local: Local,
        path: &[u32],
        before: Order,
        standing: Option<u32>,
    ) -> Option<Spot> {
        // A binding before the log has no use of the log before it.
        let Some(&Event::Bind { local: before, .. }) = self.count.events().get(before.1 as usize)
        else {
            return None;
        };
        self.spent_said(local, path, (true, Some(before)), standing)
    }

    /// As `path_spent`, of a use that read a field of the local on the
    /// way: the field at `path` of a record a statement opened is the
    /// name it gave the field, and a use of the record whole is the
    /// opening's.
    pub fn path_spent_through_field(
        &mut self,
        local: Local,
        path: &[u32],
        standing: Option<u32>,
    ) -> Option<Spot> {
        self.spent_said(local, path, (false, None), standing)
    }

    /// Asks the driver where the slot of a local at a path was spent, and
    /// keeps the answer for the replay to check.
    fn spent_said(
        &mut self,
        local: Local,
        path: &[u32],
        (whole, before): (bool, Option<Local>),
        standing: Option<u32>,
    ) -> Option<Spot> {
        let question = Question::Spent {
            local,
            path,
            whole,
            before,
        };
        let asked = self.driver_says(question, standing);
        self.keep_answer((local, path), asked, standing, None);
        match asked {
            Asked::Spent { spent, .. } => spent,
            Asked::Opened(_) | Asked::Bound(_) => None,
        }
    }

    /// Where the binding of a local stands (`Order`), where the log binds
    /// it; none for one bound before the log of the definition in work
    /// began.
    pub fn path_bound_at(&mut self, local: Local) -> Option<Order> {
        let bound = self.driver_bound_at(local);
        // The part walked apart that holds what the answer read is the
        // one that holds the binding.
        let at = bound.map(|(_, at)| at);
        self.keep_answer((local, &[]), Asked::Bound(bound.is_some()), None, at);
        bound
    }

    /// Where a statement on the path to where the search stands opened
    /// `local`, or a part of it that holds `path`, into names, one for
    /// each field: the length of the path of the part opened, the least
    /// where several were. Its fields are those names, and a search reads
    /// them and not the local.
    pub fn path_opened_into_names(
        &mut self,
        local: Local,
        path: &[u32],
        standing: Option<u32>,
    ) -> Option<usize> {
        let asked = self.driver_says(Question::Opened { local, path }, standing);
        self.keep_answer((local, path), asked, standing, None);
        match asked {
            Asked::Opened(opened) => opened,
            Asked::Spent { .. } | Asked::Bound(_) => None,
        }
    }

    /// Whether the event at `at` stands on the path to where the search
    /// stands, as a use there would: before where the path ends, and in no
    /// earlier branch of a `match` whose path did not get to its end or
    /// whose branches are still walked.
    pub fn on_the_path(&mut self, at: u32, standing: Option<u32>) -> bool {
        self.driver_on_the_path(at, false, standing)
    }

    /// Whether a claim on a token logged at `at` stands on the path to
    /// where the search stands: as `on_the_path`, and before the mark of
    /// the part walked later the search fills.
    pub fn claim_on_the_path(&mut self, at: u32, standing: Option<u32>) -> bool {
        self.driver_on_the_path(at, true, standing)
    }

    /// Keeps an answer beside the point the path was read to, where the
    /// search stands or else the record being written, and the replay
    /// reads that point and checks it; the answers a cut took back go
    /// first. What the answer read is the event at `read`, or else the
    /// last. O(the path, and the records around what it read).
    fn keep_answer(
        &mut self,
        (local, path): (Local, &[u32]),
        asked: Asked,
        standing: Option<u32>,
        read: Option<u32>,
    ) {
        let Some(last) = self.count.log_length().checked_sub(1) else {
            return;
        };
        let point =
            standing.map_or_else(|| Point::Ending(self.count.record_writing()), Point::Marked);
        let stamp = self.count.log_stamp(last);
        let walked_apart = match point {
            Point::Marked(_) => None,
            Point::Ending(writing) => self
                .count
                .walked_apart_holding(read.unwrap_or(last), writing),
        };
        self.count.answers_cut();
        let answers = self.count.answers_mut();
        answers.at.entry(point).or_default().push(Answer {
            stamp,
            local,
            path: path.to_vec(),
            walked_apart,
            asked,
        });
        answers.kept.push(point);
    }
}

impl CountKept {
    /// Takes back the answers past a cut of the log: an answer stands
    /// while the event it was given after does, and those kept later
    /// were given after later events. O(log of the events) for each.
    fn answers_cut(&mut self) {
        while let Some(&point) = self.answers().kept.last() {
            let stamp = self.answers().at.get(&point).and_then(|kept| kept.last());
            if stamp.is_some_and(|answer| self.log_stands(answer.stamp)) {
                return;
            }
            let answers = self.answers_mut();
            answers.kept.pop();
            if let Some(kept) = answers.at.get_mut(&point) {
                kept.pop();
            }
        }
    }

    /// The outermost part walked apart inside `writing`, placed nowhere
    /// yet, that holds the event at `at`: none where every record around
    /// the event up to `writing` is placed. O(the records around it).
    fn walked_apart_holding(&self, at: u32, writing: u32) -> Option<u32> {
        let mut outermost = None;
        let mut record = Some(self.logged_in(at));
        while let Some(inside) = record
            && inside != writing
        {
            if !self.said(inside) {
                outermost = Some(inside);
            }
            record = self.record_within(inside);
        }
        outermost.filter(|_| record.is_some())
    }

    /// The answers kept at a point for the replay to check, of those
    /// that still stand. O(the answers × log of the events).
    pub(crate) fn answers_at(&self, point: Point) -> Vec<Answer> {
        self.answers()
            .at
            .get(&point)
            .map_or_else(Vec::new, |answers| {
                answers
                    .iter()
                    .filter(|answer| self.log_stands(answer.stamp))
                    .cloned()
                    .collect()
            })
    }
}
