//! What the block said, a part of the checker (`checker.rs`,
//! `Checker::said`): the diagnostics in order, those that rest on an
//! error said before them, the parts that failed and what each said, and
//! the rules' note of the errors said, and the evidence of each failure
//! that rested on a member that failed. Where a part that failed stood
//! on the log is a `Point`, which `path_index.rs` makes and reads. Every diagnostic of the block is
//! written through one door, `say`; `Checker::error` and
//! `Checker::error_found_by` make one at a place of the statement in work
//! and say it.
//!
//! **An attempt.** Each log is cut back to its length, and the rules'
//! note to its mark. O(1) to mark; going back O(what was said since).

use luminus_diagnostics::Diagnostic;
use luminus_names::names::Place;
use luminus_structures::{Part, Set};

use crate::logs::Appended;

/// What the block said so far.
pub struct Said {
    /// The rules' note of the errors said of the block, which the one
    /// door of what is said notes (`say`) and the admission of the block
    /// takes back (`Judged::admit`), lent by the check as it is made.
    errors_said: luminus_rules::ErrorsSaid,
    diagnostics: Appended<Diagnostic<Place>>,
    /// The diagnostics, by their place in `diagnostics`, that rest on an
    /// error said before them in their statement: withdrawn where the
    /// statement ends (`withdraw_resting`).
    resting: Appended<usize>,
    /// The parts that failed and were walked past, each with the errors
    /// it said and where it stood (`checker.rs`, `failing`).
    failed: Appended<FailedPart>,
    /// The evidence of each failure that rested on a member that failed,
    /// whose error was said with it, and which says nothing of its own
    /// (`rests_on_failure`).
    rested: Appended<luminus_rules::terms::Failed>,
}

/// A part that failed, as the question of what rests on it reads it
/// (`unknowns.rs`, `failed_before`): the errors it said, by their places
/// among those said, and where on the log it stood.
struct FailedPart {
    said: std::ops::Range<usize>,
    at: Point,
}

/// Where what was said stood as an attempt began.
pub struct Mark {
    errors_said: luminus_rules::ErrorsSaidMark,
    diagnostics: usize,
    resting: usize,
    failed: usize,
    rested: usize,
}

impl Said {
    /// Nothing said yet, noted on the rules' note `errors_said`.
    pub(crate) fn new(errors_said: luminus_rules::ErrorsSaid) -> Self {
        Self {
            errors_said,
            diagnostics: Appended::default(),
            resting: Appended::default(),
            failed: Appended::default(),
            rested: Appended::default(),
        }
    }

    /// What the block said so far, in order.
    pub fn said(&self) -> &[Diagnostic<Place>] {
        &self.diagnostics
    }

    /// Says a diagnostic: the one door every diagnostic of the block is
    /// written through (`Checker::error`, `say_all`). An error is noted
    /// on the rules' note too (`ErrorsSaid`), so the block it is said of
    /// is not admitted.
    pub fn say(&mut self, diagnostic: Diagnostic<Place>) {
        if diagnostic.code.severity() == luminus_diagnostics::Severity::Error {
            self.errors_said.note();
        }
        self.diagnostics.push(diagnostic);
    }

    /// A failure rests on a member that failed, whose error was said with
    /// it (`luminus_rules`, `terms::Failed`): it says nothing of its own,
    /// as rustc takes an `ErrorGuaranteed`, and the block, which read
    /// what failed, is not admitted (`ErrorsSaid`). O(1).
    pub fn rests_on_failure(&mut self, failed: luminus_rules::terms::Failed) {
        self.errors_said.note();
        self.rested.push(failed);
    }

    /// Whether a failure of the block rested on a member that failed
    /// (`rests_on_failure`). O(1).
    pub fn rested_on_failure(&self) -> bool {
        !self.rested.is_empty()
    }

    /// Says each diagnostic, in order.
    pub fn say_all(&mut self, said: impl IntoIterator<Item = Diagnostic<Place>>) {
        for diagnostic in said {
            self.say(diagnostic);
        }
    }

    /// Where the part that failed and said the diagnostic at `said`
    /// stood on the log, none where no part that failed said it: such
    /// an error stopped its statement, or was said where the walk went
    /// on past it, at no point kept. O(the parts that failed in the
    /// block in work since its last statement ended).
    pub(crate) fn failed_at(&self, said: usize) -> Option<Point> {
        self.failed
            .iter()
            .rev()
            .find(|failed| failed.said.contains(&said))
            .map(|failed| failed.at)
    }

    /// A part that failed stood at `at` on the log, and said the
    /// diagnostics since the first `from`.
    pub(crate) fn failed(&mut self, from: usize, at: Point) {
        let said = from..self.diagnostics.len();
        self.failed.push(FailedPart { said, at });
    }

    /// Notes that what was said since the first `from` diagnostics rests
    /// on an error said before it in its statement, which was taken back
    /// by none: it is withdrawn where the statement ends
    /// (`withdraw_resting`), outside every attempt. O(what it notes).
    pub fn rests_since(&mut self, from: usize) {
        let said = self.diagnostics.len();
        self.resting.extend(from..said);
    }

    /// Withdraws what rests on an error said before it (`rests_since`),
    /// where a top-level statement ends, and forgets where its parts that
    /// failed stood, which no question reads after it. O(what was said).
    pub fn withdraw_resting(&mut self) {
        self.failed.clear();
        let resting: Set<usize> = self.resting.take().into_iter().collect();
        if resting.is_empty() {
            return;
        }
        let said = self.diagnostics.take();
        self.diagnostics.extend(
            said.into_iter()
                .enumerate()
                .filter(|(at, _)| !resting.contains(at))
                .map(|(_, diagnostic)| diagnostic),
        );
    }

    /// Takes back what was said since the first `from` diagnostics, for
    /// whoever says again those it keeps (`say`). An error taken back
    /// stays noted (`ErrorsSaid`), which only an attempt given up takes
    /// back. A part that failed and said one of them is forgotten, and
    /// what is said again stood at no point kept.
    pub fn take_said_since(&mut self, from: usize) -> Vec<Diagnostic<Place>> {
        self.failed.retain(|failed| failed.said.end <= from);
        self.diagnostics.split_off(from)
    }

    /// What was said where the block ends, and the rules' note of it.
    pub(crate) fn into_ended(self) -> (Vec<Diagnostic<Place>>, luminus_rules::ErrorsSaid) {
        (self.diagnostics.into_vec(), self.errors_said)
    }
}

/// Every field is named in `mark`, with how it comes back.
impl Part for Said {
    type Mark = Mark;

    fn mark(&mut self) -> Mark {
        let Self {
            errors_said,
            diagnostics,
            resting,
            failed,
            rested,
        } = self;
        Mark {
            errors_said: errors_said.mark(),
            diagnostics: diagnostics.mark(),
            resting: resting.mark(),
            failed: failed.mark(),
            rested: rested.mark(),
        }
    }

    fn keep(&mut self, mark: Mark) {
        self.diagnostics.keep(mark.diagnostics);
        self.resting.keep(mark.resting);
        self.failed.keep(mark.failed);
        self.rested.keep(mark.rested);
    }

    fn back(&mut self, mark: Mark) {
        self.diagnostics.back(mark.diagnostics);
        self.resting.back(mark.resting);
        self.failed.back(mark.failed);
        self.rested.back(mark.rested);
        self.errors_said.back(mark.errors_said);
    }
}

/// Where the walk stands on the log, kept for a part that failed there
/// (`checker.rs`, `failing`): the record it writes, and the last event
/// of that record before it, none at the record's start. A point is no
/// event: what comes after it on the log is logged after its part was
/// taken back.
#[derive(Clone, Copy, Debug)]
pub struct Point {
    pub(crate) record: u32,
    pub(crate) after: Option<u32>,
}
