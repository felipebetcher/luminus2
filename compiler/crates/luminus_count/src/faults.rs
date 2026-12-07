//! What the count refuses (`Faults`): the faults the walk logs where it
//! stands and those the replay finds where its events stand, each with
//! the place it blames, and among them those the walk of the statement
//! in work logged, which a statement that fails says before what rests
//! on them. Written by the methods here alone: the walk and the replay
//! each say a fault, and neither reaches the list.
//!
//! Time: O(1) for each method but those that say their own. Space: one
//! entry for each fault, until the member's are taken.

use luminus_structures::Part;
use luminus_terms::Unknown;
use luminus_work::run::{FaultKind, Spot};

use crate::log::{Fault, Obligation};
use crate::value::Local;

/// The faults of the member in work, and those the walk of the
/// statement in work logged where it stood.
#[derive(Default)]
pub(crate) struct Faults {
    found: Vec<Fault>,
    /// The faults the walk of the statement in work logged where it
    /// stood, a call that is no term where nothing runs and an
    /// obligation judged at once: the same whenever the replay runs. A
    /// statement that fails says them, before what rests on them
    /// (`Check::statement_fails`), and one that stands says them with
    /// what its replay finds, among `found`.
    logged: Vec<Fault>,
}

/// Where the faults stood at a mark: each list by its length.
pub(crate) struct FaultsMark {
    found: usize,
    logged: usize,
}

impl Part for Faults {
    type Mark = FaultsMark;

    fn mark(&mut self) -> FaultsMark {
        let Self { found, logged } = self;
        FaultsMark {
            found: found.len(),
            logged: logged.len(),
        }
    }

    fn keep(&mut self, _: FaultsMark) {}

    fn back(&mut self, mark: FaultsMark) {
        self.found.truncate(mark.found);
        self.logged.truncate(mark.logged);
    }
}

impl Faults {
    /// A fault, whole.
    pub(crate) fn push(&mut self, fault: Fault) {
        self.found.push(fault);
    }

    /// A fault that blames `place`, about `local` where it is about one.
    pub(crate) fn fault_at(
        &mut self,
        place: Spot,
        kind: FaultKind,
        local: Option<Local>,
        other: Option<Spot>,
    ) {
        self.found.push(Fault {
            kind,
            local,
            path: Vec::new(),
            place,
            other,
            stuck: None,
            type_: None,
            found: None,
        });
    }

    /// A fault of an obligation, with the type it was owed of, and the
    /// unknown a value found stands for.
    pub(crate) fn obligation_fault(
        &mut self,
        place: Spot,
        kind: FaultKind,
        obligation: &Obligation,
    ) {
        self.fault_at(place, kind, None, None);
        if let Some(fault) = self.found.last_mut() {
            fault.type_ = obligation.type_();
            if let Obligation::Found { unknown, .. } = *obligation {
                fault.found = Some(unknown);
            }
        }
    }

    /// The fault found last, to say more of it.
    pub(crate) fn last_mut(&mut self) -> Option<&mut Fault> {
        self.found.last_mut()
    }

    /// How many faults were found: a mark to ask what was found since.
    pub(crate) fn count(&self) -> usize {
        self.found.len()
    }

    /// The fault found at a mark, where one was found since.
    pub(crate) fn since(&self, mark: usize) -> Option<&Fault> {
        self.found.get(mark)
    }

    /// Whether a fault of this kind was found. O(the faults).
    pub(crate) fn any_of(&self, kind: FaultKind) -> bool {
        self.found.iter().any(|fault| fault.kind == kind)
    }

    /// The fault found about what a value found stands for, where one
    /// was. O(the faults).
    pub(crate) fn about_found(&self, unknown: Unknown) -> Option<&Fault> {
        self.found.iter().find(|fault| fault.found == Some(unknown))
    }

    /// Keeps the fault the walk logged last among those it logged where
    /// it stood.
    pub(crate) fn logged_last(&mut self) {
        if let Some(fault) = self.found.last() {
            self.logged.push(fault.clone());
        }
    }

    /// Whether the walk of the statement in work logged an error where
    /// it stood. O(the faults it logged).
    pub(crate) fn logged_an_error(&self) -> bool {
        self.logged.iter().any(|fault| !fault.kind.is_warning())
    }

    /// The faults the walk of the statement in work logged, taken.
    pub(crate) fn take_logged(&mut self) -> Vec<Fault> {
        std::mem::take(&mut self.logged)
    }

    /// The faults of the member, taken.
    pub(crate) fn take_found(&mut self) -> Vec<Fault> {
        std::mem::take(&mut self.found)
    }

    /// Forgets the faults the walk logged, which are among those taken.
    pub(crate) fn forget_logged(&mut self) {
        self.logged.clear();
    }

    /// Forgets every fault, of a member given up.
    pub(crate) fn clear(&mut self) {
        self.found.clear();
        self.logged.clear();
    }
}
