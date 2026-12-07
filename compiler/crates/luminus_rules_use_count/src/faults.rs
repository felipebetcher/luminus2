//! What the count refuses (`Faults`), and what one refusal is (`Fault`):
//! the faults the walk logs where it stands and those the replay finds
//! where its events stand, each with the place it blames, and among them
//! those the walk of the statement in work logged, which a statement that
//! fails says before what rests on them. Written by the methods here alone: the walk and the replay
//! each say a fault, and neither reaches the list.
//!
//! Time: O(1) for each method but those that say their own. Space: one
//! entry for each fault, until the member's are taken.

use luminus_rules_block_in_work::run::{FaultKind, Spot};
use luminus_structures::Part;
use luminus_terms::Unknown;

use crate::value::{Local, Value};

/// One refusal of the classes or of the count.
#[derive(Clone, Debug)]
pub struct Fault {
    pub kind: FaultKind,
    /// The local it is about, where it is about one.
    pub local: Option<Local>,
    /// The fields from the local to the part it is about.
    pub path: Vec<u32>,
    pub place: Spot,
    /// The first use, or where the path ends.
    pub other: Option<Spot>,
    /// What a part the checker computes stopped at, for `Stuck`.
    pub stuck: Option<StuckAt>,
    /// The type of the value the fault is about, where the rule had it:
    /// the scrutinee of a `match` that runs on a value out of the program.
    pub type_: Option<Value>,
    /// The unknown a value found stands for, where the fault is about one
    /// (`Obligation::Found`).
    pub found: Option<Unknown>,
}

/// What stops the computation of a part the checker computes.
#[derive(Clone, Copy, Debug)]
pub enum StuckAt {
    /// A variable that is no key of the definition in work.
    Local(Local),
    /// A call of a member that does not unfold there: a declared one
    /// with no equation, one that may not end or is an action, or one
    /// whose cycle is not whole. It holds the call, for whoever names it.
    Call(Value),
    /// An unknown that is not solved.
    Unknown,
    /// A branch on a subject the checker does not compute, which it
    /// holds, where a constant a part wrote meets its other paths
    /// (`Computes::Meeting`): it was written on a path the checker does
    /// not decide (LUS2034).
    Path(Value),
    /// An address of the checker's memory (LUS2035).
    Allocated,
    /// A value of a type used once, which a constant would copy wherever
    /// it is read (LUS2018).
    UsedOnce,
}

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
