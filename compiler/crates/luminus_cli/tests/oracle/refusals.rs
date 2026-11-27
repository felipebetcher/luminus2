//! Every reason the kernel refuses a block for, and what reaches it.
//!
//! `reached` is matched over `Wrong` and `FaultKind` with no rest, and
//! gives each reason its place in `reasons`: a reason the kernel gains
//! does not compile here until it is said which mutant reaches it, or
//! why no block can, and `whole` fails until it is in the list. A whole
//! run of the test fails where a reason said to be reached by a mutant
//! is the answer to none (`main.rs`).

use luminus_kernel::{FaultKind, Wrong};

/// What reaches a reason.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reach {
    /// A mutant of a block of `tests/`.
    Mutant,
    /// No mutant yet: a block reaches it, and the mutant that would is
    /// said. The run lists each, so the debt is read at every run.
    Owed(&'static str),
    /// No block, for the reason given.
    Never(&'static str),
}

/// The place of a reason in `reasons`, and what reaches it.
pub fn reached(reason: Wrong) -> (usize, Reach) {
    use Reach::{Mutant, Never, Owed};
    match reason {
        Wrong::Bound(_) => (0, Mutant),
        Wrong::Malformed => (1, Mutant),
        Wrong::Undeclared => (2, Mutant),
        Wrong::Misplaced => (
            60,
            Never("the kernel's driver takes each part where it walked it"),
        ),
        Wrong::PartDropped => (
            89,
            Never("the kernel's driver takes or gives up each part it walks"),
        ),
        Wrong::Given(given) => (
            match given {
                luminus_kernel::Given::NotOpen => 90,
                luminus_kernel::Given::Twice => 91,
                luminus_kernel::Given::OutOfScope => 92,
                luminus_kernel::Given::Type => 93,
            },
            Never("a frozen block holds no open entry; the kernel's tests give each refusal"),
        ),
        Wrong::FrontOpen => (94, Never("the kernel's driver opens no statement in front")),
        Wrong::NotAdmitted => (3, Mutant),
        Wrong::Recursion => (4, Mutant),
        Wrong::Position => (
            5,
            Never("a builder writes each member at the position its clock gives"),
        ),
        Wrong::Mismatch => (6, Mutant),
        Wrong::NotRefuted => (69, Mutant),
        Wrong::Unread => (87, Mutant),
        Wrong::Unfitted => (
            88,
            Never("only a proposer applies a member to values; the kernel's driver reads terms"),
        ),
        Wrong::NotAType => (7, Mutant),
        Wrong::NotAFunction => (8, Mutant),
        Wrong::ArgumentCount => (9, Mutant),
        Wrong::FunctionUnexpected => (10, Mutant),
        Wrong::BinderCount => (11, Mutant),
        Wrong::Kind => (12, Mutant),
        Wrong::Mark => (13, Mutant),
        Wrong::NotAnInductive => (14, Mutant),
        Wrong::BranchCount => (15, Mutant),
        Wrong::MissingBranch(_) => (16, Mutant),
        Wrong::HypothesisType => (17, Mutant),
        Wrong::NeverFits => (
            18,
            Owed(
                "a statement that takes a value of `Vector(T, k)` apart as `.Prepend` takes, \
                 in its place, a local of `Vector(T, .Zero)`: no program has two such locals",
            ),
        ),
        Wrong::SequenceUnexpected => (19, Mutant),
        Wrong::Positivity => (20, Mutant),
        Wrong::OfItsThreadStored => (
            86,
            Owed(
                "the type of a field of a `type` replaced by a former of its thread, a `Mask`: \
                 no operator writes the type of a field",
            ),
        ),
        Wrong::FieldCount => (21, Mutant),
        Wrong::TupleUnexpected => (22, Mutant),
        Wrong::NotARecord => (23, Mutant),
        Wrong::NoCell => (
            73,
            Owed(
                "the address of a field whose number is that of an erased field of the same \
                 record: no program takes the address of a field of a record with one",
            ),
        ),
        Wrong::Cut => (
            75,
            Owed(
                "a cut stating the pieces of the cut of another access of the block: no \
                 program yet cuts two accesses of two types",
            ),
        ),
        Wrong::Mend => (76, Mutant),
        Wrong::NotAFieldAddress => (
            78,
            Owed(
                "a call of `outer` whose `field` is the address `at` it is given in place of \
                 the address of a field: no operator writes another address of the same type",
            ),
        ),
        Wrong::CellType => (
            74,
            Owed(
                "the address of a field stating the type of the address of another field of \
                 the record of another type: no program takes two such addresses",
            ),
        ),
        Wrong::RecordMatched => (24, Mutant),
        Wrong::FormerType => (25, Mutant),
        Wrong::ConstructorResult => (26, Mutant),
        Wrong::ProofNotShown => (27, Mutant),
        Wrong::KnownShape => (28, Mutant),
        Wrong::NoNumber => (29, Mutant),
        Wrong::DoesNotFit => (30, Mutant),
        Wrong::ListUnexpected => (
            31,
            Never(
                "a list states its type, whose head must mention the known `List` first \
                 (`typing.rs`, `infer_literal`); only a block that states `List` of a \
                 definition reaches it, which `KnownShape` refuses after",
            ),
        ),
        Wrong::NoRule => (32, Mutant),
        Wrong::ActionNotStated => (33, Mutant),
        Wrong::ActionNotWitnessed => (34, Mutant),
        Wrong::NewValueInsideExpression => (35, Mutant),
        Wrong::Level => (36, Mutant),
        Wrong::KeyOutOfPlace => (61, Mutant),
        Wrong::CopyFails => (
            84,
            Owed(
                "a `Type` argument of a call written `Poison`, where the callee binds a \
                 value of that type that runs and the call gives none: a binder the call \
                 gives takes a value of the type written before, since `poison` is held \
                 `ghost`; a lambda that captures nothing is a member of its own, and one \
                 that captures a value is LUS4004; so only a statement is left, whose \
                 value comes from a call that gives a `T`, a shape no licence reads yet",
            ),
        ),
        Wrong::InstanceGrows => (82, Mutant),
        Wrong::MayNotEnd => (66, Mutant),
        Wrong::Fault(fault) => match fault {
            FaultKind::UsedTwice => (37, Mutant),
            FaultKind::NeverUsed => (38, Mutant),
            FaultKind::BranchesDisagree => (39, Mutant),
            FaultKind::Copied => (40, Mutant),
            FaultKind::PartLeft => (
                41,
                Owed(
                    "a field read of a record built in place, whose other field is marked \
                     `linear`: no program reads a field of a value it builds",
                ),
            ),
            FaultKind::ErasedUsed => (42, Mutant),
            FaultKind::TokenWhereValueRuns => (43, Mutant),
            FaultKind::Captured => (44, Mutant),
            FaultKind::CaptureOfFactNotObjective => (
                85,
                Owed(
                    "a mention, in a lambda, of a local of `In(v)` outside it, put where the \
                     lambda mentions a local of another type: no operator writes a mention of \
                     another local",
                ),
            ),
            FaultKind::ErasedFunctionRuns => (45, Mutant),
            FaultKind::NothingToLookAt => (46, Mutant),
            FaultKind::NoTermWhereNothingRuns => (47, Mutant),
            FaultKind::CalledThroughNotKnown => (
                48,
                Owed(
                    "the argument a callee's type calls through, a definition, is a \
                     definition the block states an action, of the same type: no program \
                     has two such definitions in one block",
                ),
            ),
            FaultKind::MarkDoesNotFit => (49, Mutant),
            FaultKind::FieldNotObjective => (50, Mutant),
            FaultKind::DataOutOfProof => (51, Mutant),
            FaultKind::QuotientRead => (52, Mutant),
            FaultKind::TrackedOnFree => (53, Never("a warning: the block stands")),
            FaultKind::CountedInGhostFunction => (54, Never("a warning: the block stands")),
            FaultKind::ClassDoesNotBelong => (55, Mutant),
            FaultKind::BareType => (56, Mutant),
            FaultKind::DeclaredValueNothingGives => (57, Mutant),
            FaultKind::DefaultWhereItRuns => (58, Mutant),
            FaultKind::Waits => (59, Never("the kernel's run has no unknown")),
            FaultKind::NotClosed => (
                62,
                Owed(
                    "a statement that binds a variable of a function that runs, of a type \
                     whose values exist where code runs, made a constant",
                ),
            ),
            FaultKind::JoinCaptured => (
                64,
                Owed("the function of a join point that reads a value used once of its scope"),
            ),
            FaultKind::CalledThroughMayNotEnd => (
                70,
                Owed(
                    "the argument of a binder its function's type calls through made a mention \
                     of a definition stated not to end: no operator writes such a mention",
                ),
            ),
            FaultKind::MayNotEndErased => (
                67,
                Owed(
                    "a mention of a definition stated not to end, put in a type: no operator \
                     moves a mention into an erased position",
                ),
            ),
            FaultKind::JoinNotCalled => (
                65,
                Owed("the name of a join point given as an argument where code runs"),
            ),
            FaultKind::UndecidedPath => (68, Mutant),
            FaultKind::ChosenInProgram => (
                77,
                Owed(
                    "a key written on a binder of a function type that is the type of a \
                     binder in the program: no operator writes `constant` on a binder",
                ),
            ),
            FaultKind::NoLayout => (83, Mutant),
            FaultKind::NotInHand => (
                72,
                Owed(
                    "`held` of a value that is no name held in the program: no operator writes a call of it",
                ),
            ),
            FaultKind::FrameMarkOutOfPlace => (
                71,
                Owed(
                    "the mark of a cell in the frame given where its cell does not end, as \
                     the result of the function: no operator moves a mark",
                ),
            ),
            FaultKind::CheckerMemoryEscapes => (
                2035,
                Owed(
                    "a constant whose value holds an address an allocation gave in the \
                     checker's memory: no operator writes a call of an allocator",
                ),
            ),
            FaultKind::StepWhereOpened => (
                79,
                Owed(
                    "a call of a function that runs, moved between the call that gives an \
                     `Opened` of an `.Atomic` invariant and the one that takes it: no operator \
                     moves a statement",
                ),
            ),
            FaultKind::OpenedPassed => (80, Mutant),
            FaultKind::InstructionNotAdmitted => (
                81,
                Owed(
                    "the address of a sequential instruction, under a `.Sequential(cells)` \
                     invariant, swapped for another of the same type: no program of `tests/` \
                     holds two",
                ),
            ),
            FaultKind::Stuck => (
                63,
                Owed(
                    "a statement that binds a call of a declared function that gives no \
                     type, made a constant",
                ),
            ),
        },
    }
}

/// Every reason, in the order of their places.
pub fn reasons() -> Vec<Wrong> {
    use FaultKind as F;
    let faults = [
        F::UsedTwice,
        F::NeverUsed,
        F::BranchesDisagree,
        F::Copied,
        F::PartLeft,
        F::ErasedUsed,
        F::TokenWhereValueRuns,
        F::Captured,
        F::ErasedFunctionRuns,
        F::NothingToLookAt,
        F::NoTermWhereNothingRuns,
        F::CalledThroughNotKnown,
        F::MarkDoesNotFit,
        F::FieldNotObjective,
        F::DataOutOfProof,
        F::QuotientRead,
        F::TrackedOnFree,
        F::CountedInGhostFunction,
        F::ClassDoesNotBelong,
        F::BareType,
        F::DeclaredValueNothingGives,
        F::DefaultWhereItRuns,
        F::Waits,
    ];
    let mut reasons = vec![
        Wrong::Bound(luminus_kernel::Budget::Steps),
        Wrong::Malformed,
        Wrong::Undeclared,
        Wrong::NotAdmitted,
        Wrong::Recursion,
        Wrong::Position,
        Wrong::Mismatch,
        Wrong::NotAType,
        Wrong::NotAFunction,
        Wrong::ArgumentCount,
        Wrong::FunctionUnexpected,
        Wrong::BinderCount,
        Wrong::Kind,
        Wrong::Mark,
        Wrong::NotAnInductive,
        Wrong::BranchCount,
        Wrong::MissingBranch(0),
        Wrong::HypothesisType,
        Wrong::NeverFits,
        Wrong::SequenceUnexpected,
        Wrong::Positivity,
        Wrong::FieldCount,
        Wrong::TupleUnexpected,
        Wrong::NotARecord,
        Wrong::RecordMatched,
        Wrong::FormerType,
        Wrong::ConstructorResult,
        Wrong::ProofNotShown,
        Wrong::KnownShape,
        Wrong::NoNumber,
        Wrong::DoesNotFit,
        Wrong::ListUnexpected,
        Wrong::NoRule,
        Wrong::ActionNotStated,
        Wrong::ActionNotWitnessed,
        Wrong::NewValueInsideExpression,
        Wrong::Level,
    ];
    reasons.extend(faults.map(Wrong::Fault));
    reasons.push(Wrong::Misplaced);
    reasons.push(Wrong::KeyOutOfPlace);
    reasons.push(Wrong::Fault(F::NotClosed));
    reasons.push(Wrong::Fault(F::Stuck));
    reasons.push(Wrong::Fault(F::JoinCaptured));
    reasons.push(Wrong::Fault(F::JoinNotCalled));
    reasons.push(Wrong::MayNotEnd);
    reasons.push(Wrong::Fault(F::MayNotEndErased));
    reasons.push(Wrong::Fault(F::UndecidedPath));
    reasons.push(Wrong::NotRefuted);
    reasons.push(Wrong::Fault(F::CalledThroughMayNotEnd));
    reasons.push(Wrong::Fault(F::FrameMarkOutOfPlace));
    reasons.push(Wrong::Fault(F::NotInHand));
    reasons.push(Wrong::NoCell);
    reasons.push(Wrong::CellType);
    reasons.push(Wrong::Cut);
    reasons.push(Wrong::Mend);
    reasons.push(Wrong::Fault(F::ChosenInProgram));
    reasons.push(Wrong::NotAFieldAddress);
    reasons.push(Wrong::Fault(F::StepWhereOpened));
    reasons.push(Wrong::Fault(F::OpenedPassed));
    reasons.push(Wrong::Fault(F::InstructionNotAdmitted));
    reasons.push(Wrong::InstanceGrows);
    reasons.push(Wrong::Fault(F::NoLayout));
    reasons.push(Wrong::CopyFails);
    reasons.push(Wrong::Fault(F::CaptureOfFactNotObjective));
    reasons.push(Wrong::OfItsThreadStored);
    reasons.push(Wrong::Unread);
    reasons.push(Wrong::Unfitted);
    reasons.push(Wrong::PartDropped);
    reasons.extend(
        [
            luminus_kernel::Given::NotOpen,
            luminus_kernel::Given::Twice,
            luminus_kernel::Given::OutOfScope,
            luminus_kernel::Given::Type,
        ]
        .map(Wrong::Given),
    );
    reasons.push(Wrong::FrontOpen);
    reasons
}

/// Whether `reasons` holds every reason `reached` places: each place
/// once, from zero on.
pub fn whole() -> Result<(), String> {
    for (index, reason) in reasons().into_iter().enumerate() {
        let (place, _) = reached(reason);
        if place != index {
            return Err(format!(
                "{reason:?} is at {index} in `reasons` and at {place} in `reached`"
            ));
        }
    }
    Ok(())
}
