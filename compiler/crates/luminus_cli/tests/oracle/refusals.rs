//! Every reason the kernel refuses a block for, and what reaches it.
//!
//! One list holds each reason once, with what reaches it, and writes
//! `reached`, matched over `Wrong` and `FaultKind` with no rest, and
//! `reasons`, every reason in that order: a reason the kernel gains does
//! not compile here until it is said which mutant reaches it, or why no
//! block can, and two entries of one reason are a pattern no reason
//! reaches, which the lints refuse. A whole run of the test fails where
//! a reason said to be reached by a mutant is the answer to none
//! (`mod.rs`, `finish`).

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

/// Writes `reached`, `reasons` and `whole` from one entry for each
/// reason, as `reasons!` is given them: the reason, or its pattern with
/// a reason of it where the pattern binds a value (`pattern = example`),
/// and what reaches it.
macro_rules! reasons_read {
    (@ [$($arm:tt)*] [$($example:expr),*] [$($check:tt)*]) => {
        /// What reaches a reason.
        pub fn reached(reason: Wrong) -> Reach {
            use Reach::{Mutant, Never, Owed};
            match reason {
                $($arm)*
            }
        }

        /// Every reason, in the order of the list.
        pub fn reasons() -> Vec<Wrong> {
            vec![$($example),*]
        }

        /// Whether each reason the list gives of a pattern that binds a
        /// value is one of that pattern.
        pub fn whole() -> Result<(), String> {
            $($check)*
            Ok(())
        }
    };
    (@ [$($arm:tt)*] [$($example:expr),*] [$($check:tt)*]
        $($reason:ident)::+ => $reach:expr, $($rest:tt)*) => {
        reasons_read!(
            @ [$($arm)* $($reason)::+ => $reach,] [$($example,)* $($reason)::+] [$($check)*]
            $($rest)*
        );
    };
    (@ [$($arm:tt)*] [$($example:expr),*] [$($check:tt)*]
        $($reason:ident)::+ ($($inner:ident)::+) => $reach:expr, $($rest:tt)*) => {
        reasons_read!(
            @ [$($arm)* $($reason)::+($($inner)::+) => $reach,]
            [$($example,)* $($reason)::+($($inner)::+)]
            [$($check)*]
            $($rest)*
        );
    };
    (@ [$($arm:tt)*] [$($example:expr),*] [$($check:tt)*]
        $pattern:pat = $new:expr => $reach:expr, $($rest:tt)*) => {
        reasons_read!(
            @ [$($arm)* $pattern => $reach,] [$($example,)* $new]
            [$($check)*
                if !matches!($new, $pattern) {
                    return Err(format!("{:?} is listed under another pattern", $new));
                }
            ]
            $($rest)*
        );
    };
}

/// What `reasons!` is given, read an entry at a step.
macro_rules! reasons {
    ($($entries:tt)*) => {
        reasons_read!(@ [] [] [] $($entries)*);
    };
}

reasons! {
    Wrong::Bound(_) = Wrong::Bound(luminus_kernel::Budget::Steps) => Mutant,
    Wrong::Malformed => Mutant,
    Wrong::Undeclared => Mutant,
    Wrong::Misplaced => Never("the kernel's driver takes each part where it walked it"),
    Wrong::PartDropped => Never("the kernel's driver takes or gives up each part it walks"),
    Wrong::FrontOpen => Never("the kernel's driver opens no statement in front"),
    Wrong::NotAdmitted => Mutant,
    Wrong::Recursion => Mutant,
    Wrong::Position => Never("a builder writes each member at the position its clock gives"),
    Wrong::Mismatch => Mutant,
    Wrong::NotRefuted => Mutant,
    Wrong::Unread => Mutant,
    Wrong::Unfitted => Never("only a proposer applies a member to values; the kernel's driver reads terms"),
    Wrong::NotAType => Mutant,
    Wrong::NotAFunction => Mutant,
    Wrong::ArgumentCount => Mutant,
    Wrong::FunctionUnexpected => Mutant,
    Wrong::BinderCount => Mutant,
    Wrong::Kind => Mutant,
    Wrong::Mark => Mutant,
    Wrong::NotAnInductive => Mutant,
    Wrong::BranchCount => Mutant,
    Wrong::MissingBranch(_) = Wrong::MissingBranch(0) => Mutant,
    Wrong::HypothesisType => Mutant,
    Wrong::NeverFits => Owed(
        "a statement that takes a value of `Vector(T, k)` apart as `.Prepend` takes, \
        in its place, a local of `Vector(T, .Zero)`: no program has two such locals",
    ),
    Wrong::SequenceUnexpected => Mutant,
    Wrong::Positivity => Mutant,
    Wrong::OfItsThreadStored => Owed(
        "the type of a field of a `type` replaced by a former of its thread, a `Mask`: \
        no operator writes the type of a field",
    ),
    Wrong::FieldCount => Mutant,
    Wrong::TupleUnexpected => Mutant,
    Wrong::NotARecord => Mutant,
    Wrong::NoCell => Owed(
        "the address of a field whose number is that of an erased field of the same \
        record: no program takes the address of a field of a record with one",
    ),
    Wrong::Cut => Owed(
        "a cut stating the pieces of the cut of another access of the block: no \
        program yet cuts two accesses of two types",
    ),
    Wrong::Mend => Mutant,
    Wrong::NotAFieldAddress => Owed(
        "a call of `outer` whose `field` is the address `at` it is given in place of \
        the address of a field: no operator writes another address of the same type",
    ),
    Wrong::CellType => Owed(
        "the address of a field stating the type of the address of another field of \
        the record of another type: no program takes two such addresses",
    ),
    Wrong::RecordMatched => Mutant,
    Wrong::FormerType => Mutant,
    Wrong::ConstructorResult => Mutant,
    Wrong::ProofNotShown => Mutant,
    Wrong::KnownShape => Mutant,
    Wrong::NoNumber => Mutant,
    Wrong::DoesNotFit => Mutant,
    Wrong::ListUnexpected => Never(
        "a list states its type, whose head must mention the known `List` first \
        (`typing.rs`, `infer_literal`); only a block that states `List` of a \
        definition reaches it, which `KnownShape` refuses after",
    ),
    Wrong::NoRule => Mutant,
    Wrong::NotStatedAsRead => Mutant,
    Wrong::ActionNotStated => Mutant,
    Wrong::ActionNotWitnessed => Mutant,
    Wrong::NewValueInsideExpression => Mutant,
    Wrong::Level => Mutant,
    Wrong::KeyOutOfPlace => Mutant,
    Wrong::CopyFails(_) = Wrong::CopyFails(luminus_kernel::CopyStopped::Stuck) => Owed(
        "a `Type` argument of a call written `Poison`, where the callee binds a \
        value of that type that runs and the call gives none: a binder the call \
        gives takes a value of the type written before, since `poison` is held \
        `ghost`; a lambda that captures nothing is a member of its own, and one \
        that captures a value is LUS4004; so only a statement is left, whose \
        value comes from a call that gives a `T`, a shape no licence reads yet",
    ),
    Wrong::InstanceGrows => Mutant,
    Wrong::MayNotEnd => Mutant,
    Wrong::Given(luminus_kernel::Given::NotOpen) => Never(
        "a frozen block holds no open entry; the kernel's tests give each refusal",
    ),
    Wrong::Given(luminus_kernel::Given::Twice) => Never(
        "a frozen block holds no open entry; the kernel's tests give each refusal",
    ),
    Wrong::Given(luminus_kernel::Given::OutOfScope) => Never(
        "a frozen block holds no open entry; the kernel's tests give each refusal",
    ),
    Wrong::Given(luminus_kernel::Given::Type) => Never(
        "a frozen block holds no open entry; the kernel's tests give each refusal",
    ),
    Wrong::Fault(FaultKind::UsedTwice) => Mutant,
    Wrong::Fault(FaultKind::NeverUsed) => Mutant,
    Wrong::Fault(FaultKind::BranchesDisagree) => Mutant,
    Wrong::Fault(FaultKind::Copied) => Mutant,
    Wrong::Fault(FaultKind::PartLeft) => Owed(
        "a field read of a record built in place, whose other field is marked \
        `linear`: no program reads a field of a value it builds",
    ),
    Wrong::Fault(FaultKind::ErasedUsed) => Mutant,
    Wrong::Fault(FaultKind::TokenWhereValueRuns) => Mutant,
    Wrong::Fault(FaultKind::Captured) => Mutant,
    Wrong::Fault(FaultKind::CaptureOfFactNotObjective) => Owed(
        "a mention, in a lambda, of a local of `In(v)` outside it, put where the \
        lambda mentions a local of another type: no operator writes a mention of \
        another local",
    ),
    Wrong::Fault(FaultKind::ErasedFunctionRuns) => Mutant,
    Wrong::Fault(FaultKind::NothingToLookAt) => Mutant,
    Wrong::Fault(FaultKind::NoTermWhereNothingRuns) => Mutant,
    Wrong::Fault(FaultKind::CalledThroughNotKnown) => Owed(
        "the argument a callee's type calls through, a definition, is a \
        definition the block states an action, of the same type: no program \
        has two such definitions in one block",
    ),
    Wrong::Fault(FaultKind::MarkDoesNotFit) => Mutant,
    Wrong::Fault(FaultKind::MarkInsideChangesClass) => Never(
        "a mark inside a type leaves no trace in the term, so the kernel's driver owes none"
    ),
    Wrong::Fault(FaultKind::FieldNotObjective) => Mutant,
    Wrong::Fault(FaultKind::DataOutOfProof) => Mutant,
    Wrong::Fault(FaultKind::QuotientRead) => Mutant,
    Wrong::Fault(FaultKind::TrackedOnFree) => Never("a warning: the block stands"),
    Wrong::Fault(FaultKind::CountedInGhostFunction) => Never("a warning: the block stands"),
    Wrong::Fault(FaultKind::ClassDoesNotBelong) => Mutant,
    Wrong::Fault(FaultKind::BareType) => Mutant,
    Wrong::Fault(FaultKind::DeclaredValueNothingGives) => Mutant,
    Wrong::Fault(FaultKind::DefaultWhereItRuns) => Mutant,
    Wrong::Fault(FaultKind::Waits) => Never("the kernel's run has no unknown"),
    Wrong::Fault(FaultKind::NotClosed) => Owed(
        "a statement that binds a variable of a function that runs, of a type \
        whose values exist where code runs, made a constant",
    ),
    Wrong::Fault(FaultKind::JoinCaptured) => Owed("the function of a join point that reads a value used once of its scope"),
    Wrong::Fault(FaultKind::CalledThroughMayNotEnd) => Owed(
        "the argument of a binder its function's type calls through made a mention \
        of a definition stated not to end: no operator writes such a mention",
    ),
    Wrong::Fault(FaultKind::MayNotEndErased) => Owed(
        "a mention of a definition stated not to end, put in a type: no operator \
        moves a mention into an erased position",
    ),
    Wrong::Fault(FaultKind::JoinNotCalled) => Owed("the name of a join point given as an argument where code runs"),
    Wrong::Fault(FaultKind::UndecidedPath) => Mutant,
    Wrong::Fault(FaultKind::ChosenInProgram) => Owed(
        "a key written on a binder of a function type that is the type of a \
        binder in the program: no operator writes `constant` on a binder",
    ),
    Wrong::Fault(FaultKind::NoLayout) => Mutant,
    Wrong::Fault(FaultKind::NotInHand) => Owed(
        "`held` of a value that is no name held in the program: no operator writes a call of it",
    ),
    Wrong::Fault(FaultKind::FrameMarkOutOfPlace) => Owed(
        "the mark of a cell in the frame given where its cell does not end, as \
        the result of the function: no operator moves a mark",
    ),
    Wrong::Fault(FaultKind::CheckerMemoryEscapes) => Owed(
        "a constant whose value holds an address an allocation gave in the \
        checker's memory: no operator writes a call of an allocator",
    ),
    Wrong::Fault(FaultKind::StepWhereOpened) => Owed(
        "a call of a function that runs, moved between the call that gives an \
        `Opened` of an `.Atomic` invariant and the one that takes it: no operator \
        moves a statement",
    ),
    Wrong::Fault(FaultKind::OpenedPassed) => Mutant,
    Wrong::Fault(FaultKind::InstructionNotAdmitted) => Owed(
        "the address of a sequential instruction, under a `.Sequential(cells)` \
        invariant, swapped for another of the same type: no program of `tests/` \
        holds two",
    ),
    Wrong::Fault(FaultKind::Stuck) => Owed(
        "a statement that binds a call of a declared function that gives no \
        type, made a constant",
    ),
}
