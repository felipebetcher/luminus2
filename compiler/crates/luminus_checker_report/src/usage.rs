//! What the classes and the count of uses refuse of a definition, as
//! diagnostics.
//!
//! The rules log the count while the walk goes (`luminus_rules`,
//! `log.rs`), and the walk says where each part stands. When a statement
//! is whole its log is replayed by the rules where it ends, since the
//! class of a type may wait on an unknown until then
//! (`Check::statement_ends`), and each fault is written here with the
//! name of the local it is about, the field of it where the count is of a
//! field, and the other place it names: the first use, or the end of the
//! path that lacks one.
//!
//! Time: O(1) for each fault, beside the fields of the path it names.
//!
//! tidy(reads_origin): what reports: where a part was written, to say where a use is

use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_rules::{Fault, FaultKind, Wrong};

use crate::printer::{Says, Worded};
use luminus_checker_state::checker::{Checker, Where};
use luminus_names::names::{At, Place};

/// The code of a fault.
// tidy(decides hole_in_runtime_position): the code of the rules' refusal of a `_` where a value
// runs
// tidy(decides call_is_no_term): the code of the rules' refusals where nothing runs
// tidy(decides left_out_where_it_runs): its code
// tidy(decides read_of_cell_not_full): the code of the rules' refusal of a value not in hand
pub(crate) fn code(kind: FaultKind) -> Code {
    match kind {
        FaultKind::UsedTwice
        | FaultKind::NeverUsed
        | FaultKind::BranchesDisagree
        | FaultKind::Copied
        | FaultKind::PartLeft
        | FaultKind::ErasedUsed
        | FaultKind::TokenWhereValueRuns
        | FaultKind::LookedTwice => Code::UsageDoesNotMatchClass,
        FaultKind::Captured | FaultKind::JoinCaptured => Code::CaptureOfRuntimeVariable,
        FaultKind::JoinNotCalled => Code::LoopCallNotInTailPosition,
        FaultKind::MayNotEndErased | FaultKind::CalledThroughMayNotEnd => {
            Code::MayNotEndInErasedPosition
        }
        FaultKind::UnboundedOwes => Code::NoAccessHere,
        FaultKind::ErasedFunctionRuns => Code::ErasedDefinitionUsedAtRuntime,
        FaultKind::NothingToLookAt => Code::MatchWithNothingToLookAt,
        FaultKind::BranchOwed => Code::ConstructorHasNoBranch,
        FaultKind::NoTermWhereNothingRuns
        | FaultKind::CalledThroughNotKnown
        | FaultKind::LookedNotHeld => Code::CallIsNoTerm,
        FaultKind::MarkDoesNotFit
        | FaultKind::MarkInsideChangesClass
        | FaultKind::FreeTypeFieldUsedOnce => Code::MarkDoesNotFit,
        FaultKind::FieldNotObjective => Code::FieldNotObjective,
        FaultKind::DataOutOfProof => Code::DataTakenOutOfProof,
        FaultKind::QuotientRead => Code::ClassTakenApartWithoutBranch,
        FaultKind::TrackedOnFree | FaultKind::CountedInGhostFunction => {
            Code::GhostBinderReadsAsCounted
        }
        FaultKind::ClassDoesNotBelong => Code::ClassArgumentDoesNotFit,
        FaultKind::BareType => Code::BareType,
        FaultKind::DeclaredValueNothingGives => Code::DeclaredValueNothingGives,
        FaultKind::DefaultWhereItRuns => Code::DefaultDoesNotFit,
        FaultKind::LeftOutWhereItRuns => Code::WrongNumberOfArguments,
        FaultKind::HoleWhereItRuns => Code::HoleInRuntimePosition,
        FaultKind::Waits => Code::CannotInfer,
        FaultKind::PathsParted => Code::CompilerFault,
        FaultKind::NotClosed => Code::TermNotClosed,
        FaultKind::NotInHand => Code::ReadOfCellNotFull,
        FaultKind::Stuck | FaultKind::StaticElsewhere => Code::ConstantIsStuck,
        FaultKind::CheckerMemoryEscapes => Code::ComputedValueCannotReachRuntime,
        FaultKind::UndecidedPath => Code::ConstantWrittenOnUndecidedPath,
        FaultKind::ChosenInProgram
        | FaultKind::ConstantUsedOnce
        | FaultKind::ConstantTypeOutOfPlace => Code::MarkDoesNotFit,
        FaultKind::StepWhereOpened | FaultKind::OpenedPassed => Code::StepInvariantDoesNotAdmit,
        FaultKind::InstructionNotAdmitted => Code::InstructionInvariantDoesNotAdmit,
        FaultKind::ObservationOutsideStep => Code::ObservationOutsideStep,
        FaultKind::NoLayout => Code::NoLayout,
        FaultKind::CaptureOfFactNotObjective => Code::CaptureOfFactNotObjective,
    }
}

/// The section of `language/` whose rule a fault breaks, one of the
/// sections of its code.
// tidy(decides left_out_where_it_runs): its section
pub(crate) fn section(kind: FaultKind) -> &'static str {
    match kind {
        FaultKind::UsedTwice
        | FaultKind::NeverUsed
        | FaultKind::BranchesDisagree
        | FaultKind::Copied
        | FaultKind::PartLeft
        | FaultKind::ErasedUsed => "theory.md#classes",
        FaultKind::TokenWhereValueRuns
        | FaultKind::CalledThroughMayNotEnd
        | FaultKind::NothingToLookAt
        | FaultKind::NoTermWhereNothingRuns
        | FaultKind::CalledThroughNotKnown
        | FaultKind::DataOutOfProof
        | FaultKind::FieldNotObjective => "theory.md#rules",
        FaultKind::Captured | FaultKind::JoinCaptured | FaultKind::CaptureOfFactNotObjective => {
            "syntax.md#functions"
        }
        FaultKind::JoinNotCalled => "values.md#loop",
        FaultKind::MayNotEndErased | FaultKind::UnboundedOwes => "syntax.md#termination",
        FaultKind::ErasedFunctionRuns
        | FaultKind::MarkDoesNotFit
        | FaultKind::MarkInsideChangesClass
        | FaultKind::TrackedOnFree
        | FaultKind::CountedInGhostFunction => "theory.md#where-marks-are-written",
        FaultKind::QuotientRead | FaultKind::BranchOwed => "syntax.md#match",
        FaultKind::FreeTypeFieldUsedOnce => "syntax.md#inductive-types",
        FaultKind::ClassDoesNotBelong => "theory.md#the-class",
        FaultKind::BareType | FaultKind::DeclaredValueNothingGives => "syntax.md#definitions",
        FaultKind::DefaultWhereItRuns
        | FaultKind::Waits
        | FaultKind::LeftOutWhereItRuns
        | FaultKind::HoleWhereItRuns => "syntax.md#application",
        FaultKind::PathsParted => "errors.md#errors",
        FaultKind::NotClosed
        | FaultKind::Stuck
        | FaultKind::CheckerMemoryEscapes
        | FaultKind::UndecidedPath
        | FaultKind::ChosenInProgram
        | FaultKind::ConstantUsedOnce
        | FaultKind::ConstantTypeOutOfPlace
        | FaultKind::StaticElsewhere => "values.md#constants-and-keys",
        FaultKind::NotInHand => "proofs.md#contents",
        FaultKind::LookedNotHeld | FaultKind::LookedTwice => "tokens.md#a-look",
        FaultKind::StepWhereOpened
        | FaultKind::OpenedPassed
        | FaultKind::InstructionNotAdmitted => "concurrency.md#invariants",
        FaultKind::ObservationOutsideStep => "concurrency.md#waits",
        FaultKind::NoLayout => "compilation.md",
    }
}

/// What a fault says. `{name}` is the local, with the field of it.
// tidy(decides left_out_where_it_runs): its message
pub(crate) fn text(kind: FaultKind) -> &'static str {
    match kind {
        FaultKind::UsedTwice => "`{name}` is used once, and is used here again",
        FaultKind::NeverUsed => "`{name}` is used once, and a path ends without using it",
        FaultKind::BranchesDisagree => {
            "`{name}` is used once, and is used here by one branch and not by another"
        }
        FaultKind::Copied => {
            "`{name}` is used once, and would be copied here: it flows into a binder held `free`"
        }
        FaultKind::PartLeft => {
            "a field is read of a value with no name, and its other fields are used once: bind the value, or open it by a pattern"
        }
        FaultKind::ErasedUsed => "`{name}` is erased, and is used here where a value must exist",
        FaultKind::TokenWhereValueRuns => {
            "`{name}` is a token, and is given here where a value must exist in the program"
        }
        FaultKind::Captured => {
            "`{name}` is a variable of the program around this function: take it as a binder"
        }
        FaultKind::CaptureOfFactNotObjective => {
            "`{name}` is a fact that `Capturable` does not say any thread holds, as an `In`: take it as a binder of the lambda"
        }
        FaultKind::JoinCaptured => {
            "`{name}` is used once, and is used here from around a function that calls itself: take it as a binder"
        }
        FaultKind::NotInHand => {
            "`held` and `held_bounded` stand on a value the program has in hand alone: give `Filled` or `Bounded` of this value"
        }
        FaultKind::LookedNotHeld => {
            "a tracked function is called where nothing runs as a look, which reads tokens the program holds: give each a variable held `tracked`, or a field of one, bound before the statement"
        }
        FaultKind::LookedTwice => {
            "`{name}` is given twice to one look, which reads tokens held together, each once"
        }
        FaultKind::MayNotEndErased => {
            "this may not end: an `unbounded` loop, or a definition that holds one, stands where nothing runs or in a tracked function"
        }
        FaultKind::StaticElsewhere => {
            "stuck at `static`: a cell of static memory is the whole value of a definition at the top level, and stands nowhere else"
        }
        FaultKind::UnboundedOwes => {
            "an `unbounded` loop takes the `Obligations` of its thread with nothing owed at its entry and at each call of its name, and none is given it here"
        }
        FaultKind::JoinNotCalled => {
            "the name of a loop is no value: it stands only as a call, `name()`, or as `name.break(...)`"
        }
        FaultKind::ErasedFunctionRuns => {
            "an erased function, or a declared value its name holds erased, is used here where code runs"
        }
        FaultKind::BranchOwed => {
            "no row takes a value of a constructor that can be built once the block is whole: add a branch for it"
        }
        FaultKind::NothingToLookAt => {
            "no tag of this value is in the program, and two constructors of its type that can be built fit it"
        }
        FaultKind::NoTermWhereNothingRuns => {
            "this call is no term: it gives a new value each time it runs, and nothing runs here"
        }
        FaultKind::CalledThroughMayNotEnd => {
            "the type of the function calls through this binder, so what it is given has to end: this may not"
        }
        FaultKind::CalledThroughNotKnown => {
            "the type of the function calls through this binder: give it a definition or a function that runs no action"
        }
        FaultKind::MarkDoesNotFit => "the type cannot have this mark",
        FaultKind::FreeTypeFieldUsedOnce => "a `free type` holds no field used once",
        FaultKind::MarkInsideChangesClass => {
            "a mark inside a type holds a value as the class of the type does, and this one changes it"
        }
        FaultKind::FieldNotObjective => {
            "a field of a proposition is a proposition, a value its indices fix, or a value of a type that has its `Objective`"
        }
        FaultKind::DataOutOfProof => "which proof a proposition has is no data",
        FaultKind::QuotientRead => {
            "a class of a quotient is read into data by a `match`, whose branch shows it gives one value for related values"
        }
        FaultKind::TrackedOnFree => {
            "`tracked` on a type known to be `free` means `ghost`: write `ghost`"
        }
        FaultKind::CountedInGhostFunction => {
            "a `ghost function` does not take a value used once: write `ghost`"
        }
        FaultKind::ClassDoesNotBelong => "the class of this type is not one asked here",
        FaultKind::BareType => "declare the class: write a mark before `Type`",
        FaultKind::DeclaredValueNothingGives => {
            "a value used once at the top level, which a module hands out through a function; or a declared value in the program that is no address, each mention of which would be a hidden load: declare its address, a `Pointer`"
        }
        FaultKind::DefaultWhereItRuns => {
            "a default stands on a binder that does not run, and a token takes `= _` alone: a call would get a hidden argument"
        }
        FaultKind::Waits => "nothing fixes the class of a type here",
        FaultKind::PathsParted => {
            "the search's reading of the path and the count's parted: the search answered whether this token was spent here otherwise than the count of the finished statement reads it"
        }
        FaultKind::LeftOutWhereItRuns => {
            "a binder that runs is left out, and is never found: a value of the program is asked here, and no entry gives it"
        }
        FaultKind::HoleWhereItRuns => "a value of the program is asked here: write it",
        FaultKind::NotClosed => {
            "`{name}` is a variable of the program, and the checker computes this: give a key or a constant a closed term"
        }
        FaultKind::Stuck => "the checker computes this, and it is stuck at {name}",
        FaultKind::CheckerMemoryEscapes => {
            "the checker computes this, and it holds an address or a token of the checker's memory, which stands only in what the checker runs: end the cell or close the heap there, and give a value"
        }
        FaultKind::ChosenInProgram => {
            "a function type with a key or a `Type` binder has no value in the program: a binder or a result in the program holds none, at any depth; hold it `ghost`, or make it a key"
        }
        FaultKind::ConstantTypeOutOfPlace => {
            "`constant` before a type stands at the head of the type of a binder or of a result"
        }
        FaultKind::ConstantUsedOnce => {
            "a constant is copied wherever it is read, and this type is used once: take the value as a binder that is no key"
        }
        FaultKind::StepWhereOpened => {
            "an invariant is open here, and this runs: while its `Opened` is held, what runs is one atomic instruction, operations on values, resolutions of prophecies and calls of tracked functions, and a function of the program runs as a call whatever its body; close it before, or open it after"
        }
        FaultKind::OpenedPassed => {
            "a function that runs takes or gives an `Opened`: only a tracked function passes one on"
        }
        FaultKind::InstructionNotAdmitted => {
            "a sequential invariant is open here, and this instruction is not a sequential one at one of its cells"
        }
        FaultKind::ObservationOutsideStep => {
            "an observation stands only in an atomic step, after the step's one instruction, once for it: open the invariant, read, then observe"
        }
        FaultKind::NoLayout => {
            "`{name}` is in the program, and its type has no layout here: hold it behind a `Pointer`, or give it a type whose size is known"
        }
        FaultKind::UndecidedPath => {
            "a constant is written here on a path the checker does not decide, a branch whose subject it does not compute or the body of a loop that runs, and the paths meet at its end: write the constant before the `match` or the loop"
        }
    }
}

/// What stopped a part the checker computes (LUS2029).
pub enum Stopped<'a> {
    /// What the rules found it stuck at.
    At(Option<luminus_rules::StuckAt>),
    /// What an operation owes does not hold: the call as the source
    /// writes it, where the hole is a binder it leaves out.
    Operation(Option<&'a str>),
}

/// LUS2029, where the checker computes a part and it stops: the message
/// given, with what stopped it as `name` and, where a call stopped it,
/// the call as `call`. Every writer of LUS2029 goes through it, so each
/// carries the same data.
pub fn stuck<'s, C: Says<'s>>(
    check: &mut Checker<'s, C>,
    place: Place,
    message: &'static str,
    stopped: Stopped<'_>,
) -> Diagnostic<Place> {
    let (name, call) = match stopped {
        Stopped::At(stuck) => {
            let call = match stuck {
                Some(luminus_rules::StuckAt::Call(call)) => {
                    Some(crate::printer::printed(check, call))
                }
                _ => None,
            };
            (stuck_at(check, stuck), call)
        }
        Stopped::Operation(Some(call)) => (
            format!("`{call}`, an operation whose result does not fit"),
            Some(call.to_owned()),
        ),
        Stopped::Operation(None) => ("an operation whose result does not fit".to_owned(), None),
    };
    let mut message = Message::new(message).with("name", Named::Text(name));
    if let Some(call) = call {
        message = message.with("call", Named::Text(call));
    }
    Diagnostic::new(Code::ConstantIsStuck, place, message).found_by("values.md#constants-and-keys")
}

/// What the other place of a fault says.
// tidy(decides left_out_where_it_runs): a match that names every fault, asking what its other place
// says
fn note(kind: FaultKind) -> &'static str {
    match kind {
        FaultKind::UsedTwice => "it was used here before",
        FaultKind::NeverUsed => "the path that ends here does not use it",
        FaultKind::StepWhereOpened
        | FaultKind::InstructionNotAdmitted
        | FaultKind::ObservationOutsideStep => "the `Opened` held here was given here",
        FaultKind::BranchesDisagree
        | FaultKind::Copied
        | FaultKind::PartLeft
        | FaultKind::ErasedUsed
        | FaultKind::TokenWhereValueRuns
        | FaultKind::Captured
        | FaultKind::CaptureOfFactNotObjective
        | FaultKind::ErasedFunctionRuns
        | FaultKind::NothingToLookAt
        | FaultKind::BranchOwed
        | FaultKind::LeftOutWhereItRuns
        | FaultKind::HoleWhereItRuns
        | FaultKind::NoTermWhereNothingRuns
        | FaultKind::CalledThroughNotKnown
        | FaultKind::CalledThroughMayNotEnd
        | FaultKind::MarkDoesNotFit
        | FaultKind::MarkInsideChangesClass
        | FaultKind::FreeTypeFieldUsedOnce
        | FaultKind::FieldNotObjective
        | FaultKind::DataOutOfProof
        | FaultKind::QuotientRead
        | FaultKind::TrackedOnFree
        | FaultKind::CountedInGhostFunction
        | FaultKind::ClassDoesNotBelong
        | FaultKind::BareType
        | FaultKind::DeclaredValueNothingGives
        | FaultKind::DefaultWhereItRuns
        | FaultKind::Waits
        | FaultKind::PathsParted
        | FaultKind::NotClosed
        | FaultKind::Stuck
        | FaultKind::CheckerMemoryEscapes
        | FaultKind::UndecidedPath
        | FaultKind::ChosenInProgram
        | FaultKind::ConstantUsedOnce
        | FaultKind::ConstantTypeOutOfPlace
        | FaultKind::JoinCaptured
        | FaultKind::JoinNotCalled
        | FaultKind::MayNotEndErased
        | FaultKind::UnboundedOwes
        | FaultKind::StaticElsewhere
        | FaultKind::NotInHand
        | FaultKind::LookedNotHeld
        | FaultKind::LookedTwice
        | FaultKind::OpenedPassed
        | FaultKind::NoLayout => "the branch that ends here does not use it",
    }
}

/// The local of a fault as the source names it, with the fields of the
/// path.
fn named<'s, C: Says<'s>>(check: &mut Checker<'s, C>, fault: &Fault) -> String {
    let Some(local) = fault.local else {
        return String::new();
    };
    let mut text = check.scope.named_local(local).to_owned();
    let mut type_ = check.rules.local_type(local);
    let mut value = luminus_rules::Value::local(local);
    for &field in &fault.path {
        let Some(fields) = check.rules.fields(type_).worded().flatten() else {
            break;
        };
        let names = match &fields.telescope {
            Some(telescope) => check
                .rules
                .telescope_names(telescope)
                .worded()
                .unwrap_or_default(),
            None => Vec::new(),
        };
        let given = fields.telescope.map_or(0, |telescope| telescope.given());
        let name = names.get((given + field) as usize).cloned().flatten();
        text.push('.');
        text.push_str(name.as_deref().unwrap_or("_"));
        let Some((_, field_type)) = check.rules.field_type(type_, value, field).worded() else {
            break;
        };
        let Some(field_value) = check.rules.field_of(value, field).worded() else {
            break;
        };
        (type_, value) = (field_type, field_value);
    }
    text
}

/// LUS6002 of the result of a function that runs, which no binder of the
/// source names.
const RESULT_HAS_NO_LAYOUT: &str = "the result of this function is in the program, and its type has no layout here: hold it behind a `Pointer`, or give it a type whose size is known";

/// What stopped a part the checker computes, in words.
fn stuck_at<'s, C: Says<'s>>(
    check: &mut Checker<'s, C>,
    stuck: Option<luminus_rules::StuckAt>,
) -> String {
    match stuck {
        Some(luminus_rules::StuckAt::Local(local)) => {
            let name = check
                .scope
                .locals()
                .get(&local)
                .and_then(|binder| check.scope.binders()[*binder as usize].name);
            format!("`{}`, a variable that is no key", name.unwrap_or("_"))
        }
        Some(luminus_rules::StuckAt::Call(call)) => format!(
            "`{}`, a call that does not unfold: a declared function with no equation, a definition that may not end, or an action",
            crate::printer::printed(check, call)
        ),
        Some(luminus_rules::StuckAt::Path(_)) => "a branch on a value of the program".to_owned(),
        Some(luminus_rules::StuckAt::Allocated) => {
            "an address or a token of the checker's memory".to_owned()
        }
        Some(luminus_rules::StuckAt::UsedOnce) => "a value used once".to_owned(),
        Some(luminus_rules::StuckAt::Unknown) | None => "a value not found".to_owned(),
    }
}

/// Writes what the classes and the count of uses refused of a statement
/// or of the block where it ends (`Check::statement_ends`,
/// `Check::block_ends`), or blames at `whole` why they could not say.
pub fn said<'s, C: Says<'s>>(
    check: &mut Checker<'s, C>,
    faults: Result<Vec<Fault>, Wrong>,
    whole: impl Where,
) {
    match faults {
        Ok(faults) => {
            let whole = whole.place(&check.here);
            report(check, faults, whole);
        }
        Err(wrong) => crate::blame::said(check, wrong, whole),
    }
}

/// Writes what the classes and the count of uses refused. A fault with
/// no place of its own is said at `whole`.
// tidy(decides left_out_where_it_runs): a match that names every fault, asking which a mark does
// not fit and which fix writes `ghost` in place of `tracked`
fn report<'s, C: Says<'s>>(check: &mut Checker<'s, C>, faults: Vec<Fault>, whole: Place) {
    for fault in faults {
        let place = Place::of_spot(fault.place).unwrap_or(whole);
        if fault.kind == FaultKind::Stuck {
            let diagnostic = stuck(check, place, text(fault.kind), Stopped::At(fault.stuck));
            check.said.say(diagnostic);
            continue;
        }
        let name = named(check, &fault);
        // The layout a function's result owes names no local.
        let said = match (fault.kind, fault.local) {
            (FaultKind::NoLayout, None) => RESULT_HAS_NO_LAYOUT,
            _ => text(fault.kind),
        };
        let mut message = Message::new(said).with("name", Named::Text(name));
        // A local of a type with no mark: its class is why it has no bytes.
        if let (FaultKind::ErasedUsed, Some(local)) = (fault.kind, fault.local) {
            let type_ = check.rules.local_type(local);
            if check.rules.class_of(type_).worded() == Some(luminus_rules::TypeClass::GHOST) {
                let type_ = crate::printer::printed(check, type_);
                message = message
                    .with("type", Named::Text(type_))
                    .reworded(
                        "`{name}` is of `{type}`, whose class is `ghost`, and is used here where a value must exist: a `type` written with no mark is `ghost`, and its values have no bytes; `free type` or `linear type` puts them in the program",
                    );
            }
        }
        if let (FaultKind::MarkDoesNotFit | FaultKind::MarkInsideChangesClass, Some(type_)) =
            (fault.kind, fault.type_)
        {
            // The type and its class, which the mark does not fit.
            let class = check.rules.class_of(type_).worded().and_then(class_word);
            let type_ = crate::printer::printed(check, type_);
            message = message.with("type", Named::Text(type_));
            if let Some(class) = class {
                let reworded = match fault.kind {
                    FaultKind::MarkDoesNotFit => {
                        "`{type}` is of the class `{class}`, which cannot have this mark"
                    }
                    FaultKind::UsedTwice
                    | FaultKind::NeverUsed
                    | FaultKind::BranchesDisagree
                    | FaultKind::Copied
                    | FaultKind::PartLeft
                    | FaultKind::ErasedUsed
                    | FaultKind::TokenWhereValueRuns
                    | FaultKind::Captured
                    | FaultKind::CaptureOfFactNotObjective
                    | FaultKind::ErasedFunctionRuns
                    | FaultKind::NothingToLookAt
                    | FaultKind::BranchOwed
                    | FaultKind::LeftOutWhereItRuns
                    | FaultKind::HoleWhereItRuns
                    | FaultKind::NoTermWhereNothingRuns
                    | FaultKind::CalledThroughNotKnown
                    | FaultKind::CalledThroughMayNotEnd
                    | FaultKind::MarkInsideChangesClass
                    | FaultKind::FreeTypeFieldUsedOnce
                    | FaultKind::FieldNotObjective
                    | FaultKind::DataOutOfProof
                    | FaultKind::QuotientRead
                    | FaultKind::TrackedOnFree
                    | FaultKind::CountedInGhostFunction
                    | FaultKind::ClassDoesNotBelong
                    | FaultKind::BareType
                    | FaultKind::DeclaredValueNothingGives
                    | FaultKind::DefaultWhereItRuns
                    | FaultKind::Waits
                    | FaultKind::PathsParted
                    | FaultKind::NotClosed
                    | FaultKind::Stuck
                    | FaultKind::CheckerMemoryEscapes
                    | FaultKind::UndecidedPath
                    | FaultKind::ChosenInProgram
                    | FaultKind::ConstantUsedOnce
                    | FaultKind::ConstantTypeOutOfPlace
                    | FaultKind::JoinCaptured
                    | FaultKind::JoinNotCalled
                    | FaultKind::MayNotEndErased
                    | FaultKind::UnboundedOwes
                    | FaultKind::StaticElsewhere
                    | FaultKind::NotInHand
                    | FaultKind::LookedNotHeld
                    | FaultKind::LookedTwice
                    | FaultKind::StepWhereOpened
                    | FaultKind::OpenedPassed
                    | FaultKind::InstructionNotAdmitted
                    | FaultKind::ObservationOutsideStep
                    | FaultKind::NoLayout => {
                        "a mark inside a type holds a value as the class of the type does: `{type}` is of the class `{class}`, and this mark changes it"
                    }
                };
                message = message
                    .with("class", Named::Text(class.to_owned()))
                    .reworded(reworded);
            }
        }
        // A hole says the value unification gave it, where it gave one
        // (`language/syntax.md`, Holes).
        if let (FaultKind::HoleWhereItRuns, Some(unknown)) = (fault.kind, fault.found)
            && let Some(value) = crate::printer::printed_solution(check, unknown)
        {
            message = Message::new("a value of the program is asked here: write `{value}` here")
                .with("value", Named::Text(value));
        }
        if let (FaultKind::NothingToLookAt, Some(type_)) = (fault.kind, fault.type_) {
            let type_ = crate::printer::printed(check, type_);
            message = Message::new(
                "a value of `{type}` is not in the program, and its type has several constructors to tell apart: a `type` written with no mark is `ghost`, and its values have no bytes; `free type` or `linear type` puts them in the program",
            )
            .with("type", Named::Text(type_));
        }
        let mut diagnostic =
            Diagnostic::new(code(fault.kind), place, message).found_by(section(fault.kind));
        if let Some(other) = fault.other.and_then(Place::of_spot) {
            diagnostic = diagnostic.with_note(other, Message::new(note(fault.kind)));
        }
        let written = check.here.written(place);
        if fault.kind.is_warning()
            && let At::Node(node) = written.at
        {
            // The fix writes `ghost`: in place of `tracked`, or before a
            // type that writes no mark.
            let first = written.statement.origin().first_text(node);
            let at = Place::new(place.statement(), At::First(node));
            let replacement = match fault.kind {
                FaultKind::TrackedOnFree => "ghost".to_owned(),
                FaultKind::UsedTwice
                | FaultKind::NeverUsed
                | FaultKind::BranchesDisagree
                | FaultKind::Copied
                | FaultKind::PartLeft
                | FaultKind::ErasedUsed
                | FaultKind::TokenWhereValueRuns
                | FaultKind::Captured
                | FaultKind::CaptureOfFactNotObjective
                | FaultKind::ErasedFunctionRuns
                | FaultKind::NothingToLookAt
                | FaultKind::BranchOwed
                | FaultKind::LeftOutWhereItRuns
                | FaultKind::HoleWhereItRuns
                | FaultKind::NoTermWhereNothingRuns
                | FaultKind::CalledThroughNotKnown
                | FaultKind::CalledThroughMayNotEnd
                | FaultKind::MarkDoesNotFit
                | FaultKind::MarkInsideChangesClass
                | FaultKind::FreeTypeFieldUsedOnce
                | FaultKind::FieldNotObjective
                | FaultKind::DataOutOfProof
                | FaultKind::QuotientRead
                | FaultKind::CountedInGhostFunction
                | FaultKind::ClassDoesNotBelong
                | FaultKind::BareType
                | FaultKind::DeclaredValueNothingGives
                | FaultKind::DefaultWhereItRuns
                | FaultKind::Waits
                | FaultKind::PathsParted
                | FaultKind::NotClosed
                | FaultKind::Stuck
                | FaultKind::CheckerMemoryEscapes
                | FaultKind::UndecidedPath
                | FaultKind::ChosenInProgram
                | FaultKind::ConstantUsedOnce
                | FaultKind::ConstantTypeOutOfPlace
                | FaultKind::JoinCaptured
                | FaultKind::JoinNotCalled
                | FaultKind::MayNotEndErased
                | FaultKind::UnboundedOwes
                | FaultKind::StaticElsewhere
                | FaultKind::NotInHand
                | FaultKind::LookedNotHeld
                | FaultKind::LookedTwice
                | FaultKind::StepWhereOpened
                | FaultKind::OpenedPassed
                | FaultKind::InstructionNotAdmitted
                | FaultKind::ObservationOutsideStep
                | FaultKind::NoLayout => format!("ghost {first}"),
            };
            diagnostic = diagnostic.with_edit(at, replacement);
        }
        check.said.say(diagnostic);
    }
}

/// The word of a class known whole: whether its values are in the program
/// and whether they are used once.
fn class_word(class: luminus_rules::TypeClass) -> Option<&'static str> {
    use luminus_rules::TypeClass;
    [
        (TypeClass::FREE, "free"),
        (TypeClass::LINEAR, "linear"),
        (TypeClass::TRACKED, "tracked"),
        (TypeClass::GHOST, "ghost"),
    ]
    .into_iter()
    .find(|(known, _)| (known.in_program, known.used_once) == (class.in_program, class.used_once))
    .map(|(_, word)| word)
}
