//! A refusal said as an error: the code of the rule that refused, its
//! section and its message, at the place blamed (`blame`), and what
//! LUS2002 says of an unknown nothing fixed (`open_message`,
//! `open_section`).
//!
//! Time: O(the message), which prints the values it names.

use luminus_checker_state::checker::{
    Checker, Refused, Rejection, Reported, Stop, Stopping, Where, passed, unknowns,
};
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_state::waited::{AnswerOrWait, Ended, Waited};
use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_rules::Wrong;

/// `blame` where a statement ends, of an end that holds no wait: each
/// walk of the statement said its own at its door (`wait_said`).
pub fn blame_ended<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    ended: Ended,
    at: impl Where,
) -> Reported {
    match ended {
        Ended::Reported => {}
        // `blame` says every refusal.
        Ended::Refusal(refused) => said(check, refused, at),
    }
    Reported
}

/// LUS2002 at `at`: `unknown` is still open where nothing more fixes it.
fn cannot_infer<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    unknown: luminus_rules::terms::Unknown,
    at: impl Where,
) -> Stop {
    let message = unknowns(check).get(unknown).map_or_else(
        || Message::new("nothing fixes what stands here"),
        |entry| crate::blame::open_message(&entry.role),
    );
    let section = unknowns(check)
        .get(unknown)
        .map_or("syntax.md#application", |entry| {
            crate::blame::open_section(&entry.role)
        });
    check.error_found_by(Code::CannotInfer, section, at, message)
}

/// A stop where a statement ends, after its walk: what its end reads
/// there, the stages once each read its question as it stands, what the
/// statement decides for the rest of its block, a member that ends with
/// it, is read once what the statement fixes is fixed, and an unknown it
/// meets still open is LUS2002 at `at` (`language/syntax.md`, Application,
/// Unification: "An unknown such a reading meets still open there is
/// LUS2002"), nothing where a part of the statement failed. The rest
/// passes on as it is.
// tidy(waits stop_waits): where a statement ends, an unknown a reading meets still open is LUS2002
pub fn open_where_it_ends<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    stop: Stop,
    at: impl Where,
) -> Ended {
    match Waited::keeping(stop) {
        Err(ended) => ended,
        Ok(AnswerOrWait::Waits(unknown)) => {
            if luminus_checker_state::unknowns::a_part_failed(
                check,
                luminus_checker_state::unknowns::Asked::WherePathsMeet,
            ) {
                return Ended::Reported;
            }
            match cannot_infer(check, unknown, at) {
                Stop::Refusal(refused) => Ended::Refusal(refused),
                Stop::Reported | Stop::Waits(_) => Ended::Reported,
            }
        }
    }
}

/// A stop whose wait goes no further: the wait is said at `at`, and the
/// rest passes on as it is. A wait that reaches it was kept by no place,
/// which is a fault of the compiler, whatever step it was: a step that
/// meets an unknown where the run can wait keeps its work
/// (`luminus_checker_state`, `Stop`), and only what is still open where
/// the definition ends cannot be inferred. A part's door, a form's and a
/// step taken up where it woke end here, each at its own place
/// (`luminus_checker_state`, `unknowns.rs`, `drain_since`): passed on,
/// the wait would be named at whatever drained or ended. The one place
/// that says so.
// tidy(waits stop_waits): the one place a wait no place kept is said: a fault of the compiler at the
// door it reached
pub fn wait_said<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    stop: Stop,
    at: impl Where,
) -> Ended {
    match Waited::keeping(stop) {
        Err(ended) => ended,
        Ok(AnswerOrWait::Waits(_)) => {
            // Where the definition is finishing, what is open cannot be
            // inferred (`blame`, LUS2002). Otherwise a wait where a part
            // of the statement failed may rest on it, whose error was said.
            if let Stop::Waits(_) = blame(check, stop, at)
                && !luminus_checker_state::unknowns::a_part_failed(
                    check,
                    luminus_checker_state::unknowns::Asked::WherePathsMeet,
                )
            {
                let place = at.place(&check.here);
                check.said.say(Diagnostic::new(
                    Code::CompilerFault,
                    place,
                    Message::new(
                        "this reads what is not known yet, and the compiler did not wait for it: a fault of the compiler",
                    ),
                ));
            }
            Ended::Reported
        }
    }
}

/// A stop said at the place blamed where the walk goes on past it: a
/// refusal is said and a report was, and the walk goes on; a wait passes
/// up (`blame`). A way of `Reading` (`luminus_checker_state`).
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "every stop but a report passes up whole, a wait among them"
)]
pub fn blamed<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    stop: Stop,
    at: impl Where,
) -> Stopping<()> {
    match blame(check, stop, at) {
        Stop::Reported => Ok(()),
        stop => Err(stop),
    }
}

/// A refusal said at the place blamed where the walk goes on past it: a
/// `Refused` is never a wait, so it is always said. A way of `Reading`
/// (`luminus_checker_state`).
pub fn said<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    refused: impl Into<Refused>,
    at: impl Where,
) {
    let reported = blame(check, Stop::Refusal(refused.into()), at);
    debug_assert!(
        matches!(reported, Stop::Reported),
        "a refusal blamed is said"
    );
}

/// The section a mismatch blamed at `at` names: that of the rule that
/// asked the comparison of the part there (`CheckAsked`), and
/// Conversion and equality, whose comparison refused, where no rule of
/// its own asked it. O(1).
fn mismatch_section<'s, C: crate::printer::Says<'s>>(
    check: &Checker<'s, C>,
    at: impl Where,
) -> &'static str {
    let place = at.place(&check.here);
    check
        .here
        .check_asked_at(place)
        .unwrap_or("theory.md#conversion-and-equality")
}

/// LUS2001 at `at`, both types named, in the section of the rule that
/// asked the comparison there (`mismatch_section`).
pub fn mismatch<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    found: luminus_rules::Value,
    expected: luminus_rules::Value,
    at: impl Where,
) -> Stop {
    let section = mismatch_section(check, at);
    crate::printer::mismatch(check, found, expected, section, at)
}

/// The error of a rule that refused, at the place blamed: its code by the
/// rule. A wait is no refusal, and passes up to whoever keeps it
/// (`luminus_checker_state`, `Stop`), but where the definition ends,
/// where nothing more will be solved: there it is what cannot be
/// inferred, at the place blamed.
// tidy(waits stop_waits): a wait is no refusal, and passes up; where the definition ends nothing
// more is solved, and it is LUS2002 at the place blamed
pub fn blame<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    stop: Stop,
    at: impl Where,
) -> Stop {
    let refusal = match stop {
        Stop::Reported => return stop,
        Stop::Refusal(refused) => refused.refusal(),
        Stop::Waits(_) if !check.here.is_finishing() => return stop,
        // What waits to the end where a part of the statement failed may
        // rest on it, whose error was said, as Lean says no hole left
        // unfilled in a declaration that logged an error.
        Stop::Waits(_)
            if luminus_checker_state::unknowns::a_part_failed(
                check,
                luminus_checker_state::unknowns::Asked::WherePathsMeet,
            ) =>
        {
            return Stop::Reported;
        }
        Stop::Waits(unknown) => return cannot_infer(check, unknown, at),
    };
    let (code, section, message) = match refusal {
        // A difference at a value stuck on a member that failed was said
        // with it.
        Rejection::Differs(_, differ) if let Some(failed) = differ.failed => {
            check.said.rests_on_failure(failed);
            return Stop::Reported;
        }
        Rejection::Differs(Wrong::Mismatch, differ) => {
            return mismatch(check, differ.found, differ.expected, at);
        }
        Rejection::Differs(Wrong::ConstructorResult, differ) => {
            return crate::printer::mismatch(
                check,
                differ.found,
                differ.expected,
                "syntax.md#inductive-types",
                at,
            );
        }
        Rejection::Differs(Wrong::Unfitted, differ) => {
            let found = crate::printer::printed(check, differ.found);
            let expected = crate::printer::printed(check, differ.expected);
            let message = Message::new(
                "the checker built a value whose argument is not of the type of its binder: expected `{expected}`, found `{found}`",
            )
            .with("expected", luminus_diagnostics::Value::Text(expected))
            .with("found", luminus_diagnostics::Value::Text(found));
            return check.error(Code::CompilerFault, at, message);
        }
        Rejection::Wrong(wrong) | Rejection::Differs(wrong, _) => match wrong {
            Wrong::Bound(budget) => {
                return check.error_found_by(
                    Code::BudgetPassed,
                    "errors.md#limits",
                    at,
                    passed("the check", budget),
                );
            }
            Wrong::Mismatch => (Code::TypeMismatch, mismatch_section(check, at), ""),
            Wrong::ConstructorResult => (
                Code::TypeMismatch,
                "syntax.md#inductive-types",
                "the result of a constructor is not its `type` at its parameters",
            ),
            Wrong::Unfitted => {
                return check.error(
                    Code::CompilerFault,
                    at,
                    Message::new(
                        "the checker built a value whose argument is not of the type of its binder",
                    ),
                );
            }
            Wrong::NotRefuted => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker wrote a decided hole whose certificate does not refute what it reads",
            ),
            Wrong::Misplaced => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker gave a rule a part walked in another place",
            ),
            Wrong::PartDropped => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker walked a part that no rule took and none gave up",
            ),
            Wrong::LeftOpen => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker left a bracket of the rules open",
            ),
            Wrong::ConstantNotClosed => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker found a constant that is not closed",
            ),
            Wrong::Given(_) => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker gave an unknown a value it may not hold",
            ),
            Wrong::Unread => (
                Code::CompilerFault,
                "errors.md#errors",
                "the checker wrote a part of a proof its rule does not read",
            ),
            Wrong::Level => (Code::UniverseCycle, "theory.md#universes", ""),
            Wrong::NotAType => (
                Code::TypeMismatch,
                "theory.md#conversion-and-equality",
                "a type is expected here",
            ),
            Wrong::FunctionUnexpected => (
                Code::TypeMismatch,
                "theory.md#conversion-and-equality",
                "a function stands where no function is expected",
            ),
            Wrong::Kind => (
                Code::TypeMismatch,
                "theory.md#where-marks-are-written",
                "the function is not of the kind of its type",
            ),
            Wrong::Mark => (
                Code::TypeMismatch,
                "theory.md#where-marks-are-written",
                "a binder does not have the mark its type gives it",
            ),
            Wrong::KeyOutOfPlace => (
                Code::MarkDoesNotFit,
                "values.md#constants-and-keys",
                "a key stands among the binders of a definition at the top level or of a declared function, and its type names no binder before it that runs",
            ),
            Wrong::CopyFails(stopped) => crate::copies::error_of(stopped),
            Wrong::InstanceGrows(_) => (
                Code::InstanceGrows,
                "values.md#constants-and-keys",
                "an argument of a key or a `Type` binder grows around its cycle of calls",
            ),
            Wrong::TupleUnexpected => (
                Code::TypeMismatch,
                "syntax.md#application",
                "a tuple stands where no tuple type is expected",
            ),
            Wrong::NotARecord => (
                Code::NoSuchField,
                "memory.md",
                "the type of this value has no fields to read",
            ),
            Wrong::NotAFunction => (Code::CallOfWhatIsNoFunction, "syntax.md#application", ""),
            Wrong::NoCell => (
                Code::NotAPlace,
                "memory.md",
                "an erased or `tracked` field has no cell, and so no address",
            ),
            Wrong::NotAFieldAddress => (
                Code::NoSuchField,
                "memory.md",
                "`field` of `outer` names the address of a field of a record, as `node.link.pointer`, and this is none",
            ),
            Wrong::ArgumentCount | Wrong::BinderCount | Wrong::FieldCount => {
                (Code::WrongNumberOfArguments, "syntax.md#application", "")
            }
            Wrong::NotAnInductive => (Code::MatchOnTypeWithoutConstructors, "syntax.md#match", ""),
            Wrong::UnnamedInCell => (
                Code::MatchOnTypeWithoutConstructors,
                "syntax.md#match",
                "the cell holds a value no branch can name",
            ),
            Wrong::BranchCount | Wrong::MissingBranch(_) => {
                (Code::ConstructorHasNoBranch, "syntax.md#match", "")
            }
            Wrong::NeverFits => (
                Code::TypeMismatch,
                "theory.md#conversion-and-equality",
                "no value of this type is of the constructor the pattern names",
            ),
            Wrong::SequenceUnexpected => (
                Code::CannotInfer,
                "syntax.md#application",
                "declare the type of the block",
            ),
            Wrong::Positivity => (Code::NotStrictlyPositive, "syntax.md#inductive-types", ""),
            Wrong::OfItsThreadStored => (Code::OfItsThreadStored, "concurrency.md#invariants", ""),
            Wrong::DoesNotFit => (Code::IntegerLiteralDoesNotFit, "values.md#literals", ""),
            Wrong::PartNotAboveZero => (Code::PartWrittenWithZero, "values.md#literals", ""),
            Wrong::ErasedWriteToOuter => (Code::ErasedWriteToOuterLocal, "syntax.md#blocks", ""),
            Wrong::WrongMain => (Code::WrongMain, "library.md#main", ""),
            Wrong::NotForgettable => (
                Code::CellCannotDie,
                "memory.md",
                "move the value out of the cell first",
            ),
            Wrong::NoNumber => (
                Code::TypeMismatch,
                "values.md#literals",
                "a number stands where no number is expected",
            ),
            Wrong::ListUnexpected => (
                Code::TypeMismatch,
                "values.md#literals",
                "a list stands where no list is expected",
            ),
            Wrong::Unanswered => (
                Code::UnknownName,
                "library.md#roles",
                "a rule reads here a role of the library that no declaration before this one plays: a module of roles reads its own roles from the statement after the one that declares them",
            ),
            Wrong::Fault(kind) => (
                crate::usage::code(kind),
                crate::usage::section(kind),
                crate::usage::text(kind),
            ),
            Wrong::Malformed(malformed) => {
                // The place of the rule that refused is the data: two
                // faults with nothing else in common are told apart by
                // it, and whoever meets one starts from it. It may be a
                // rule or a reader of the checker's own.
                return check.error_found_by(
                    Code::CompilerFault,
                    "errors.md#errors",
                    at,
                    Message::new("what the compiler reads at `{rule}` is malformed")
                        .with("rule", luminus_diagnostics::Value::Text(malformed.rule())),
                );
            }
            Wrong::HypothesisType
            | Wrong::KnownShape
            | Wrong::JudgedAgainstDefinition
            | Wrong::HeldThroughUnknown
            | Wrong::NoRule
            | Wrong::NotStatedAsRead
            | Wrong::ProofNotShown
            | Wrong::ActionNotStated
            | Wrong::ActionNotWitnessed
            | Wrong::NewValueInsideExpression
            | Wrong::RecordMatched
            | Wrong::Undeclared
            | Wrong::NotAdmitted
            | Wrong::Failed
            | Wrong::Recursion
            | Wrong::MayNotEnd
            | Wrong::Position
            | Wrong::FormerType
            | Wrong::CellType
            | Wrong::Cut
            | Wrong::View
            | Wrong::Mend
            | Wrong::Tag => {
                // What refused is the data of the message: no test reads
                // it, and whoever meets the fault starts from it.
                return check.error_found_by(
                    Code::CompilerFault,
                    "errors.md#errors",
                    at,
                    Message::new("the checker wrote a term its own rules refuse: {refused}").with(
                        "refused",
                        luminus_diagnostics::Value::Text(format!("{wrong:?}")),
                    ),
                );
            }
        },
    };
    // A cycle of levels is said where the site of the level that cannot
    // stand was written.
    if code == Code::UniverseCycle
        && let Some(blamed) = check.rules.level_blamed()
        && let Some(place) = check
            .rules
            .sites_made()
            .iter()
            .find(|(site, _)| *site == blamed)
            .and_then(|(_, spot)| luminus_names::names::Place::of_spot(*spot))
    {
        check
            .said
            .say(Diagnostic::new(code, place, Message::new(message)).found_by(section));
        return Stop::Reported;
    }
    check.error_found_by(code, section, at, Message::new(message))
}

/// What LUS2002 says of an unknown nothing fixed, by what it stands for
/// (`language/syntax.md`, Application): a binder a call leaves out and a
/// token by name, with the entry that fixes it.
/// The section whose rule an unknown left open breaks: a token's is the
/// search for tokens, and every other is found as a binder a call leaves
/// out is.
pub fn open_section(role: &Purpose) -> &'static str {
    match role {
        Purpose::Token { .. } => "tokens.md#the-search-for-tokens",
        Purpose::LoopValue { .. } => "syntax.md#tuple-types",
        Purpose::Binder { .. }
        | Purpose::Hole
        | Purpose::Late
        | Purpose::Kind
        | Purpose::Made
        | Purpose::Part
        | Purpose::Place { .. }
        | Purpose::Left
        | Purpose::Failed(_) => "syntax.md#application",
    }
}

pub fn open_message(role: &Purpose) -> Message {
    match role {
        Purpose::Binder {
            name: Some(name), ..
        }
        | Purpose::Token {
            name: Some(name), ..
        } => Message::new("cannot infer `{name}`; write `{name} = ...`")
            .with("name", Named::Text(name.clone())),
        Purpose::Binder { name: None, .. } | Purpose::Token { name: None, .. } => {
            Message::new("cannot infer a binder this call leaves out: write the entry")
        }
        Purpose::Hole => Message::new("nothing fixes the value of this `_`: write it"),
        Purpose::Late => {
            Message::new("this reads a value the end of the block decides, which is not found yet")
        }
        Purpose::Kind => Message::new(
            "nothing fixes whether this function runs: write the type its result is left to be",
        ),
        Purpose::Made
        | Purpose::Part
        | Purpose::Place { .. }
        | Purpose::Left
        | Purpose::Failed(_)
        | Purpose::LoopValue { at_exit: false } => {
            Message::new("nothing fixes the type this reads: write it")
        }
        Purpose::LoopValue { at_exit: true } => Message::new(
            "this exit makes the loop's type, and it names what is bound inside the loop, as every exit does: declare the type of the loop",
        ),
    }
}

pub fn text(name: &str) -> Named {
    Named::Text(name.to_owned())
}
