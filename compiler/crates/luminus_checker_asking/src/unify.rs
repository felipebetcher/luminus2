//! Unification: going on from what conversion left blocked, and the
//! comparisons that wait. The stages that fill what a statement left
//! open are `luminus_checker_tokens`, `stages.rs`, and the end of a statement and of a definition
//! `luminus_checker`, `ends.rs`.
//!
//! Conversion answers equal, apart, or blocked on the pairs it could not
//! decide, and solves nothing (`luminus_rules`, `undecided.rs`). A rule
//! that waits (`went_on`), a question of the rules that left a
//! comparison blocked (`Fitted`, `answered_question`), a conversion the
//! checker asks (`converted`), and a cast with the pairs blocked
//! beside where two types differ (`luminus_checker`, `casts.rs`) go on from the pairs here,
//! in one function (`undecided`): a pair headed by
//! an unknown is solved where one value fits, by the rules below, and the
//! rest are asked again as their unknowns are solved, never the two
//! values whole. The search tells the rules nothing of what came of the
//! pairs: they ask them again, and owe a comparison still blocked
//! (`luminus_rules`, `owed.rs`), which this module keeps a handle on to
//! ask again.
//!
//! An unknown that stands alone, read in the environment of the scope it
//! was made in, is solved to the other side written back as a term of
//! that scope (`quote.rs`): the pattern rule of Miller for an unknown that
//! is applied to nothing, since its scope is its variables (the scope of
//! a contextual unknown, Nanevski, Pfenning and Pientka, "Contextual modal
//! type theory", 2008; Abel and Pientka, "Higher-order dynamic pattern
//! unification", 2011). An unknown of a deeper scope met on the way is
//! solved to a new one of the shallower scope, which is their pruning for
//! unknowns of scopes; the new one has the role of the one it stands for,
//! so the stage that would fill that one fills it, as a binder of the
//! table pruned out of a lambda is found by the table. Solving costs the size of the solution and nothing
//! in the scope. Anything else waits on the unknown.
//!
//! The solution is given through the check of its type, as Lean assigns
//! a metavariable only once the types of the two agree
//! (`checkTypesAndAssign`). A value of one type may stand where another
//! is read, an array where the list of its cells is
//! (`luminus_conversion`, `array_as_cells`), so a pair may meet the
//! unknown at a type other than its own: the value it offers is of
//! another type (`Escape::OtherType`), solves nothing, and the pair
//! waits on the unknown, until a pair of its own type solves it or the
//! definition ends with it open (LUS2002).
//!
//! An unknown read in another environment than that of its scope, as the
//! result type of a function type whose binder was since given a variable,
//! is solved by inverting what differs: where each binder whose value
//! differs holds a variable met once, the other side is written with each
//! such variable named as its binder, which is Miller's pattern rule read
//! as the inverse of a partial renaming (Abel and Pientka, section 3; the
//! `invert` of Kovács's elaboration-zoo). The two environments are walked
//! from the innermost binder until they share a frame, so the cost is the
//! binders that differ and the solution, and nothing in the scope around
//! them. A value that differs and is no variable makes the equation no
//! pattern: it waits on the unknown, and computes once another equation
//! solves it.
//!
//! An unknown applied to distinct variables out of its scope, `?F(m)`
//! against `t`, is solved to the function of them whose body is `t`
//! (`spine`, `quote_over_spine` of the rules): Miller's pattern rule for
//! a spine, each variable written as the binder at its place.
//!
//! A `match` on an unknown, as `code(?b)` opens to, met against a value
//! written with a constructor, is inverted where every constructor of the
//! unknown's type makes the `match` compute to a value of another head
//! (`inverted`, `language/proofs.md`, Decided equality, Inversion): the
//! unknown is the constructor of the case whose head is the value's, at
//! new unknowns for its fields, as Agda's injectivity analysis solves it.
//! It is tried on a pair where nothing else moves, each constructor in an
//! attempt given up.
//!
//! An unknown under `natural`, `natural(?x)` met against a closed number,
//! is the word of that number at its type, made by the rule of a literal,
//! which refuses a number out of the range (`under_number`): `natural` is
//! injective, so this is the one solution, as Agda's injectivity analysis
//! solves an unknown under a constructor. It is what fixes the values of
//! a view where the type asked names a number (`luminus_checker`, `some.rs`, `viewed`).
//!
//! A comparison owed is kept in a list threaded from the unknown it
//! waits on, with the walks that wait on it (`luminus_checker`, `steps.rs`); the rules
//! tell the unknowns it gave a value (`Check::take_given`), and each
//! one's list moves to a queue before the queue is read
//! (`unknowns::told`), which the driver empties after each comparison it
//! asks. O(1) to wait and to wake; a comparison is asked
//! again once for each unknown it waited on. This is the list of goals of
//! an attributed variable (Holzbaur, "Metastructures vs. attributed
//! variables in the context of extensible unification", 1992): what a
//! solution wakes is what waited on it, with no scan of what sleeps.

use crate::view::AskingKept;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Reading;
use luminus_diagnostics::Code;
use luminus_rules::ConversionReads;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::terms::{Class, Known, Read as _, Unknown};
use luminus_rules::{
    Blocked, Conversion, EliminationShape, Environment, Escape, Expected, Fitted, GoalHead, GoesOn,
    HeadShape, Held, Next, Owed, Refusal, Renaming, Shape, Typed, Undecided, Value,
    Waiting as KernelWaiting, Wrong,
};

use crate::view::Asking;
use luminus_checker_report::blame::{blame, open_message, open_section};
use luminus_checker_state::checker::{Stop, Stopping, Where};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::unknowns::{Purpose, Waiting, Waits};
use luminus_names::names::Place;
use luminus_structures::Map;

/// Goes on from what conversion left blocked: each
/// pair headed by an unknown is solved where it fits, a pair whose
/// unknown was solved since is asked again by conversion alone, and what
/// is left waits. A pair set aside goes again once what it waits on is
/// solved, so no answer depends on the order of the pairs. A pair waits
/// only on an unknown not solved (`Check::waiting_on`), so a round asks
/// a pair again only after a solution of the round before, and the loop
/// ends with the unknowns it can solve. Where nothing
/// else moves, a `match` on an unknown against a value written with a
/// constructor is inverted (`inverted`). What still waits is the answer,
/// whose first pair says the unknown to wait on; the rules ask the pairs
/// again themselves, and owe what is still blocked (`luminus_rules`,
/// `owed.rs`). O(the pairs, each solved or asked once for each unknown
/// it waited on).
pub fn undecided(check: &mut Asking<'_, '_>, blocked: Blocked) -> Result<Conversion, Wrong> {
    let mut pending = check.checker.rules.converting().blocked_pairs(blocked);
    let mut waiting: Vec<Undecided> = Vec::new();
    let mut invertible = Vec::new();
    loop {
        // New pairs are asked after those before them, in the same loop.
        let mut at = 0;
        while let Some(&pair) = pending.get(at) {
            at += 1;
            if check.checker.rules.writer().solution(pair.on()).is_some() {
                match check.typing().asked_again(&pair)? {
                    Conversion::Equal => {}
                    Conversion::Blocked(more) => {
                        pending.extend(check.checker.rules.converting().blocked_pairs(more))
                    }
                    apart @ Conversion::Apart(_) => return Ok(apart),
                }
                continue;
            }
            let Some((unknown, flexible, other)) = pair.headed() else {
                if let Some((unknown, flexible, word)) = under_number(check, &pair)?
                    && let Solving::Solved =
                        luminus_rules::Typing::as_asked(check, &pair, |check| {
                            solved_with(check, unknown, flexible, word)
                        })?
                {
                    continue;
                }
                waiting.push(pair);
                continue;
            };
            match luminus_rules::Typing::as_asked(check, &pair, |check| {
                solved_pair(check, unknown, flexible, other)
            })? {
                Solving::Solved => {}
                Solving::Waits(on) => {
                    waiting.push(check.checker.rules.converting().waiting_on(pair, on))
                }
                Solving::Inverts => {
                    invertible.push((unknown, flexible, other));
                    waiting.push(pair);
                }
            }
        }
        pending.clear();
        let (again, still): (Vec<_>, Vec<_>) = waiting
            .into_iter()
            .partition(|pair| check.checker.rules.writer().solution(pair.on()).is_some());
        (pending, waiting) = (again, still);
        if pending.is_empty() && !inverted_any(check, &mut invertible)? {
            break;
        }
    }
    Ok(check.checker.rules.converting().of_pairs(waiting))
}

/// The unknown a comparison waits on once its pairs were gone on from
/// (`undecided`): that of the first pair still blocked, or that the
/// rules found where the search left none.
fn waits_on(check: &Checker<'_>, answer: Conversion, owed: Owed) -> Option<Unknown> {
    match answer {
        Conversion::Blocked(blocked) => check.rules.first_waits_on(blocked),
        Conversion::Equal | Conversion::Apart(_) => None,
    }
    .or(owed.waits_on())
}

/// A rule that is a value goes on from a step that waits (`luminus_rules`,
/// `call.rs`): the pairs are solved from (`undecided`), the rules ask
/// them again and go on, and a comparison they owe is kept to be asked
/// again where the walk stands.
pub fn went_on<'s, S: GoesOn>(
    check: &mut Asking<'_, 's>,
    waiting: KernelWaiting<S>,
) -> Stopping<S::Step> {
    Ok(answered(check, waiting)??)
}

/// What the rule that waited answers once its pairs were gone on from
/// (`went_on`), its refusal as it is, for a driver that says one as the
/// source names it.
pub fn answered<'s, S: GoesOn>(
    check: &mut Asking<'_, 's>,
    waiting: KernelWaiting<S>,
) -> Result<Result<S::Step, Refusal>, Wrong> {
    let answer = undecided(check, waiting.blocked())?;
    Ok(match waiting.answered(&mut check.typing()) {
        Ok((step, owed)) => {
            if let Some(owed) = owed {
                let on = waits_on(check.checker, answer, owed);
                owed_waits(check.checker, owed, on);
            }
            Ok(step)
        }
        Err(refusal) => Err(refusal),
    })
}

/// The step after one that compared: given, or gone on to from a wait
/// (`went_on`).
pub fn next<'s, S: GoesOn>(check: &mut Asking<'_, 's>, next: Next<S>) -> Stopping<S::Step> {
    match next {
        Next::Step(step) => Ok(step),
        Next::Waits(waiting) => went_on(check, *waiting),
    }
}

/// A comparison the rules owe, with the unknown to wait on.
type OwedOn = (Owed, Option<Unknown>);

/// The answer of a question of the rules that compares a value with a
/// type on the way (`luminus_rules`, `Fitted`): the pairs of each
/// comparison it left blocked are solved from (`undecided`), and the
/// rules ask them again, owing what is still blocked; each comparison
/// owed comes back with the unknown to wait on. The one place an asker
/// goes on from what a question left blocked.
fn answered_question<T>(
    check: &mut Asking<'_, '_>,
    fitted: Fitted<T>,
) -> Result<(T, Vec<OwedOn>), Refusal> {
    let answers = solved_from(check, &fitted)?;
    let (answer, owed) = fitted.answered(&mut check.typing())?;
    let owed = owed
        .into_iter()
        .zip(answers)
        .filter_map(|(owed, answer)| Some((owed?, answer)))
        .map(|(owed, answer)| (owed, waits_on(check.checker, answer, owed)))
        .collect();
    Ok((answer, owed))
}

/// What the search makes of the pairs of each comparison a question
/// left blocked (`undecided`), in their order.
fn solved_from<T>(
    check: &mut Asking<'_, '_>,
    fitted: &Fitted<T>,
) -> Result<Vec<Conversion>, Wrong> {
    let waiting = fitted.waiting().to_vec();
    let mut answers = Vec::with_capacity(waiting.len());
    for (blocked, _) in waiting {
        answers.push(undecided(check, blocked)?);
    }
    Ok(answers)
}

/// `answered_question`, each comparison owed kept to be asked again
/// where the walk stands.
fn answered_kept<T>(check: &mut Asking<'_, '_>, fitted: Fitted<T>) -> Result<T, Refusal> {
    let (answer, owed) = answered_question(check, fitted)?;
    for (owed, on) in owed {
        owed_waits(check.checker, owed, on);
    }
    Ok(answer)
}

/// The answer of a question once the pairs it left blocked are solved
/// from, where every comparison is equal: one still blocked refuses on
/// what it waits on (`Fitted::settled`).
fn settled_question<T>(check: &mut Asking<'_, '_>, fitted: Fitted<T>) -> Result<T, Refusal> {
    solved_from(check, &fitted)?;
    fitted.settled(&mut check.typing())
}

/// What a question of the rules answers once what it left blocked is
/// gone on from (`answered_question`), a comparison that still waits
/// kept to be asked again, and a refusal blamed at a place as a fit
/// there is (`fits`).
pub fn fitted_at<T>(check: &mut Asking<'_, '_>, fitted: Fitted<T>, at: impl Where) -> Stopping<T> {
    match answered_kept(check, fitted) {
        Ok(answer) => Ok(answer),
        Err(Refusal::Differs(wrong, differ)) if Refusal::Wrong(wrong).is_mismatch() => {
            Err(luminus_checker_report::blame::mismatch(
                check.checker,
                differ.found,
                differ.expected,
                at,
            ))
        }
        Err(refusal) => Err(blame(check.checker, refusal.into(), at)),
    }
}

/// Whether a type found fits the type expected (`Check::fits`), what the
/// comparison left blocked solved from and not kept: where it still
/// waits, the refusal says on what.
///
/// # Errors
///
/// `Mismatch`, `Level`, and the unknown a comparison still waits on.
pub fn fit(check: &mut Asking<'_, '_>, found: Value, expected: Value) -> Result<(), Refusal> {
    let fitted = fitted(check, found, expected)?;
    settled_question(check, fitted)
}

/// Whether two values convert, by conversion alone and what it leaves
/// blocked solved from: an answer still blocked waits on its pairs.
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
pub fn converted(
    check: &mut Asking<'_, '_>,
    left: Value,
    right: Value,
) -> Result<Conversion, Wrong> {
    match check
        .checker
        .rules
        .converting()
        .conversion_asked(left, right)?
    {
        Conversion::Blocked(blocked) => undecided(check, blocked),
        answer @ (Conversion::Equal | Conversion::Apart(_)) => Ok(answer),
    }
}

/// `converted` at last (`Check::at_last`): two calls of one definition
/// that wait are one where their arguments are, and the pairs are gone on
/// from so too.
///
/// # Errors
///
/// As `converted`.
pub fn converted_at_last(
    check: &mut Asking<'_, '_>,
    left: Value,
    right: Value,
) -> Result<Conversion, Wrong> {
    luminus_rules::Typing::at_last(check, |check| converted(check, left, right))
}

/// The proposer's application of values (`Check::applied`), what it left
/// blocked gone on from and kept.
///
/// # Errors
///
/// As `Check::applied`, and what the comparisons refuse once solved.
pub fn applied(
    check: &mut Asking<'_, '_>,
    callee: luminus_rules::Callee,
    values: &[Value],
) -> Result<(Value, Value), Refusal> {
    let fitted = check.checker.rules.writing().applied(callee, values)?;
    answered_kept(check, fitted)
}

/// The callee called on `values`, a call even of none
/// (`Check::called_on`), as `applied`.
///
/// # Errors
///
/// As `Check::called_on`.
pub fn called_on(
    check: &mut Asking<'_, '_>,
    callee: luminus_rules::Callee,
    values: &[Value],
) -> Result<(Value, Value), Refusal> {
    let fitted = check.checker.rules.writing().called_on(callee, values)?;
    answered_kept(check, fitted)
}

/// A tuple at its tuple type over values (`Check::tuple_at`), as
/// `applied`.
///
/// # Errors
///
/// As `Check::tuple_at`.
pub fn tuple_at(
    check: &mut Asking<'_, '_>,
    tuple_type: Value,
    fields: &[Value],
) -> Result<Value, Refusal> {
    let fitted = check.checker.rules.writing().tuple_at(tuple_type, fields)?;
    answered_kept(check, fitted)
}

/// The next binder of a telescope given a value fitted to it
/// (`Check::give_fitted`), as `applied`.
///
/// # Errors
///
/// As `Check::give_fitted`.
pub fn give_fitted(
    check: &mut Asking<'_, '_>,
    telescope: &mut luminus_rules::Telescope,
    value: Value,
) -> Result<(), Refusal> {
    let fitted = check
        .checker
        .rules
        .writing()
        .give_fitted(telescope, value)?;
    answered_kept(check, fitted)
}

/// The next field of a record given a value fitted to its type
/// (`Check::give_record_field`), as `applied`.
///
/// # Errors
///
/// As `Check::give_record_field`.
pub fn give_record_field(
    check: &mut Asking<'_, '_>,
    record: &mut luminus_rules::RecordFields,
    value: Value,
) -> Result<(), Refusal> {
    let fitted = check
        .checker
        .rules
        .writing()
        .give_record_field(record, value)?;
    answered_kept(check, fitted)
}

/// The constructors of the `type` a value is of, given fields
/// (`Check::constructor_fields`), as `applied`.
///
/// # Errors
///
/// As `Check::constructor_fields`.
pub fn constructor_fields(
    check: &mut Asking<'_, '_>,
    of: Value,
    number: luminus_rules::terms::ConstructorNumber,
    fields: &[Value],
) -> Result<Option<luminus_rules::ConstructorAt>, Refusal> {
    let fitted = check
        .checker
        .rules
        .writing()
        .constructor_fields(of, number, fields)?;
    answered_kept(check, fitted)
}

/// A value written back as the part a rule asked for at a type
/// (`Check::written_back`), as `applied`.
///
/// # Errors
///
/// As `Check::written_back`.
pub fn written_back(
    check: &mut Asking<'_, '_>,
    value: Value,
    expected: luminus_rules::Expected,
) -> Result<luminus_rules::Typed, Refusal> {
    let fitted = check.typing().written_back(value, expected)?;
    answered_kept(check, fitted)
}

/// What solving a pair headed by an unknown comes to. Its wait is no
/// `Stop::Waits`: a pair that waits stays owed, a row of the rules that
/// keeps it and is asked again once what it waits on is solved
/// (`luminus_rules`, `owed.rs`), so the solver goes on to the next pair.
// tidy(keeps_wait): a pair whose solution waits stays owed: the rules' row is its keeper
enum Solving {
    Solved,
    /// It waits on this unknown.
    Waits(Unknown),
    /// It is a `match` on its unknown, which may be inverted.
    Inverts,
}

/// Solves `unknown`, at the head of `flexible`, with the other value as
/// conversion found it, a call written as the call, and with its weak
/// head only where that is not written in the unknown's scope: a call
/// whose arguments name what its body drops.
fn solved_pair(
    check: &mut Asking<'_, '_>,
    unknown: Unknown,
    flexible: Value,
    other: Value,
) -> Result<Solving, Wrong> {
    let found = solved_with(check, unknown, flexible, other)?;
    if !matches!(found, Solving::Waits(on) if on == unknown) {
        return Ok(found);
    }
    let opened = check.checker.rules.converting().weak_head(other)?;
    if opened == other {
        return Ok(found);
    }
    solved_with(check, unknown, flexible, opened)
}

/// Inverts the first of the `match`es on unknowns met that inverts:
/// whether one did. Those tried are dropped.
// tidy(waits stop_waits): a pair whose inversion waits is not inverted: it stays owed, and is asked
// again once what it waits on is solved
fn inverted_any(
    check: &mut Asking<'_, '_>,
    invertible: &mut Vec<(Unknown, Value, Value)>,
) -> Result<bool, Wrong> {
    for (unknown, flexible, other) in std::mem::take(invertible) {
        match inverted(check, unknown, flexible, other) {
            Ok(true) => return Ok(true),
            // One that waits is not inverted: its pair stays owed, and is
            // asked again once what it waits on is solved.
            Ok(false) | Err(Stop::Reported | Stop::Waits(_)) => {}
            Err(Stop::Refusal(refused)) => return Err(refused.wrong()),
        }
    }
    Ok(false)
}

/// A pair `natural(?x)` against a closed number, the number of an
/// unsigned integer of a fixed type whose word is an unknown alone: the
/// unknown, read as the pair reads it, and the word of that number at
/// its type, which the rule of a literal makes only where the number is
/// in the range of the type. `natural` is injective, so that word is the
/// one solution, as Agda solves an unknown under a constructor. None
/// for any other pair. O(the words of the number).
// tidy(decides shape): unification: a member with no body at an unknown, as a number
// tidy(drops_error): a pair of a number against an unknown word is read here or not at all: one not
// read waits with the other pairs, and is asked again once what it waits on is solved (`undecided`)
fn under_number(
    check: &mut Asking<'_, '_>,
    pair: &Undecided,
) -> Result<Option<(Unknown, Value, Value)>, Wrong> {
    let Some(natural) = check
        .checker
        .members
        .offered(luminus_names::role_table::Role::NaturalOf)
    else {
        return Ok(None);
    };
    let (left, right) = pair.sides();
    for (number, other) in [(left, right), (right, left)] {
        // A call of a member with no body at an unknown is a head
        // nothing opens, at those arguments.
        let number = check.checker.rules.converting().weak_head(number)?;
        let (head, arguments) = match check.typing().shape(number)?.0 {
            Shape::Neutral(neutral) => match check.typing().neutral(neutral) {
                luminus_rules::NeutralShape {
                    head: luminus_rules::HeadShape::Member(head),
                    of: None,
                    elimination: Some(luminus_rules::EliminationShape::Apply(arguments)),
                } => (head, arguments),
                _ => continue,
            },
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_) => continue,
        };
        let Some((of, None)) = check.typing().shape(head)?.0.member_applied() else {
            continue;
        };
        if !natural.is(of.block, of.member) {
            continue;
        }
        let word = check
            .checker
            .rules
            .converting()
            .argument_at(arguments, arguments.count() - 1)?;
        let Some((unknown, _)) = check.typing().shape(word)?.0.unknown() else {
            continue;
        };
        let Some(words) = check.checker.rules.converting().closed_natural(other)? else {
            continue;
        };
        let Ok(Some(type_)) = check.typing().type_of_value(word) else {
            continue;
        };
        let Ok(expected) = check.typing().as_type(type_) else {
            continue;
        };
        let made = luminus_rules::Typing::part_apart(check, move |check| {
            Ok::<_, Stop>(check.typing().number(
                luminus_rules::Fresh::NEW,
                expected,
                false,
                &words,
            )?)
        });
        let Ok(literal) = made else {
            continue;
        };
        let value = check.typing().value(&literal)?;
        check.typing().given_up(literal);
        return Ok(Some((unknown, word, value)));
    }
    Ok(None)
}

/// Solves `unknown` with `other`, or says why it waits.
// tidy(decides answered_by_search): no comparison solves a request the search answers
// tidy(waits escape_waits): a pair whose solution waits stays owed, the rules' row its keeper
// tidy(waits stop_waits): a pair whose solution waits stays owed, the rules' row its keeper
// tidy(waits refusal_stuck): the refusal of a `Refused`, which is never a wait: what is not `Wrong`
// is malformed there
// tidy(decides shape): unification: the unknown and the environment it is read in
fn solved_with(
    check: &mut Asking<'_, '_>,
    unknown: Unknown,
    flexible: Value,
    other: Value,
) -> Result<Solving, Wrong> {
    // One unknown read in two environments that hold the same values for
    // its scope is one value, whatever it is solved to.
    if let Some((_, environment)) = check.typing().shape(flexible)?.0.unknown()
        && let Some((found, read_in)) = check.typing().shape(other)?.0.unknown()
        && found == unknown
    {
        let depth = check.checker.rules.writer().unknown_depth(unknown);
        let same = read_in == environment
            || check
                .checker
                .rules
                .converting()
                .differing(environment, read_in, depth)
                .is_some_and(|differ| differ.is_empty());
        return Ok(if same {
            Solving::Solved
        } else {
            Solving::Waits(unknown)
        });
    }
    let entry = luminus_checker_state::checker::unknowns(check.checker)
        .entry(unknown)
        .clone();
    // A token is found by the search alone, the value of a binding
    // decided late by the end of the block, and what stands for a part
    // that failed by nothing.
    let searched = match &entry.role {
        Purpose::Late | Purpose::Failed(_) => true,
        Purpose::Token { mark, .. } => {
            let (mark, type_) = (
                *mark,
                check
                    .checker
                    .rules
                    .converting()
                    .entry_type(unknown)
                    .ok_or(Wrong::malformed())?,
            );
            match answered_by_search(check, mark, type_) {
                Ok(searched) => searched,
                // Whether the search answers it waits: so does the pair.
                Err(Stop::Waits(on)) => return Ok(Solving::Waits(on)),
                Err(Stop::Refusal(refused)) => match refused.refusal() {
                    Refusal::Wrong(wrong) => return Err(wrong),
                    Refusal::Stuck(_) | Refusal::Differs(..) => return Err(Wrong::malformed()),
                },
                Err(Stop::Reported) => return Err(Wrong::malformed()),
            }
        }
        Purpose::Hole
        | Purpose::Binder { .. }
        | Purpose::Made
        | Purpose::Part
        | Purpose::Place { .. }
        | Purpose::Left
        | Purpose::Kind
        | Purpose::LoopValue { .. } => false,
    };
    if searched {
        return Ok(Solving::Waits(unknown));
    }
    let made_under = entry.refined;
    let home = check
        .checker
        .rules
        .entry_environment(unknown)
        .ok_or(Wrong::malformed())?;
    // A branch entered since the unknown was made does not solve it with
    // a variable the branch learned the value of.
    if made_under != check.checker.rules.converting().refinement() {
        match check.typing().holds_refined(other, made_under) {
            Ok(false) => {}
            Ok(true) => return Ok(Solving::Waits(unknown)),
            Err(refusal) => match Stop::from(refusal) {
                Stop::Waits(on) => return Ok(Solving::Waits(on)),
                Stop::Refusal(refused) => return Err(refused.wrong()),
                Stop::Reported => return Err(Wrong::malformed()),
            },
        }
    }
    let (shape, flexible) = check.typing().shape(flexible)?;
    let Some((_, environment)) = shape.unknown() else {
        // The unknown applied to distinct variables out of its scope is
        // the function of them (Miller's pattern rule).
        if let Some(spine) = spine(check, unknown, flexible, home)?
            && let Some(type_) = check.checker.rules.converting().entry_type(unknown)
        {
            // Of two unknowns the one of the deeper scope is solved, to
            // the function applied, before the function is pruned to what
            // the deeper one could be: a callee's binder left out, met
            // with a part of a loop's head (`heads.rs`).
            if let Some((found, read_in)) = check.typing().shape(other)?.0.unknown()
                && found != unknown
                && Some(read_in) == check.checker.rules.entry_environment(found)
                && check.checker.rules.scope_within(unknown, found)
                && deeper_solved(check, found, flexible)?
            {
                return Ok(Solving::Solved);
            }
            // A part of a loop's head that waits is solved to what holds
            // no unknown made after it: the decision reads it whole
            // (`heads.rs`), and a pair it is not solved by waits.
            let restricts = match crate::heads::waiting_part(check.asking, unknown) {
                true => luminus_rules::Restricts::Nothing,
                false => luminus_rules::Restricts::Deeper,
            };
            return Ok(
                match check
                    .checker
                    .rules
                    .writing()
                    .solve_to_spine(unknown, type_, &spine, other, restricts)?
                {
                    Ok(()) => Solving::Solved,
                    Err(Escape::Waits(on)) => Solving::Waits(on),
                    Err(Escape::OutOfScope | Escape::Occurs | Escape::OtherType) => {
                        Solving::Waits(unknown)
                    }
                    Err(Escape::Wrong(wrong)) => return Err(wrong),
                },
            );
        }
        // What eliminates the unknown computes once it is solved. A case
        // on it may be inverted (`inverted`).
        if let Some(neutral) = check.typing().shape(flexible)?.0.neutral() {
            let shape = check.typing().neutral(neutral);
            if let (Some((met, _)), Some(_), None) = (
                shape.head.unknown(),
                shape.elimination.and_then(EliminationShape::case),
                shape.of,
            ) && met == unknown
            {
                return Ok(Solving::Inverts);
            }
        }
        return Ok(Solving::Waits(unknown));
    };
    if environment != home {
        let Some(renaming) = inverse(check, unknown, home, environment)? else {
            return Ok(Solving::Waits(unknown));
        };
        return Ok(
            match check
                .checker
                .rules
                .writing()
                .solve_to(unknown, other, Some(renaming))?
            {
                Ok(()) => Solving::Solved,
                Err(Escape::Waits(on)) => Solving::Waits(on),
                Err(Escape::OutOfScope | Escape::Occurs | Escape::OtherType) => {
                    Solving::Waits(unknown)
                }
                Err(Escape::Wrong(wrong)) => return Err(wrong),
            },
        );
    }
    let (shape, other) = check.typing().shape(other)?;
    let other_unknown = match shape {
        Shape::Unknown {
            unknown: found,
            environment: read_in,
        } => (Some(read_in) == check.checker.rules.entry_environment(found)).then_some(found),
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Tuple(_)
        | Shape::Rigid(..)
        | Shape::Constructed(..)
        | Shape::Local(_)
        | Shape::Neutral(_)
        | Shape::Literal(_) => None,
    };
    match check
        .checker
        .rules
        .writing()
        .solve_to(unknown, other, None)?
    {
        Ok(()) => Ok(Solving::Solved),
        Err(Escape::Wrong(wrong)) => Err(wrong),
        Err(Escape::Waits(on)) => Ok(Solving::Waits(on)),
        // A pair at two types solves nothing: it stays owed, and is asked
        // again once a pair of the unknown's type solves it.
        Err(Escape::OtherType) => Ok(Solving::Waits(unknown)),
        Err(Escape::OutOfScope | Escape::Occurs) => {
            // Of two unknowns the one of the deeper scope is solved.
            if let Some(found) = other_unknown
                && deeper_solved(check, found, flexible)?
            {
                return Ok(Solving::Solved);
            }
            Ok(Solving::Waits(unknown))
        }
    }
}

/// Whether the unknown of the deeper scope of a pair of two is solved to
/// the other side: the first of two ways to solve the pair. Where it
/// cannot be written, the pair is solved the other way, which waits
/// where it must (`solved_with`). O(the solution written).
// tidy(waits escape_waits): the first of two ways to solve a pair: where the deeper unknown cannot
// be solved, the pair is solved the other way, which waits where it must
fn deeper_solved(
    check: &mut Asking<'_, '_>,
    found: Unknown,
    flexible: Value,
) -> Result<bool, Wrong> {
    Ok(
        match check
            .checker
            .rules
            .writing()
            .solve_to(found, flexible, None)?
        {
            Ok(()) => true,
            Err(Escape::Waits(_) | Escape::OutOfScope | Escape::Occurs | Escape::OtherType) => {
                false
            }
            Err(Escape::Wrong(wrong)) => return Err(wrong),
        },
    )
}

/// The variables an unknown is applied to, where it is read in its own
/// environment and each argument is a variable with no value, out of the
/// unknown's scope and met once: the spine of Miller's pattern. None for
/// any other value. O(the arguments, each looked for among those before
/// it).
// tidy(decides spine_step): the runs of arguments an unknown is applied to, for its solution
// tidy(as_it_stands): the arguments of a pattern are variables as they stand: an unknown there is
// no pattern, and the pair stays blocked
// tidy(decides shape): unification: an unknown applied to variables, Miller's pattern
fn spine(
    check: &mut Asking<'_, '_>,
    unknown: Unknown,
    flexible: Value,
    home: Environment,
) -> Result<Option<Vec<luminus_rules::Local>>, Wrong> {
    let Some(mut at) = check.typing().shape(flexible)?.0.neutral() else {
        return Ok(None);
    };
    let mut layers = Vec::new();
    loop {
        let shape = check.typing().neutral(at);
        let Some(arguments) = shape.elimination.and_then(EliminationShape::arguments) else {
            return Ok(None);
        };
        layers.push(arguments);
        match (shape.of, shape.head) {
            (Some(of), _) => at = of,
            (
                None,
                HeadShape::Unknown {
                    unknown: met,
                    environment,
                },
            ) if met == unknown && environment == home => break,
            _ => return Ok(None),
        }
    }
    let mut spine = Vec::new();
    for arguments in layers.into_iter().rev() {
        for position in 0..arguments.count() {
            let argument = check
                .checker
                .rules
                .converting()
                .argument_at(arguments, position)?;
            // A variable as it stands: an unknown there is no pattern, and
            // the pair stays blocked.
            let Some(local) = check
                .checker
                .rules
                .converting()
                .force(argument)?
                .as_it_stands()
                .local()
            else {
                return Ok(None);
            };
            let of_scope = check.typing().local_level(local, Some(unknown)).is_some();
            if of_scope
                || check
                    .checker
                    .rules
                    .converting()
                    .local_value(local)
                    .is_some()
                || spine.contains(&local)
            {
                return Ok(None);
            }
            spine.push(local);
        }
    }
    Ok(Some(spine))
}

/// The renaming that inverts the reading of an unknown in an environment
/// other than that of its scope: each binder whose value differs holds
/// there a variable, met once and not a variable of the scope, which the
/// solution names as that binder. None where a value that differs is no
/// such variable: the equation is then no pattern, and waits. O(the
/// binders from the innermost to the last that differs, squared where
/// many differ, since each is looked for among those before it).
// tidy(as_it_stands): the arguments of a pattern are variables as they stand: an unknown there is
// no pattern, and the pair stays blocked
fn inverse(
    check: &mut Asking<'_, '_>,
    unknown: Unknown,
    home: Environment,
    read: Environment,
) -> Result<Option<Renaming>, Wrong> {
    let depth = check.checker.rules.writer().unknown_depth(unknown);
    let Some(differ) = check
        .checker
        .rules
        .converting()
        .differing(home, read, depth)
    else {
        return Ok(None);
    };
    let mut renaming = Renaming {
        read: Some(read),
        ..Renaming::default()
    };
    for slot in differ {
        // A variable as it stands: an unknown there is no pattern, and
        // the pair stays blocked.
        let Some(local) = check
            .checker
            .rules
            .converting()
            .force(slot.read)?
            .as_it_stands()
            .local()
        else {
            return Ok(None);
        };
        let of_scope = check.typing().local_level(local, Some(unknown)).is_some();
        if of_scope || renaming.naming.iter().any(|(met, _)| *met == local) {
            return Ok(None);
        }
        renaming.naming.push((local, slot.level));
        if let Some(hidden) = check
            .checker
            .rules
            .converting()
            .force(slot.home)?
            .as_it_stands()
            .local()
        {
            renaming.hidden.push(hidden);
        }
    }
    Ok(Some(renaming))
}

/// Compares a type found with the type expected, blamed at `place`:
/// refused where they differ, kept where the rules owe it.
pub fn compare(
    check: &mut Asking<'_, '_>,
    found: Value,
    expected: Value,
    place: Place,
) -> Stopping<()> {
    let fitted = fitted(check, found, expected);
    match fitted.and_then(|fitted| answered_question(check, fitted)) {
        Ok(((), owed)) => {
            for (owed, on) in owed {
                owed_waits_at(check.checker, owed, on, place);
            }
            Ok(())
        }
        Err(refusal) => Err(compare_refused(
            check.checker,
            refusal,
            (found, expected),
            place,
        )),
    }
}

/// Compares a type found with the type expected where no place is
/// blamed: what the rules owe is kept, and a refusal goes back to the
/// walk, which blames it.
pub fn fits_or_waits(
    check: &mut Asking<'_, '_>,
    found: Value,
    expected: Value,
) -> Result<(), Refusal> {
    let fitted = fitted(check, found, expected)?;
    answered_kept(check, fitted)
}

/// The rules' fit of a type found to the type expected (`Check::fits`):
/// the one place it is asked, whose answer every asker here goes on from
/// (`answered_question`, `settled_question`).
// tidy(decides fits): the one asker of the rules' fit, whose answer the askers here go on from, the
// rules owing what it leaves blocked
fn fitted(
    check: &mut Asking<'_, '_>,
    found: Value,
    expected: Value,
) -> Result<Fitted<()>, Refusal> {
    check.typing().fits(found, expected)
}

/// Keeps a comparison the rules owe, where the walk stands, to ask it
/// again once the unknown it waits on is solved; at once where it waits
/// on none.
fn owed_waits(check: &mut Checker<'_>, owed: Owed, on: Option<Unknown>) {
    let place = luminus_checker_state::checker::standing_place(check);
    owed_waits_at(check, owed, on, place);
}

/// `owed_waits`, blamed at `place` where it is refused.
fn owed_waits_at(check: &mut Checker<'_>, owed: Owed, on: Option<Unknown>, place: Place) {
    let asked = check.here.check_asked_at(place);
    let step = Waiting::new(Waits::Owed(owed, asked), place);
    let unknowns = luminus_checker_state::checker::unknowns(check);
    match on {
        Some(on) => {
            unknowns.wait_new(on, step);
        }
        None => unknowns.woken_new(step),
    }
}

/// Asks a comparison the rules owe again, a step that waited (`drain`),
/// under the refinement it was asked under: the rules ask it whole, the
/// pairs it leaves blocked are solved from, and the rules ask them
/// again. Discharged, the step is answered; still owed, it waits on the
/// next unknown; apart, the mismatch is said at its place.
pub(crate) fn owed_compared(
    check: &mut Asking<'_, '_>,
    owed: Owed,
    place: Place,
    kept: u32,
) -> Stopping<()> {
    let comparison = owed.comparison();
    let asked = check.typing().owed_asked(owed);
    match asked.and_then(|fitted| answered_question(check, fitted)) {
        Ok(((), still)) => {
            let unknowns = luminus_checker_state::checker::unknowns(check.checker);
            match still.first() {
                Some(&(_, Some(on))) => unknowns.wait(on, kept),
                // Owed on nothing the search can name: asked again where
                // the definition ends.
                Some(&(_, None)) => {}
                None => {
                    unknowns.mark_answered(kept);
                }
            }
            Ok(())
        }
        Err(refusal) => {
            let sides = (comparison.found(), comparison.expected());
            Err(compare_refused(check.checker, refusal, sides, place))
        }
    }
}

/// A comparison refused at a place: a mismatch says both types.
fn compare_refused(
    check: &mut Checker<'_>,
    refusal: Refusal,
    (found, expected): (Value, Value),
    place: Place,
) -> Stop {
    match refusal.is_mismatch() {
        true => luminus_checker_report::blame::mismatch(check, found, expected, place),
        false => blame(check, refusal.into(), place),
    }
}

/// Inverts a `match` on an unknown met by a value written with a
/// constructor (`language/syntax.md`, Unification; `language/proofs.md`,
/// Decided equality, Inversion): where each constructor of the unknown's
/// type, at new unknowns for its fields, makes the `match` compute to a
/// value written with a constructor no other gives, the unknown is the
/// one whose head is that of the value. Agda's injectivity
/// (`Agda.TypeChecking.Injectivity`): the solution is forced, so it is
/// taken at once. Each constructor is tried in an attempt given up.
/// Whether the unknown was solved. O(the constructors, each a solution
/// and a weak head).
fn inverted(
    check: &mut Asking<'_, '_>,
    unknown: Unknown,
    flexible: Value,
    other: Value,
) -> Stopping<bool> {
    if check.checker.rules.writer().solution(unknown).is_some() {
        return Ok(false);
    }
    let Some(target) = crate::shapes::constructor_head(check, other)? else {
        return Ok(false);
    };
    let Some(type_) = check.checker.rules.converting().entry_type(unknown) else {
        return Ok(false);
    };
    let Some(count) = check.typing().constructors_split(type_)? else {
        return Ok(false);
    };
    let mut heads = Vec::with_capacity(count);
    let mut chosen = None;
    for number in luminus_rules::terms::ConstructorNumber::each(count) {
        // The head the constructor gives is read, and solving taken back.
        let tried = luminus_checker_state::checker::attempt(check, |check| {
            let head = solved_as(check, unknown, type_, number).and_then(|solved| match solved {
                true => crate::shapes::constructor_head(check, flexible),
                false => Ok(None),
            });
            Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp(
                head,
            ))
        })?;
        let head = match tried {
            luminus_checker_state::checker::Tried::GivenUp(head) => head,
            luminus_checker_state::checker::Tried::Kept(()) => Ok(None),
        };
        match head? {
            Some(head) if !heads.contains(&head) => {
                if head == target {
                    chosen = Some(number);
                }
                heads.push(head);
            }
            _ => return Ok(false),
        }
    }
    let Some(number) = chosen else {
        return Ok(false);
    };
    solved_as(check, unknown, type_, number)
}

/// Solves an unknown to the constructor of that number of its type, at a
/// new unknown for each field: whether it is solved.
fn solved_as(
    check: &mut Asking<'_, '_>,
    unknown: Unknown,
    type_: Value,
    number: luminus_rules::terms::ConstructorNumber,
) -> Stopping<bool> {
    let Some(mut record) = check
        .checker
        .rules
        .writing()
        .constructor_fields_of(type_, number)?
    else {
        return Ok(false);
    };
    while let Some(field_type) = check.checker.rules.writing().next_record_field(&record)? {
        let (_, typed) = check.checker.rules.writing().hole_of(field_type)?;
        let field = check.typing().value(&typed)?;
        // A field given goes on from what its fit left blocked, which may
        // solve another unknown as a constructor in turn: a level of the
        // stack for each.
        check.nested(|check| give_record_field(check, &mut record, field))?;
    }
    let Some(value) = check.checker.rules.writing().record_value(&record)? else {
        return Ok(false);
    };
    Ok(check
        .checker
        .rules
        .writing()
        .solve_to(unknown, value, None)?
        .refused_as_none()?
        .is_some())
}

/// Runs `end` where a statement, a scope inside it or the definition
/// ends: what the run held to the end of the statement (`Woken`) is taken
/// up there, so what a statement ends with, as a signature before its
/// body, is whole before what it types is read, as Lean and Agda finish
/// a header before its body.
pub fn at_an_end<'s, L: crate::view::HoldsAsking<'s>, T>(
    check: &mut L,
    end: impl FnOnce(&mut L) -> Stopping<T>,
) -> Stopping<T> {
    luminus_structures::setting::with(
        check,
        luminus_checker_state::unknowns::StatementEnding(true),
        end,
    )
}

/// Where a statement began among the unknowns and the walks that no end
/// of a statement has looked at.
#[derive(Clone, Copy)]
pub struct Since {
    pub unknowns: usize,
    pub walks: usize,
}

impl Since {
    /// What a statement that begins now is to look at when it ends.
    pub fn begin(check: &mut Checker<'_>) -> Self {
        let (unknowns, walks) = luminus_checker_state::checker::unknowns(check).unsettled();
        Self { unknowns, walks }
    }

    /// Every unknown and every walk of the definition.
    pub const WHOLE: Self = Self {
        unknowns: 0,
        walks: 0,
    };
}

/// The hypotheses of the scope, kept by the head of their type so that a
/// proposition left out costs the hypotheses of its former and not the
/// scope.
///
/// A hypothesis is a variable of the scope, or a field at any depth of
/// one that is a record or a tuple, whose type is looked for in scope
/// (`language/syntax.md`, A proposition left out). They are entered when
/// one is first asked for, each binder of the scope once: `indexed` is
/// the binders entered, outermost first, which is a prefix of the scope
/// as long as each stands where it stood and the deepest refinement its
/// reading read is in force (`Check::read_under`), so a binder bound
/// before a `match` that read none is entered once for every branch; a
/// binder whose type was stuck is entered again under another
/// refinement, or once the unknown it waited on is solved, either of
/// which may make it compute. Each binder is entered under a
/// number of its own, and what it gives is kept with its place and that
/// number: a binder that left the scope, or an entry an attempt given up
/// dropped (`Log`), leaves its hypotheses behind, told by a number that
/// no longer stands at their place, and they are dropped where they are
/// met. A binder entered again has a new number, so nothing entered
/// before is read again.
///
/// Time: O(the binders that entered the scope since the last question,
/// and their fields) to enter, then O(the hypotheses of one head) for a
/// question, each one comparison of two types as they stand. Space: one
/// entry for each hypothesis entered.
#[derive(Default)]
pub(crate) struct Hypotheses {
    indexed: Vec<Indexed>,
    /// The places in `indexed` of the binders entered with a type that
    /// was stuck, in order: one entered under another refinement than the
    /// one in force, or whose type waited on an unknown solved since, is
    /// entered again, with each binder after it.
    stuck: Vec<u32>,
    /// The places in `indexed` of the binders whose reading read what a
    /// refinement gave, in order: one read under a refinement no longer
    /// in force is entered again, with each binder after it. A binder
    /// that read none holds in every branch.
    read_refined: Vec<u32>,
    /// How many binders were ever entered: each entry is numbered, so
    /// what was entered under a number that no longer stands at its
    /// place is never read again, though its binder is entered anew.
    entered: u32,
    /// The fewest binders `indexed` held since the innermost mark
    /// (`Log`).
    lowest: usize,
    // tidy(table): an answer read again: each hypothesis under the binder it was entered for, read
    // where that binder's `Stamp` holds (`Indexed`)
    by_head: Map<Option<(usize, u32)>, Vec<Hypothesis>>,
    /// The equations, each under the head of each of its sides
    /// (`side_of`): a cast looks one up by the sides it asks
    /// (`equations_of_sides`).
    // tidy(table): an answer read again, as `by_head`
    by_side: Map<Side, Vec<Hypothesis>>,
    /// The facts of function type that end in a type looked for in scope
    /// and no proposition, by the head of that result: a fact of a
    /// judgment read off a type, `function (n: Natural) ->
    /// Splits(F(n))` (`language/proofs.md`, Proofs).
    // tidy(table): an answer read again, as `by_head`
    by_result_head: Map<(usize, u32), Vec<Hypothesis>>,
    /// The binders of a type no constructor of which can be built: each
    /// is a contradiction (`language/proofs.md`, Contradiction).
    never_built: Vec<Hypothesis>,
    /// The tokens, by the head of their type: each a local or a field at
    /// any depth of one (`luminus_checker_tokens`).
    // tidy(table): an answer read again, as `by_head`
    by_token_head: Map<crate::token_requests::Head, Vec<Token>>,
    /// The same tokens, by the root of their address as written
    /// (`addresses.rs`).
    // tidy(table): an answer read again, as `by_head`
    by_root: Map<crate::addresses::Root, Vec<Token>>,
    /// The accesses, by the head of their part and of their content, as a
    /// side of an equation is kept (`side_of`): what the facts of tokens
    /// find at a term a decided procedure reads (`luminus_checker_search`, `token_facts.rs`).
    // tidy(table): an answer read again, as `by_head`
    by_term: Map<Side, Vec<(Token, Spoken)>>,
    /// The links the equations of addresses in scope make, by the local
    /// each defines and by the root it defines it under (`addresses.rs`).
    // tidy(table): an answer read again, as `by_head`
    defined_by: Map<luminus_rules::Local, Vec<Linked>>,
    // tidy(table): an answer read again, as `by_head`
    defined_under: Map<luminus_rules::Local, Vec<Linked>>,
}

/// A binder of the scope entered, the number it was entered under, and
/// the refinement in force then, which the types of its fields were read
/// under.
#[derive(Clone, Copy)]
struct Indexed {
    binder: u32,
    entered: u32,
    /// The refinement in force where it was entered.
    refined: Option<luminus_rules::Refinement>,
    /// What its reading read: what it gave holds wherever that holds
    /// (`luminus_checker_state`, `kept.rs`).
    read: luminus_checker_state::kept::Stamp,
    /// Whether its type was stuck where it was entered: a deeper
    /// refinement, or a solution of the unknown it waited on, may make it
    /// compute to a hypothesis.
    stuck: bool,
    /// The unknown its type waited on where it was entered.
    waited: Option<Unknown>,
}

/// What a reading of the binder entered at `place` answered, or none
/// where a rule refused; where it waits, the binder is stuck on what it
/// waits on and entered again once that is solved (`entered_scope`), and
/// is no hypothesis meanwhile. O(1).
// tidy(waits stop_waits): a binder of the scope whose reading waits is stuck on what it waits on,
// and entered again once that is solved (`entered_scope`)
fn stuck_on<T>(
    check: &mut AskingKept<'_>,
    place: usize,
    read: impl Reading<T>,
) -> Stopping<Option<T>> {
    match read.refused_as_none() {
        Err(Stop::Waits(on)) => {
            let hypotheses = &mut check.logs.hypotheses;
            let entry = &mut hypotheses.indexed[place];
            if !entry.stuck {
                entry.stuck = true;
                hypotheses.stuck.push(place as u32);
            }
            let entry = &mut hypotheses.indexed[place];
            entry.waited.get_or_insert(on);
            Ok(None)
        }
        read => read,
    }
}

/// Whether what was entered under a number at a place of the scope
/// still stands. O(1).
fn standing(indexed: &[Indexed], position: u32, entered: u32) -> bool {
    indexed
        .get(position as usize)
        .is_some_and(|indexed| indexed.entered == entered)
}

impl Hypotheses {
    /// Leaves entered the first `kept` binders.
    fn left(&mut self, kept: usize) {
        self.indexed.truncate(kept);
        self.lowest = self.lowest.min(kept);
    }

    /// Enters a binder under a refinement, aside from the reading in work
    /// (`luminus_checker_state`, `kept.rs`); the number it is entered under.
    fn enter(
        &mut self,
        _: &luminus_checker_state::kept::Aside,
        binder: u32,
        refined: Option<luminus_rules::Refinement>,
    ) -> u32 {
        self.entered += 1;
        self.indexed.push(Indexed {
            binder,
            entered: self.entered,
            refined,
            read: luminus_checker_state::kept::Stamp::NOTHING,
            stuck: false,
            waited: None,
        });
        self.entered
    }

    /// The binder at `place` read under `read`.
    fn read(&mut self, place: usize, read: luminus_checker_state::kept::Stamp) {
        self.indexed[place].read = read;
        if read.read_refined() {
            self.read_refined.push(place as u32);
        }
    }
}

/// An attempt given up drops what it entered: every binder entered since
/// the mark, from the fewest the index held since, which no number left
/// standing can read again. What the attempt entered holds values the
/// rules' rollback released. O(1).
impl luminus_structures::Part for Hypotheses {
    type Mark = usize;

    fn mark(&mut self) -> usize {
        std::mem::replace(&mut self.lowest, self.indexed.len())
    }

    fn keep(&mut self, lowest: usize) {
        self.lowest = self.lowest.min(lowest);
    }

    fn back(&mut self, lowest: usize) {
        self.indexed.truncate(self.lowest);
        self.lowest = self.lowest.min(lowest);
    }
}

/// A link of the scope: the binder of the equation that makes it, with
/// its place in the scope.
#[derive(Clone, Copy)]
struct Linked {
    position: u32,
    entered: u32,
    link: crate::addresses::Link,
}

/// A token of the scope: the binder it is, or is a field of, with its
/// place in the scope, the path of fields from the local, and its type.
#[derive(Clone)]
pub struct Token {
    position: u32,
    entered: u32,
    pub head: crate::token_requests::Head,
    pub local: luminus_rules::Local,
    pub path: Vec<u32>,
    pub type_: Value,
}

impl Token {
    /// The place in the scope of the binder it is, or is a field of.
    #[must_use]
    pub fn position(&self) -> u32 {
        self.position
    }
}

/// A hypothesis: the binder it is, or is a field of, with its place in
/// the scope, its value and its type. The binder and its fields share a
/// place, and stand in the order they were entered (`order`), so the
/// hypotheses gathered from the index stand in one order in every run:
/// the index is keyed by heads, which name blocks by their address.
#[derive(Clone, Copy)]
struct Hypothesis {
    position: u32,
    order: u32,
    entered: u32,
    value: Value,
    type_: Value,
}

/// The head a type is kept under: the member of its former, or none for
/// a type that may convert with one of another head: one with no former
/// at its head, as a function type, and an `Equal`, which stands for
/// what its rows give and so converts with `Unit`, with `Empty`, with a
/// tuple or with a function type.
pub fn head_of(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<(usize, u32)>> {
    // A judgment, by its former, before a definition of one unfolds to
    // what it states.
    if let Some((judgment, _)) = check.checker.rules.converting().judgment_goal(type_)?
        && let Some(role) = luminus_names::role_table::Role::of_judgment(judgment)
        && let Some(played) = check.checker.members.offered(role)
    {
        let (block, member) = played.key();
        return Ok(Some((block, member.index() as u32)));
    }
    if matches!(
        check.checker.rules.converting().known_head(type_)?,
        Some(Known::Equal { .. } | Known::Unit | Known::Empty)
    ) {
        return Ok(None);
    }
    crate::shapes::former_of(check, type_)
}

/// Enters the hypotheses of the binders of the scope that are not
/// entered yet.
fn enter_hypotheses(check: &mut Asking<'_, '_>, _: &Own) -> Stopping<()> {
    enter_scope(check)
}

/// Enters the hypotheses and the tokens of the binders of the scope
/// where the walk stands that are not entered yet.
fn enter_scope(check: &mut Asking<'_, '_>) -> Stopping<()> {
    luminus_checker_state::kept::aside(check, entered_scope)
}

/// `enter_scope`, set aside from the reading around it (`luminus_checker_state`, `kept.rs`).
// tidy(as_it_stands): whether a token of the scope is the mark of a cell in the frame: a type not
// known yet is no mark, as a token is read by its head where it is asked (`token_head`)
// tidy(ends): the fields of a hypothesis, where a record met again on the way down is not entered
fn entered_scope(
    check: &mut Asking<'_, '_>,
    aside: &luminus_checker_state::kept::Aside,
) -> Stopping<()> {
    let mut kept = check
        .checker
        .scope
        .indexed_standing(&check.asking.logs.hypotheses.indexed, |indexed| {
            indexed.binder
        });
    // A binder whose reading read what a refinement no longer in force
    // gave read what a branch learned that does not hold here: entered
    // again, with each binder after it. One that read none holds in
    // every branch, as a cell of the rules' region does.
    let hypotheses = &mut check.asking.logs.hypotheses;
    let indexed = &hypotheses.indexed;
    hypotheses
        .read_refined
        .retain(|&place| (place as usize) < kept.min(indexed.len()));
    let read_refined = hypotheses.read_refined.clone();
    for place in read_refined {
        if !check.asking.logs.hypotheses.indexed[place as usize]
            .read
            .holds(check.checker)
        {
            kept = kept.min(place as usize);
            break;
        }
    }
    let hypotheses = &mut check.asking.logs.hypotheses;
    hypotheses
        .read_refined
        .retain(|&place| (place as usize) < kept);
    // A binder whose type was stuck where it was entered may be a
    // hypothesis under the refinement in force now, or now that the
    // unknown it waited on is solved.
    let refined = check.checker.rules.converting().refinement();
    let hypotheses = &mut check.asking.logs.hypotheses;
    let indexed = &hypotheses.indexed;
    hypotheses
        .stuck
        .retain(|&place| indexed.get(place as usize).is_some_and(|entry| entry.stuck));
    let stuck: Vec<(u32, bool, Option<Unknown>)> = hypotheses
        .stuck
        .iter()
        .map(|&place| {
            let entry = &indexed[place as usize];
            (place, entry.refined != refined, entry.waited)
        })
        .collect();
    if let Some(&(place, _, _)) = stuck.iter().find(|&&(_, moved, waited)| {
        moved
            || waited
                .is_some_and(|unknown| check.checker.rules.writer().solution(unknown).is_some())
    }) {
        kept = kept.min(place as usize);
    }
    let hypotheses = &mut check.asking.logs.hypotheses;
    hypotheses.stuck.retain(|&place| (place as usize) < kept);
    check.asking.logs.hypotheses.left(kept);
    for position in kept..check.checker.scope.entries().len() {
        let entry = &check.checker.scope.entries()[position];
        let (local, binder) = (entry.local, entry.binder);
        let value = Value::from(local);
        let entered = check.asking.logs.hypotheses.enter(aside, binder, refined);
        let place = check.asking.logs.hypotheses.indexed.len() - 1;
        // A join point is no hypothesis: its name is never a value, and
        // inside its own function a call of it is the recursion of the
        // body in work, which only its list makes stand.
        if check.typing().is_join_point(local) {
            continue;
        }
        // A binder the checker made for itself is no hypothesis either:
        // the parts a loop's head opens, whose fields are its names for
        // what the head opens, so a binder left out found among them
        // would take the part of another token; and the fuel of a
        // measure, whose type holds the unknowns of the order, solved
        // only once the bodies of its part are walked, so a decision
        // that read it would wait past every meeting in them.
        if check.checker.scope.is_own(local) {
            continue;
        }
        let start = check.checker.rules.converting().reading_starts();
        let mut order = 0;
        let mut next = || {
            order += 1;
            order
        };
        // The variable, then its fields at any depth, each a record met
        // once on the way down. A local held at `ghost` holds no token in
        // hand: what its fields name is erased.
        // A token is held `tracked`: a field of a value held so is read by
        // its fields (`language/theory.md`, The class), and a local held at
        // `ghost` holds no token in hand.
        let held = check.checker.rules.converting().held_local(local);
        let held = stuck_on(check.asking, place, held)?.unwrap_or(luminus_rules::Held::Ghost);
        let type_ = check.checker.rules.local_type(local);
        let neutral = check
            .checker
            .rules
            .converting()
            .settled_head(type_)
            .map(|settled| settled.neutral().is_some());
        if stuck_on(check.asking, place, neutral)? == Some(true) {
            let waited = check.checker.rules.converting().unknown_read(type_, &[])?;
            let hypotheses = &mut check.asking.logs.hypotheses;
            let place = hypotheses.indexed.len() - 1;
            if !hypotheses.indexed[place].stuck {
                hypotheses.stuck.push(place as u32);
            }
            hypotheses.indexed[place].stuck = true;
            hypotheses.indexed[place].waited = waited;
        }
        // Rule 5, as the count states it (`luminus_count`, `paths.rs`).
        let ends = check.checker.rules.counting().binding_ends(local);
        if stuck_on(check.asking, place, ends)? == Some(true) {
            let found = Hypothesis {
                position: position as u32,
                order: next(),
                entered,
                value,
                type_,
            };
            check.asking.logs.hypotheses.never_built.push(found);
        }
        let mut work = vec![(
            value,
            check.checker.rules.local_type(local),
            Vec::new(),
            Vec::new(),
            held,
            false,
        )];
        while let Some((value, type_, inside, path, held, hidden)) = work.pop() {
            let sides = check.checker.rules.converting().equal_sides(type_);
            if let Some([_, left, right]) = stuck_on(check.asking, place, sides)?.flatten() {
                let found = Hypothesis {
                    position: position as u32,
                    order: next(),
                    entered,
                    value,
                    type_,
                };
                let (left, right) = (side_of(check, left)?, side_of(check, right)?);
                let by_side = &mut check.asking.logs.hypotheses.by_side;
                by_side.entry(left).or_default().push(found);
                if right != left {
                    by_side.entry(right).or_default().push(found);
                }
            }
            // A token inside a constructor the module may not write is no
            // token of the search (`language/tokens.md`, Opening), and the
            // mark of a cell in the frame is taken by its end alone.
            if !hidden
                && held == luminus_rules::Held::Tracked
                && let read = check
                    .checker
                    .rules
                    .converting()
                    .weak_head(type_)?
                    .as_it_stands()
                && !matches!(
                    check.checker.rules.converting().known_head_of(read),
                    Some(luminus_rules::terms::Known::Frame)
                )
                && let Some(head) = crate::token_requests::token_head(check, type_)?
            {
                let address = crate::token_requests::address_of(check, type_)?;
                let root = crate::addresses::key(check, &head, address)?;
                let found = Token {
                    position: position as u32,
                    entered,
                    head,
                    local,
                    path: path.clone(),
                    type_,
                };
                // An access under the heads of its part and its content.
                let mut terms = Vec::new();
                if let Some([_, _, content, part]) = check.typing().access_parts(type_)? {
                    // A content is kept by the value it holds, which is what
                    // a hole reads, read as it stands: filling the index
                    // decides no part (`luminus_checker_state`, `kept.rs`).
                    let content = crate::heads::content_value(
                        check,
                        crate::shapes::Stands::AsItStands,
                        content,
                    )?
                    .flatten()
                    .unwrap_or(content);
                    for (term, spoken) in [(part, Spoken::Part), (content, Spoken::Content)] {
                        let side = match side_of(check, term)? {
                            Side::Other if waits_on_a_part(check, term)? => Side::PartOfAHead,
                            side @ (Side::Variable(_)
                            | Side::Member(..)
                            | Side::PartOfAHead
                            | Side::Other) => side,
                        };
                        if side != Side::Other {
                            terms.push((side, spoken));
                        }
                    }
                }
                let hypotheses = &mut check.asking.logs.hypotheses;
                for (side, spoken) in terms {
                    hypotheses
                        .by_term
                        .entry(side)
                        .or_default()
                        .push((found.clone(), spoken));
                }
                hypotheses
                    .by_root
                    .entry(root)
                    .or_default()
                    .push(found.clone());
                hypotheses
                    .by_token_head
                    .entry(found.head.clone())
                    .or_default()
                    .push(found);
            }
            // An equation of addresses links a local to the root it is
            // defined under.
            if let Some(link) = address_link(check, type_)? {
                let linked = Linked {
                    position: position as u32,
                    entered,
                    link,
                };
                let hypotheses = &mut check.asking.logs.hypotheses;
                hypotheses
                    .defined_by
                    .entry(link.defined)
                    .or_default()
                    .push(linked);
                hypotheses
                    .defined_under
                    .entry(link.root)
                    .or_default()
                    .push(linked);
            }
            let found = check.checker.rules.converting().found_in_scope(type_);
            if stuck_on(check.asking, place, found)? == Some(true)
                || crate::unify::answers(check, type_, false)?
            {
                let head = head_of(check, type_)?;
                let found = Hypothesis {
                    position: position as u32,
                    order: next(),
                    entered,
                    value,
                    type_,
                };
                check
                    .asking
                    .logs
                    .hypotheses
                    .by_head
                    .entry(head)
                    .or_default()
                    .push(found);
                // A function type to a proposition that is a judgment, as
                // `NoSize` is, is a fact of that judgment too.
                if head.is_none()
                    && let read = result_head(check, type_)
                    && let Some(result) = stuck_on(check.asking, place, read)?.flatten()
                {
                    check
                        .asking
                        .logs
                        .hypotheses
                        .by_result_head
                        .entry(result)
                        .or_default()
                        .push(found);
                }
                // A record stated of values is a hypothesis, and so is
                // each of its fields.
                let class = check.checker.rules.converting().class_of(type_);
                if !matches!(stuck_on(check.asking, place, class)?, Some(class) if !class.proposition)
                {
                    continue;
                }
            } else if let read = result_head(check, type_)
                && let Some(head) = stuck_on(check.asking, place, read)?.flatten()
            {
                let found = Hypothesis {
                    position: position as u32,
                    order: next(),
                    entered,
                    value,
                    type_,
                };
                check
                    .asking
                    .logs
                    .hypotheses
                    .by_result_head
                    .entry(head)
                    .or_default()
                    .push(found);
                continue;
            } else if crate::unify::answers(check, type_, true)? {
                // A function type to a goal form whose head is no former,
                // as `Solid(T)` to `Filled(value)`: kept with no head.
                let found = Hypothesis {
                    position: position as u32,
                    order: next(),
                    entered,
                    value,
                    type_,
                };
                check
                    .asking
                    .logs
                    .hypotheses
                    .by_head
                    .entry(None)
                    .or_default()
                    .push(found);
                continue;
            }
            let fields = luminus_checker_report::printer::field_signs(check.checker, type_);
            let Some((fields, signs)) = stuck_on(check.asking, place, fields)?.flatten() else {
                continue;
            };
            let head = head_of(check, type_)?;
            if head.is_some() && inside.contains(&head) {
                continue;
            }
            let mut inside: Vec<Option<(usize, u32)>> = inside;
            inside.push(head);
            let hidden = hidden || private_constructor(check, type_)?;
            let Some(mut telescope) = fields.telescope else {
                continue;
            };
            for field in 0..fields.count {
                let mark = signs.get(field).and_then(|sign| sign.mark);
                let field_type = check.checker.rules.converting().parameter(&telescope)?;
                let field_value = check.typing().field_of(value, field as u32)?;
                crate::unify::give_fitted(check, &mut telescope, field_value)?;
                let mut deeper = path.clone();
                deeper.push(field as u32);
                let field_held = check
                    .checker
                    .rules
                    .converting()
                    .held(mark, field_type, held);
                let field_held = stuck_on(check.asking, place, field_held)?
                    .unwrap_or(luminus_rules::Held::Ghost);
                work.push((
                    field_value,
                    field_type,
                    inside.clone(),
                    deeper,
                    field_held,
                    hidden,
                ));
            }
        }
        let read = luminus_checker_state::kept::Stamp::read_since(check.checker, start);
        check.asking.logs.hypotheses.read(place, read);
    }
    Ok(())
}

/// The link an equation of two addresses makes (`addresses.rs`); none
/// for any other type.
// tidy(as_it_stands): an equation of two addresses, read as it stands as the call it reads is
// (`shapes::Stands::AsItStands`)
fn address_link(
    check: &mut Asking<'_, '_>,
    type_: Value,
) -> Stopping<Option<crate::addresses::Link>> {
    // Read as it stands, as the call below is.
    let read = check
        .checker
        .rules
        .converting()
        .weak_head(type_)?
        .as_it_stands();
    if !matches!(
        check.checker.rules.converting().known_head_of(read),
        Some(Known::Equal { .. })
    ) {
        return Ok(None);
    }
    let Some((_, Some(arguments))) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(None);
    };
    if arguments.count() != 3 {
        return Ok(None);
    }
    let of = check.checker.rules.converting().argument_at(arguments, 0)?;
    if !crate::addresses::is_address_type(check, of)? {
        return Ok(None);
    }
    let left = check.checker.rules.converting().argument_at(arguments, 1)?;
    let right = check.checker.rules.converting().argument_at(arguments, 2)?;
    crate::addresses::link(check, left, right)
}

/// The links in scope where the walk stands that define a local, or that
/// define a local under a root. O(those links).
pub(crate) fn defined_by(
    check: &mut Asking<'_, '_>,
    local: luminus_rules::Local,
) -> Stopping<Vec<crate::addresses::Link>> {
    enter_scope(check)?;
    let hypotheses = &check.asking.logs.hypotheses;
    Ok(live_links(hypotheses, hypotheses.defined_by.get(&local)))
}

pub(crate) fn defined_under(
    check: &mut Asking<'_, '_>,
    root: luminus_rules::Local,
) -> Stopping<Vec<crate::addresses::Link>> {
    enter_scope(check)?;
    let hypotheses = &check.asking.logs.hypotheses;
    Ok(live_links(hypotheses, hypotheses.defined_under.get(&root)))
}

/// The links of a list that still stand in scope, innermost first.
fn live_links(hypotheses: &Hypotheses, links: Option<&Vec<Linked>>) -> Vec<crate::addresses::Link> {
    let mut found: Vec<&Linked> = links
        .map(|links| {
            links
                .iter()
                .filter(|linked| standing(&hypotheses.indexed, linked.position, linked.entered))
                .collect()
        })
        .unwrap_or_default();
    found.sort_by_key(|linked| std::cmp::Reverse(linked.position));
    found.into_iter().map(|linked| linked.link).collect()
}

/// The tokens in scope where the walk stands kept under any of `roots`,
/// and those kept under no root, whose address starts from a part of a
/// loop's head and so may be at any address (`addresses::Root::PartOfAHead`):
/// whoever reads them compares each address. Innermost first. O(the
/// tokens of those roots).
pub fn tokens_at(
    check: &mut Asking<'_, '_>,
    roots: &[crate::addresses::Root],
) -> Stopping<Vec<Token>> {
    enter_scope(check)?;
    let indexed = &check.asking.logs.hypotheses.indexed;
    let waiting = crate::addresses::Root::PartOfAHead;
    let mut found: Vec<Token> = roots
        .iter()
        .filter(|&root| *root != waiting)
        .chain(std::iter::once(&waiting))
        .filter_map(|root| check.asking.logs.hypotheses.by_root.get(root))
        .flatten()
        .filter(|token| standing(indexed, token.position, token.entered))
        .cloned()
        .collect();
    found.sort_by_key(|token| std::cmp::Reverse(token.position));
    Ok(found)
}

/// Which term of an access a key of `by_term` is the head of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spoken {
    Part,
    Content,
}

/// The accesses in scope where the walk stands whose part or content may
/// be `term`: those kept under its head, and those whose part or content
/// is a part of a loop's head not decided, innermost first, each with
/// which of the two; the caller compares. None for a term with no head.
/// O(the accesses of that head and of the parts not decided).
pub fn accesses_holding(check: &mut Asking<'_, '_>, term: Value) -> Stopping<Vec<(Token, Spoken)>> {
    let side = side_of(check, term)?;
    if side == Side::Other {
        return Ok(Vec::new());
    }
    enter_scope(check)?;
    let indexed = &check.asking.logs.hypotheses.indexed;
    let mut found: Vec<(Token, Spoken)> = [side, Side::PartOfAHead]
        .iter()
        .filter_map(|key| check.asking.logs.hypotheses.by_term.get(key))
        .flatten()
        .filter(|(token, _)| standing(indexed, token.position, token.entered))
        .cloned()
        .collect();
    found.sort_by_key(|(token, _)| std::cmp::Reverse(token.position));
    Ok(found)
}

/// Whether a term is a part of a loop's head not decided, as it stands:
/// an access whose part or content it is is kept under `Side::PartOfAHead`.
fn waits_on_a_part(check: &mut Asking<'_, '_>, term: Value) -> Stopping<bool> {
    Ok(check
        .checker
        .rules
        .converting()
        .waits_on(term)?
        .is_some_and(|unknown| crate::heads::waiting_part(check.asking, unknown)))
}

/// The tokens in scope where the walk stands whose type has the head
/// `head`, innermost first. O(the tokens of that head).
pub fn tokens_here(
    check: &mut Asking<'_, '_>,
    head: &crate::token_requests::Head,
) -> Stopping<Vec<Token>> {
    enter_scope(check)?;
    let indexed = &check.asking.logs.hypotheses.indexed;
    let mut found: Vec<Token> = check
        .asking
        .logs
        .hypotheses
        .by_token_head
        .get(head)
        .map(|tokens| {
            tokens
                .iter()
                .filter(|token| standing(indexed, token.position, token.entered))
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    found.sort_by_key(|token| std::cmp::Reverse(token.position));
    Ok(found)
}

/// The innermost binder in scope where the walk stands whose type no
/// constructor of which can be built, with its type. O(those binders).
pub fn never_built_here(check: &mut Asking<'_, '_>) -> Stopping<Option<(Value, Value)>> {
    enter_scope(check)?;
    let hypotheses = &check.asking.logs.hypotheses;
    Ok(hypotheses
        .never_built
        .iter()
        .filter(|found| standing(&hypotheses.indexed, found.position, found.entered))
        .max_by_key(|found| found.position)
        .map(|found| (found.value, found.type_)))
}

/// The facts in scope where the walk stands whose type has the head
/// `head`, innermost first: each value and type. O(the facts of that
/// head).
pub fn facts_here(check: &mut Asking<'_, '_>, head: (usize, u32)) -> Stopping<Vec<(Value, Value)>> {
    enter_scope(check)?;
    let indexed = &check.asking.logs.hypotheses.indexed;
    let mut found: Vec<&Hypothesis> = check
        .asking
        .logs
        .hypotheses
        .by_head
        .get(&Some(head))
        .map(|facts| {
            facts
                .iter()
                .filter(|fact| standing(indexed, fact.position, fact.entered))
                .collect()
        })
        .unwrap_or_default();
    found.sort_by_key(|fact| std::cmp::Reverse((fact.position, fact.order)));
    Ok(found
        .into_iter()
        .map(|fact| (fact.value, fact.type_))
        .collect())
}

/// The locals of the scope where the walk stands that hold a token no use
/// on the path to here spent, each once with its place in the scope,
/// innermost last: what a join point, a label or a loop is handed, since
/// the search may take any of them inside it (`luminus_checker_tokens`).
/// They are the locals of what is held (`live_held`), the one reading of
/// what a path holds, which a meeting reads too: a name a statement gave
/// the field of a record that a use by the path spent is spent with it.
/// A local with a value is read through the locals its value names. O(the
/// tokens in scope).
pub fn live_tokens(check: &mut Asking<'_, '_>) -> Stopping<Vec<(usize, luminus_rules::Local)>> {
    let mut live: Vec<(usize, luminus_rules::Local)> = Vec::new();
    for (position, held) in live_held(check)? {
        if live.last().is_some_and(|&(_, last)| last == held.local)
            || check
                .checker
                .rules
                .converting()
                .local_value(held.local)
                .is_some()
        {
            continue;
        }
        live.push((position, held.local));
    }
    Ok(live)
}

/// Every token of the scope where the walk stands that no use on the path
/// to here spent, each a local or a field at any depth of one, with its
/// place in the scope, in the order of the scope: what a path leaves
/// where paths meet (`luminus_checker`, `meetings.rs`). O(the tokens of the scope).
pub fn live_held(
    check: &mut Asking<'_, '_>,
) -> Stopping<Vec<(usize, crate::token_requests::Held)>> {
    live_held_of(check, |_, _, _| Ok(true))
}

/// As `live_held`, of the tokens `kept` keeps, by their place in the
/// scope and their type: the path is asked of those alone, as each
/// answer it gives may be rested on. O(the tokens of the scope, and
/// `kept` of each).
pub fn live_held_of(
    check: &mut Asking<'_, '_>,
    mut kept: impl FnMut(&mut Asking<'_, '_>, usize, Value) -> Stopping<bool>,
) -> Stopping<Vec<(usize, crate::token_requests::Held)>> {
    enter_scope(check)?;
    let indexed = &check.asking.logs.hypotheses.indexed;
    let mut found: Vec<Token> = check
        .asking
        .logs
        .hypotheses
        .by_token_head
        .values()
        .flatten()
        .filter(|token| standing(indexed, token.position, token.entered))
        .cloned()
        .collect();
    found.sort_by_key(|token| (token.position, token.path.clone()));
    let mut live = Vec::new();
    let mut by_path = Vec::new();
    for token in found {
        let origin = check.checker.scope.origin_of(token.local);
        let innermost = check
            .checker
            .scope
            .standing_for(origin)
            .is_none_or(|(_, standing)| standing == token.local);
        if !innermost || !kept(check, token.position as usize, token.type_)? {
            continue;
        }
        // A field of a record a statement opened is the name the
        // statement gave it, used by that name or by the path.
        if let Some(field) = named_field(check, token.local, &token.path)? {
            if luminus_checker_state::path_index::spent_through_field(
                check.checker,
                token.local,
                &token.path,
            )?
            .is_some()
            {
                by_path.push(field);
            }
            continue;
        }
        if read_through_names(check.checker, token.local, &token.path) {
            continue;
        }
        if spent_whole(check.checker, token.local, &token.path)?.is_some() {
            continue;
        }
        live.push((
            token.position as usize,
            crate::token_requests::Held {
                local: token.local,
                path: token.path,
                type_: token.type_,
            },
        ));
    }
    live.retain(|(_, held)| !(held.path.is_empty() && by_path.contains(&held.local)));
    Ok(live)
}

/// Where the path to here used a token: a use of it, of a whole above
/// it, or of a part below it held once, as the count reads a use
/// (`luminus_checker_state`, `path_index.rs`, `spent_for_choice`): the
/// search's split of its candidates into live and spent rests on it, so
/// the count keeps the answer for its replay to check; or a statement that
/// opened the local at that path into names, which hold its fields.
/// No field of the type is walked: where no use spends the path, none
/// spends a field under it, since a use under the field is under the
/// path, so the answer reads the uses alone, and a record that holds
/// itself costs no more than another. O(the uses of the local).
pub fn spent_whole(
    check: &mut Checker<'_>,
    local: luminus_rules::Local,
    path: &[u32],
) -> Stopping<Option<Option<luminus_names::names::Place>>> {
    if let Some(place) = luminus_checker_state::path_index::spent_for_choice(check, local, path)? {
        return Ok(Some(luminus_names::names::Place::of_spot(place)));
    }
    // A record a statement opened into names holds its fields there.
    if luminus_checker_state::path_index::opened_into_names(check, local, path) == Some(path.len())
    {
        return Ok(Some(None));
    }
    Ok(None)
}

/// Whether the token at `path` of `local` is under a record a statement
/// opened into names, the local or a part of it: it is read
/// through those names, so the field is no token of its own, and the
/// field and its name are not two tokens. O(the uses of the local).
pub fn read_through_names(
    check: &mut Checker<'_>,
    local: luminus_rules::Local,
    path: &[u32],
) -> bool {
    luminus_checker_state::path_index::opened_into_names(check, local, path)
        .is_some_and(|opened| opened < path.len())
}

/// The name a statement gave the field at `path` of a record it opened:
/// the variable the record is defined to hold there, as a statement that
/// opens a variable defines it (`luminus_rules`, `open_statement`). None
/// for any other path. O(the path).
// tidy(as_it_stands): the variable a statement that opens a record defines a field to hold, as it
// wrote it: a field that is no local, an unknown among them, names none
pub fn named_field(
    check: &mut Asking<'_, '_>,
    local: luminus_rules::Local,
    path: &[u32],
) -> Stopping<Option<luminus_rules::Local>> {
    if path.is_empty() {
        return Ok(None);
    }
    let Some(mut value) = check.checker.rules.converting().local_value(local) else {
        return Ok(None);
    };
    for &field in path {
        value = check.typing().field_of(value, field)?;
    }
    Ok(check
        .checker
        .rules
        .converting()
        .force(value)?
        .as_it_stands()
        .local()
        .filter(|&field| field != local))
}

/// Whether a type is a `type` of another module that does not export a
/// constructor of it: the search opens and builds no value of it.
pub fn private_constructor(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<bool> {
    let Some((mentioned, _)) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(false);
    };
    let hidden = check
        .checker
        .members
        .constructors(mentioned.block, mentioned.member)
        .is_some_and(|constructors| constructors.iter().any(|constructor| !constructor.public));
    Ok(hidden && check.checker.members.home(mentioned.block).is_some())
}

/// The head a side of an equation is kept under: a variable, the member
/// at the head of a call or a constructor, or none for any other value.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Side {
    Variable(luminus_rules::Local),
    Member(usize, u32),
    /// A part of a loop's head not decided: it may become any term, so
    /// every lookup reads it and compares (`accesses_holding`).
    PartOfAHead,
    Other,
}

/// The head a value is kept under as a side of an equation, as it stands.
// tidy(decides shape): unification: the head a side of an equation is kept under, as it stands
// tidy(decides roles_called): the head a side of an equation is kept under, whatever member it is
fn side_of(check: &mut Asking<'_, '_>, value: Value) -> Stopping<Side> {
    Ok(match check.typing().shape(value)?.0 {
        Shape::Local(local) => Side::Variable(local),
        Shape::Rigid(mentioned, _) | Shape::Constructed(mentioned, _) => Side::Member(
            luminus_checker_state::checker::address(mentioned.block).unwrap_or(0),
            mentioned.member.index() as u32,
        ),
        Shape::Neutral(neutral) => {
            match luminus_checker_state::roles::called(&check.checker.rules, neutral) {
                Some((block, member, _)) => Side::Member(
                    luminus_checker_state::checker::address(block).unwrap_or(0),
                    member.index() as u32,
                ),
                None => Side::Other,
            }
        }
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Tuple(_)
        | Shape::Unknown { .. }
        | Shape::Literal(_) => Side::Other,
    })
}

/// The equations in scope that may have a side that is `one` or `other`,
/// each proof and type, innermost first: those kept under the head of
/// either, and those whose side has no head. O(those equations).
pub fn equations_of_sides(
    check: &mut Asking<'_, '_>,
    (one, other): (Value, Value),
) -> Stopping<Vec<(Value, Value)>> {
    enter_scope(check)?;
    let mut keys = vec![side_of(check, one)?, side_of(check, other)?, Side::Other];
    keys.dedup();
    let mut found: Vec<Hypothesis> = Vec::new();
    let indexed = &check.asking.logs.hypotheses.indexed;
    for key in keys {
        if let Some(kept) = check.asking.logs.hypotheses.by_side.get(&key) {
            found.extend(
                kept.iter()
                    .filter(|equation| standing(indexed, equation.position, equation.entered))
                    .filter(|equation| {
                        !found.iter().any(|seen| {
                            seen.position == equation.position && seen.value == equation.value
                        })
                    })
                    .copied()
                    .collect::<Vec<_>>(),
            );
        }
    }
    found.sort_by_key(|equation| std::cmp::Reverse(equation.position));
    Ok(found
        .into_iter()
        .map(|equation| (equation.value, equation.type_))
        .collect())
}

/// The hypotheses in scope that may answer a type, innermost first: each
/// value and type. Those of the head of the type, and those with no
/// former at their head, which may compute to any. The cost is that of
/// `Hypotheses`.
pub fn candidates(
    check: &mut Asking<'_, '_>,
    own: &Own,
    type_: Value,
) -> Stopping<Vec<(Value, Value)>> {
    enter_hypotheses(check, own)?;
    let head = head_of(check, type_)?;
    let mut candidates: Vec<Hypothesis> = Vec::new();
    for key in [head, None] {
        let indexed = std::mem::take(&mut check.asking.logs.hypotheses.indexed);
        if let Some(kept) = check.asking.logs.hypotheses.by_head.get_mut(&key) {
            kept.retain(|found| standing(&indexed, found.position, found.entered));
            candidates.extend(kept.iter().copied());
        }
        check.asking.logs.hypotheses.indexed = indexed;
        if head.is_none() {
            break;
        }
    }
    candidates.sort_by_key(|found| std::cmp::Reverse(found.position));
    Ok(candidates
        .into_iter()
        .map(|found| (found.value, found.type_))
        .collect())
}

/// The head of the result of a function type, where that result is
/// looked for in scope and has a former at its head; none for any other
/// type. O(the binders).
fn result_head(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<(usize, u32)>> {
    if check
        .checker
        .rules
        .converting()
        .settled_head(type_)?
        .function_type()
        .is_none()
    {
        return Ok(None);
    }
    let mut telescope = check.checker.rules.converting().telescope(type_)?;
    while telescope.given() < telescope.count() {
        check.checker.rules.converting().bind(&mut telescope)?;
    }
    let result = check.checker.rules.converting().result(&telescope)?;
    if check
        .checker
        .rules
        .converting()
        .found_in_scope(result)
        .refused_as_none()?
        != Some(true)
    {
        return Ok(None);
    }
    head_of(check, result)
}

/// A fact of the scope: its value and its type. Whether it is over
/// parameters is read off its type by the walk that reads it
/// (`luminus_conversion`, `judgment.rs`, `fact_answering`).
pub type Fact = (Value, Value);

/// The facts in scope whose type has the head `head`, or is a function
/// type whose result has it, innermost first: each value and type.
/// O(the facts of that head).
pub fn facts_of_head(
    check: &mut Asking<'_, '_>,
    own: &Own,
    head: (usize, u32),
) -> Stopping<Vec<Fact>> {
    enter_hypotheses(check, own)?;
    let indexed = &check.asking.logs.hypotheses.indexed;
    let stands = |found: &Hypothesis| standing(indexed, found.position, found.entered);
    let plain = check.asking.logs.hypotheses.by_head.get(&Some(head));
    let over = check.asking.logs.hypotheses.by_result_head.get(&head);
    let mut found: Vec<&Hypothesis> = plain
        .into_iter()
        .chain(over)
        .flatten()
        .filter(|fact| stands(fact))
        .collect();
    found.sort_by_key(|fact| std::cmp::Reverse(fact.position));
    Ok(found
        .into_iter()
        .map(|fact| (fact.value, fact.type_))
        .collect())
}

/// Every hypothesis in scope, outermost first: its value and its type.
/// O(the hypotheses in scope), beside entering those not entered yet.
// tidy(decides hypotheses_in_scope): its definition
pub fn hypotheses_in_scope(check: &mut Asking<'_, '_>, own: &Own) -> Stopping<Vec<(Value, Value)>> {
    enter_hypotheses(check, own)?;
    let indexed = &check.asking.logs.hypotheses.indexed;
    let mut all: Vec<Hypothesis> = check
        .asking
        .logs
        .hypotheses
        .by_head
        .values()
        .flatten()
        .filter(|found| standing(indexed, found.position, found.entered))
        .copied()
        .collect();
    all.sort_by_key(|found| (found.position, found.order));
    Ok(all
        .into_iter()
        .map(|found| (found.value, found.type_))
        .collect())
}

/// What a comparison owed comes to where it is asked at last. Its wait is
/// no `Stop::Waits`: a comparison that still waits stays owed, the rules'
/// row its keeper, and its reader goes on to the next.
// tidy(keeps_wait): a comparison asked at last that still waits stays owed: the rules' row is its
// keeper
pub enum AtLast {
    /// Conversion found it equal, and the rules discharged it.
    Discharged,
    /// It still waits, on this unknown where one is named.
    Waits(Option<Unknown>),
    Apart,
}

/// Holds no value of the region: it may leave an attempt given up.
// tidy(decides leaves_for): `AtLast`, what a comparison asked at last answered: no value
impl luminus_checker_state::checker::Leaves for AtLast {}

/// Asks a comparison owed at last (`Check::at_last`), where it was asked:
/// two calls of one definition that wait are compared by their
/// arguments, and the pairs are gone on from so too. The rules ask it
/// whole and then the pairs again, and discharge it where it is equal.
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
// tidy(waits stop_waits): a comparison asked at last that still waits stays owed, the rules' row
// its keeper
pub fn owed_at_last(check: &mut Asking<'_, '_>, owed: Owed) -> Result<AtLast, Wrong> {
    luminus_rules::Typing::at_last(check, |check| {
        let asked = check.typing().owed_asked(owed);
        let answered = asked.and_then(|fitted| answered_question(check, fitted));
        if let Err(refusal) = answered
            && let Stop::Waits(on) = Stop::from(refusal)
        {
            return Ok(AtLast::Waits(Some(on)));
        }
        match answered {
            Ok(((), still)) => Ok(match still.first() {
                Some(&(_, on)) => AtLast::Waits(on),
                None => AtLast::Discharged,
            }),
            Err(refusal @ (Refusal::Differs(..) | Refusal::Wrong(_))) if refusal.is_mismatch() => {
                Ok(AtLast::Apart)
            }
            Err(Refusal::Wrong(Wrong::Level) | Refusal::Differs(Wrong::Level, _)) => {
                Ok(AtLast::Apart)
            }
            Err(refusal) => Err(match Stop::from(refusal) {
                Stop::Refusal(refused) => refused.wrong(),
                Stop::Waits(_) | Stop::Reported => Wrong::malformed(),
            }),
        }
    })
}

/// LUS2002 for an unknown nothing fixed, where it was made, as the end of
/// the definition says it (`finished`): where paths meet, a request that
/// still waits on it is answered by nothing more that comes. Where a part
/// of the statement failed, it may rest on that part, and is not said
/// (`a_part_failed`).
pub fn cannot_infer(check: &mut Checker<'_>, unknown: Unknown) -> Stop {
    if luminus_checker_state::unknowns::a_part_failed(
        check,
        luminus_checker_state::unknowns::Asked::WherePathsMeet,
    ) {
        return Stop::Reported;
    }
    let Some(entry) = luminus_checker_state::checker::unknowns(check)
        .get(unknown)
        .cloned()
    else {
        return Wrong::malformed().into();
    };
    let message = open_message(&entry.role);
    check.error_found_by(
        Code::CannotInfer,
        open_section(&entry.role),
        entry.place,
        message,
    )
}

/// That the walk stands where an unknown was made (`in_own_scope`). A
/// stage that reads the hypotheses or the locals of a scope to decide an
/// unknown takes one, so it reads that unknown's scope and no other.
pub struct Own {
    unknown: Unknown,
}

impl Own {
    /// The unknown whose scope the walk stands in.
    pub fn unknown(&self) -> Unknown {
        self.unknown
    }
}

/// Runs a stage that decides an unknown where it was made, its `Standing`.
/// Its statement ends in another scope: one that a branch, a body or a
/// loop closed since left, or one with names bound in front of the
/// statement after the unknown was made. A name of those is none of its
/// scope, and a value found through it may read what the unknown cannot
/// stand on: the result of a loop, bound in front of the statement the
/// loop is the value of, taken as the proof of a hole inside the loop's
/// own body is a call of the loop that does not go down. It runs under
/// the refinement the unknown was made under, which the rules put in
/// force (`Check::in_scope_of`). The only maker of an `Own`. O(the
/// binders between the two scopes), none where the walk stands there
/// already.
pub fn in_own_scope<'s, L: crate::view::HoldsAsking<'s>, T>(
    check: &mut L,
    unknown: Unknown,
    stage: impl FnOnce(&mut L, &Own) -> T,
) -> Result<T, Wrong> {
    let own = Own { unknown };
    let standing = luminus_checker_state::checker::standing_of(check.checker(), unknown);
    let environment = check.checker().rules.writer().environment_now();
    let run = &check.asking();
    let here = run.checker.scope.standing(environment);
    if here.scope == standing.scope
        && here.environment == standing.environment
        && run.checker.scope.selves_at(here.surrounding)
            == run.checker.scope.selves_at(standing.surrounding)
    {
        // The writer stands there already: the rules put the unknown's
        // refinement in force, and the parts in work are its own.
        return luminus_rules::Typing::in_scope_of(check, unknown, |check| stage(check, &own));
    }
    luminus_checker_state::checker::where_entry_stands(
        check,
        (unknown, luminus_checker_state::checker::Parts::Apart),
        |check| stage(check, &own),
    )
}

/// Whether a request left to the search is the search's to answer, read
/// from its type: a token's, a fact, or one whose class is not known yet.
/// One whose type turned out to hold no token, as `instance: A.Instance`
/// once `A` is fixed, is a binder left out as any other: a comparison
/// solves it and a value stage fills it. O(the class of the type).
// tidy(decides answered_by_search): the one reader, declared
// tidy(waits stop_waits): a binder whose class waits is the search's, which waits for it
// (`language/tokens.md`, Where the search runs)
pub fn answered_by_search(
    check: &mut Asking<'_, '_>,
    mark: Option<Class>,
    type_: Value,
) -> Stopping<bool> {
    // A class not known yet is the search's, which waits for it.
    Ok(
        match check
            .checker
            .rules
            .converting()
            .held(mark, type_, Held::Linear)
            .decided()
        {
            Ok(Ok(Held::Tracked)) | Err(Stop::Waits(_)) => true,
            Ok(_) => crate::unify::is_fact(check, type_)?,
            Err(stop) => return Err(stop),
        },
    )
}

/// The rule of a hole at a type a rule asked, and what the unknown
/// stands for: its role, and where it is blamed.
pub fn unknown_at(
    check: &mut Asking<'_, '_>,
    expected: Expected,
    at: impl Where,
    role: Purpose,
) -> Stopping<(Unknown, Typed)> {
    let (unknown, typed) = check.typing().hole(expected)?;
    noted(check.checker, unknown, at, role);
    Ok((unknown, typed))
}

/// As `unknown_at`, for what the source leaves to the checker: a `_` it
/// wrote, or a binder a call leaves out. The rules refuse it where the
/// program asks a value (`Typing::found_value`); the checker proposes
/// what fills it, and says nothing of where it stands.
pub fn found_at(
    check: &mut Asking<'_, '_>,
    expected: Expected,
    at: impl Where,
    (role, found): (Purpose, luminus_rules::FoundFor),
) -> Stopping<(Unknown, Typed)> {
    let (unknown, typed) = check.typing().found_value(expected, found)?;
    noted(check.checker, unknown, at, role);
    Ok((unknown, typed))
}

/// Notes what an unknown is for and where it was made.
fn noted(check: &mut Checker<'_>, unknown: Unknown, at: impl Where, role: Purpose) {
    let computed = check.rules.count_kept().position_here().computed();
    let place = at.place(&check.here);
    let entry = luminus_checker_state::checker::unknowns(check).entry_mut(unknown);
    (entry.role, entry.place, entry.computed) = (role, place, computed);
}

/// Whether the head of a type has a decider, read a step at a time as a
/// goal is: a goal form. Where `opens`, a function type is opened and its
/// result read, as the driver reads a goal: what LUS2053 asks of a binder
/// left out. Where not, a function type is none: a hypothesis of the
/// scope whose type is a goal form is one, and a fact of function type is
/// kept by the head of its result (`unify.rs`, `Hypotheses`). O(the steps
/// of the head).
pub fn answers(check: &mut Asking<'_, '_>, type_: Value, opens: bool) -> Stopping<bool> {
    let decided = check.checker.members.decided();
    let read = check.read_goal_head(
        type_,
        &mut |check, function| {
            if !opens {
                return Ok::<_, Stop>(None);
            }
            let mut telescope = check.checker.rules.converting().telescope(function)?;
            while telescope.given() < telescope.count() {
                check.checker.rules.converting().bind(&mut telescope)?;
            }
            Ok(Some(check.checker.rules.converting().result(&telescope)?))
        },
        &mut |check, head| role_at(check, head, decided),
    )?;
    Ok(matches!(read, GoalHead::Stopped(..)))
}

/// The role of `roles` a head a goal is read to plays: a member, or a
/// call of a definition, that plays it. O(the roles).
// tidy(decides shape): the stop of `goal_head`, which waited on an unknown before
pub fn role_at(
    check: &mut Asking<'_, '_>,
    head: Value,
    roles: &[luminus_names::role_table::Role],
) -> Stopping<Option<luminus_names::role_table::Role>> {
    let mentioned = match check.typing().shape(head)?.0 {
        Shape::Rigid(mentioned, _) | Shape::Constructed(mentioned, _) => mentioned,
        Shape::Neutral(neutral) => match check.typing().neutral(neutral).head.definition() {
            Some(mentioned) => mentioned,
            None => return Ok(None),
        },
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Tuple(_)
        | Shape::Local(_)
        | Shape::Unknown { .. }
        | Shape::Literal(_) => return Ok(None),
    };
    Ok(roles.iter().copied().find(|&role| {
        luminus_checker_state::roles::plays(check.checker, mentioned.block, mentioned.member, role)
    }))
}

/// Whether a type is a fact the search answers: a fact of the kernel
/// (`Check::is_fact`) whose head no decider answers, as the judgments
/// `Objective` and `Splits` are answered (`luminus_checker_search`, `deciders.rs`).
pub fn is_fact(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<bool> {
    Ok(check.checker.rules.converting().is_fact(type_)?
        && !crate::unify::answers(check, type_, false)?)
}
