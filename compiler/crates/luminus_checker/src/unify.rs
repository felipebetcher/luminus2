//! Unification: going on from what conversion left blocked, the
//! comparisons that wait, and the end of a definition.
//!
//! Conversion answers equal, apart, or blocked on the pairs it could not
//! decide, and solves nothing (`luminus_rules`, `undecided.rs`). A rule
//! that waits (`went_on`), a question of the rules that left a
//! comparison blocked (`Fitted`, `answered_question`), a conversion the
//! checker asks (`converted`), and a cast with the pairs blocked
//! beside where two types differ (`casts.rs`) go on from the pairs here,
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
//! unknowns of scopes. Solving costs the size of the solution and nothing
//! in the scope. Anything else waits on the unknown.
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
//! a view where the type asked names a number (`some.rs`, `viewed`).
//!
//! A comparison owed is kept in a list threaded from the unknown it
//! waits on, with the walks that wait on it (`walk.rs`); the rules
//! tell the unknowns it gave a value (`Check::take_given`), and each
//! one's list moves to a queue before the queue is read
//! (`unknowns::told`), which the driver empties after each comparison it
//! asks. O(1) to wait and to wake; a comparison is asked
//! again once for each unknown it waited on. This is the list of goals of
//! an attributed variable (Holzbaur, "Metastructures vs. attributed
//! variables in the context of extensible unification", 1992): what a
//! solution wakes is what waited on it, with no scan of what sleeps.
//!
//! When a definition ends, each comparison still owed is asked once
//! more with two calls of one definition compared by their arguments
//! (`language/syntax.md`, Unification), under a checkpoint; one the
//! rules do not discharge is given up, with every unknown it solved.
//! What waits after that is "cannot infer" for the oldest unknown left;
//! a comparison owed past it is asked once more where the block ends,
//! by the rules (`Check::block_ends`).
//!
//! **The end of a statement** fills what the statement left open by one
//! list of stages, run by one driver (`stages`): the search for a token
//! (`tokens/`), the value of a type that has one, the table of instances
//! (`operators.rs`), a hypothesis in scope, the deciders of goals
//! (`deciders.rs`), and the default. The same driver runs the list where
//! binders close before their statement ends, where an unknown a stage
//! waited on is solved, and where the definition ends; what differs is
//! which stages take which unknown and when the deciders are asked. A
//! later phase gives its answer at its stage, and adds no other pass.
//!
//! **A default** is put in last, after every other stage of every
//! unknown of its statement, as Rust's fallbacks run after every
//! obligation it can select, since a default given early fixes what the
//! statement would fix otherwise. It is the equation of its binder with
//! the default read at the call, as Lean's `optParam` is the default
//! instantiated at the earlier arguments. Lean's term may hold a
//! metavariable under a delayed assignment; ours holds no unknown under a
//! substitution that is no renaming, so where the default reads such an
//! unknown (a binder of an earlier field that the end of the definition
//! fixes) the equation waits on it as any comparison, woken by its
//! solution, as Agda wakes a constraint blocked on a metavariable. One
//! comparison a call, asked again once for each unknown it waited on.
//!
//! **Where a stage stands.** Each unknown holds where it was made
//! (`Standing`), and a stage that reads the hypotheses or the locals of a
//! scope to decide one takes an `Own`, which only `in_own_scope` makes,
//! standing there: so no stage decides an unknown from another scope. A
//! walk kept to be taken up and a call of a join point with a fuel stand
//! where their unknown was made. A token is searched for where its call
//! ends, and the stage of the search answers one that waited there.
//!
//! **The decisions of proofs.** First the hypothesis in scope: a fact is
//! the search's (`tokens/facts.rs`); an unknown whose type is a
//! proposition, or a `type` of class `ghost` stated of values
//! (`Check::found_in_scope`), or a goal
//! whose head has a decider (`deciders::answers`), takes the
//! innermost variable in scope, or field at any depth of a record or of a
//! tuple in scope, whose type converts with it. Those whose type still
//! holds an unknown when the other stages of the statement are done are
//! answered together, by the hypotheses that unify with each, innermost
//! first, the next tried where a later one is left with no answer
//! (`propositions_with_unknowns`). The hypotheses of the
//! scope are kept by the head of their type and entered when one is first
//! asked for, so a question costs the hypotheses of one former
//! (`Hypotheses`). Then the decider of the goal's head, through one
//! driver (`deciders.rs`). A type
//! written under binders that close before their statement ends, and the
//! value of a block, are answered while their scope stands. The signature
//! of a function written with its body, compared first with the type
//! expected of the function, and the written type of a binding, are each
//! ended so before what they type is read (`functions.rs`, `Before`).
//! A proposition a call leaves out whose type holds no unknown is
//! answered where it stands, by a hypothesis or a decider, before the
//! tokens of its statement (`answered_where_it_stands`, `call.rs`,
//! `left_out`): one that no stage answers there is left for the end of
//! its statement, which says why, so a part that marks its holes after
//! its call (`literals.rs`, `fit_holes`) still says its own error.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::terms::Read as _;
use luminus_rules::terms::{Class, Known, Unknown};
use luminus_rules::{
    Blocked, Conversion, EliminationShape, Environment, Fitted, GoesOn, HeadShape, Held, Next,
    Refusal, Shape, Undecided, Value, Waiting as KernelWaiting, Wrong,
};
use luminus_syntax::Expression;

use crate::deciders::{Decision, When};
use crate::elaboration::{Elab, Elaborator, Stop, blame};
use crate::names::{At, Place};
use crate::unknowns::{Purpose, Waiting, Waits};
use crate::walk::take_up_chosen;
use luminus_rules::{Escape, Owed, Renaming};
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
pub(crate) fn undecided(check: &mut Elaborator<'_>, blocked: Blocked) -> Result<Conversion, Wrong> {
    let mut pending = check.blocked_pairs(blocked);
    let mut waiting: Vec<Undecided> = Vec::new();
    let mut invertible = Vec::new();
    loop {
        // New pairs are asked after those before them, in the same loop.
        let mut at = 0;
        while let Some(&pair) = pending.get(at) {
            at += 1;
            if check.writer().solution(pair.on()).is_some() {
                match check.asked_again(&pair)? {
                    Conversion::Equal => {}
                    Conversion::Blocked(more) => pending.extend(check.blocked_pairs(more)),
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
                Solving::Waits(on) => waiting.push(check.waiting_on(pair, on)),
                Solving::Inverts => {
                    invertible.push((unknown, flexible, other));
                    waiting.push(pair);
                }
            }
        }
        pending.clear();
        let (again, still): (Vec<_>, Vec<_>) = waiting
            .into_iter()
            .partition(|pair| check.writer().solution(pair.on()).is_some());
        (pending, waiting) = (again, still);
        if pending.is_empty() && !inverted_any(check, &mut invertible)? {
            break;
        }
    }
    Ok(check.of_pairs(waiting))
}

/// The unknown a comparison waits on once its pairs were gone on from
/// (`undecided`): that of the first pair still blocked, or that the
/// rules found where the search left none.
fn waits_on(check: &Elaborator<'_>, answer: Conversion, owed: Owed) -> Option<Unknown> {
    match answer {
        Conversion::Blocked(blocked) => check.first_waits_on(blocked),
        _ => None,
    }
    .or(owed.waits_on())
}

/// A rule that is a value goes on from a step that waits (`luminus_rules`,
/// `call.rs`): the pairs are solved from (`undecided`), the rules ask
/// them again and go on, and a comparison they owe is kept to be asked
/// again where the walk stands.
pub(crate) fn went_on<'s, S: GoesOn>(
    check: &mut Elaborator<'s>,
    waiting: KernelWaiting<S>,
) -> Elab<S::Step> {
    Ok(answered(check, waiting)??)
}

/// What the rule that waited answers once its pairs were gone on from
/// (`went_on`), its refusal as it is, for a driver that says one as the
/// source names it.
pub(crate) fn answered<'s, S: GoesOn>(
    check: &mut Elaborator<'s>,
    waiting: KernelWaiting<S>,
) -> Result<Result<S::Step, Refusal>, Wrong> {
    let answer = undecided(check, waiting.blocked())?;
    Ok(match waiting.answered(check) {
        Ok((step, owed)) => {
            if let Some(owed) = owed {
                let on = waits_on(check, answer, owed);
                owed_waits(check, owed, on);
            }
            Ok(step)
        }
        Err(refusal) => Err(refusal),
    })
}

/// The step after one that compared: given, or gone on to from a wait
/// (`went_on`).
pub(crate) fn next<'s, S: GoesOn>(check: &mut Elaborator<'s>, next: Next<S>) -> Elab<S::Step> {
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
    check: &mut Elaborator<'_>,
    fitted: Fitted<T>,
) -> Result<(T, Vec<OwedOn>), Refusal> {
    let answers = solved_from(check, &fitted)?;
    let (answer, owed) = fitted.answered(check)?;
    let owed = owed
        .into_iter()
        .zip(answers)
        .filter_map(|(owed, answer)| Some((owed?, answer)))
        .map(|(owed, answer)| (owed, waits_on(check, answer, owed)))
        .collect();
    Ok((answer, owed))
}

/// What the search makes of the pairs of each comparison a question
/// left blocked (`undecided`), in their order.
fn solved_from<T>(
    check: &mut Elaborator<'_>,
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
fn answered_kept<T>(check: &mut Elaborator<'_>, fitted: Fitted<T>) -> Result<T, Refusal> {
    let (answer, owed) = answered_question(check, fitted)?;
    for (owed, on) in owed {
        owed_waits(check, owed, on);
    }
    Ok(answer)
}

/// The answer of a question once the pairs it left blocked are solved
/// from, where every comparison is equal: one still blocked refuses on
/// what it waits on (`Fitted::settled`).
fn settled_question<T>(check: &mut Elaborator<'_>, fitted: Fitted<T>) -> Result<T, Refusal> {
    solved_from(check, &fitted)?;
    fitted.settled(check)
}

/// What a question of the rules answers once what it left blocked is
/// gone on from (`answered_question`), a comparison that still waits
/// kept to be asked again, and a refusal blamed at a place as a fit
/// there is (`fits`).
pub(crate) fn fitted_at<T>(check: &mut Elaborator<'_>, fitted: Fitted<T>, at: At) -> Elab<T> {
    match answered_kept(check, fitted) {
        Ok(answer) => Ok(answer),
        Err(Refusal::Differs(wrong, differ)) if Refusal::Wrong(wrong).is_mismatch() => {
            Err(crate::printer::mismatch(
                check,
                differ.found,
                differ.expected,
                "theory.md#conversion-and-equality",
                at,
            ))
        }
        Err(refusal) => Err(blame(check, Stop::Refusal(refusal), at)),
    }
}

/// Whether a type found fits the type expected (`Check::fits`), what the
/// comparison left blocked solved from and not kept: where it still
/// waits, the refusal says on what.
///
/// # Errors
///
/// `Mismatch`, `Level`, and the unknown a comparison still waits on.
pub(crate) fn fit(
    check: &mut Elaborator<'_>,
    found: Value,
    expected: Value,
) -> Result<(), Refusal> {
    let fitted = fitted(check, found, expected)?;
    settled_question(check, fitted)
}

/// Whether two values convert, by conversion alone and what it leaves
/// blocked solved from: an answer still blocked waits on its pairs.
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
pub(crate) fn converted(
    check: &mut Elaborator<'_>,
    left: Value,
    right: Value,
) -> Result<Conversion, Wrong> {
    match check.conversion_asked(left, right)? {
        Conversion::Blocked(blocked) => undecided(check, blocked),
        answer => Ok(answer),
    }
}

/// `converted` at last (`Check::at_last`): two calls of one definition
/// that wait are one where their arguments are, and the pairs are gone on
/// from so too.
///
/// # Errors
///
/// As `converted`.
pub(crate) fn converted_at_last(
    check: &mut Elaborator<'_>,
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
pub(crate) fn applied(
    check: &mut Elaborator<'_>,
    callee: luminus_rules::Callee,
    values: &[Value],
) -> Result<(Value, Value), Refusal> {
    let fitted = check.applied(callee, values)?;
    answered_kept(check, fitted)
}

/// A tuple at its tuple type over values (`Check::tuple_at`), as
/// `applied`.
///
/// # Errors
///
/// As `Check::tuple_at`.
pub(crate) fn tuple_at(
    check: &mut Elaborator<'_>,
    tuple_type: Value,
    fields: &[Value],
) -> Result<Value, Refusal> {
    let fitted = check.tuple_at(tuple_type, fields)?;
    answered_kept(check, fitted)
}

/// The next binder of a telescope given a value fitted to it
/// (`Check::give_fitted`), as `applied`.
///
/// # Errors
///
/// As `Check::give_fitted`.
pub(crate) fn give_fitted(
    check: &mut Elaborator<'_>,
    telescope: &mut luminus_rules::Telescope,
    value: Value,
) -> Result<(), Refusal> {
    let fitted = check.give_fitted(telescope, value)?;
    answered_kept(check, fitted)
}

/// The constructors of the `type` a value is of, given fields
/// (`Check::constructor_fields`), as `applied`.
///
/// # Errors
///
/// As `Check::constructor_fields`.
pub(crate) fn constructor_fields(
    check: &mut Elaborator<'_>,
    of: Value,
    number: usize,
    fields: &[Value],
) -> Result<Option<luminus_rules::ConstructorAt>, Refusal> {
    let fitted = check.constructor_fields(of, number, fields)?;
    answered_kept(check, fitted)
}

/// A value written back as the part a rule asked for at a type
/// (`Check::written_back`), as `applied`.
///
/// # Errors
///
/// As `Check::written_back`.
pub(crate) fn written_back(
    check: &mut Elaborator<'_>,
    value: Value,
    expected: luminus_rules::Expected,
) -> Result<luminus_rules::Typed, Refusal> {
    let fitted = check.written_back(value, expected)?;
    answered_kept(check, fitted)
}

/// What solving a pair headed by an unknown comes to.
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
    check: &mut Elaborator<'_>,
    unknown: Unknown,
    flexible: Value,
    other: Value,
) -> Result<Solving, Wrong> {
    let found = solved_with(check, unknown, flexible, other)?;
    if !matches!(found, Solving::Waits(on) if on == unknown) {
        return Ok(found);
    }
    let opened = check.weak_head(other)?;
    if opened == other {
        return Ok(found);
    }
    solved_with(check, unknown, flexible, opened)
}

/// Inverts the first of the `match`es on unknowns met that inverts:
/// whether one did. Those tried are dropped.
fn inverted_any(
    check: &mut Elaborator<'_>,
    invertible: &mut Vec<(Unknown, Value, Value)>,
) -> Result<bool, Wrong> {
    for (unknown, flexible, other) in std::mem::take(invertible) {
        match inverted(check, unknown, flexible, other) {
            Ok(true) => return Ok(true),
            Ok(false) | Err(Stop::Reported | Stop::Refusal(Refusal::Stuck(_))) => {}
            Err(Stop::Refusal(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _))) => {
                return Err(wrong);
            }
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
fn under_number(
    check: &mut Elaborator<'_>,
    pair: &Undecided,
) -> Result<Option<(Unknown, Value, Value)>, Wrong> {
    let Some((block, member)) = check.elaboration.role(crate::roles::Role::NaturalOf) else {
        return Ok(None);
    };
    let block = block.clone();
    let (left, right) = pair.sides();
    for (number, other) in [(left, right), (right, left)] {
        // A call of a member with no body at an unknown is a head
        // nothing opens, at those arguments.
        let number = check.weak_head(number)?;
        let (head, arguments) = match check.shape(number)?.0 {
            Shape::Neutral(neutral) => match check.neutral(neutral) {
                luminus_rules::NeutralShape {
                    head: luminus_rules::HeadShape::Member(head),
                    of: None,
                    elimination: Some(luminus_rules::EliminationShape::Apply(arguments)),
                } => (head, arguments),
                _ => continue,
            },
            _ => continue,
        };
        let (Shape::Rigid(of, None), _) = check.shape(head)? else {
            continue;
        };
        if of.member != member
            || !of
                .block
                .is_some_and(|of| std::sync::Arc::ptr_eq(of, &block))
        {
            continue;
        }
        let word = check.argument_at(arguments, arguments.count() - 1)?;
        let (Shape::Unknown { unknown, .. }, _) = check.shape(word)? else {
            continue;
        };
        let Some(words) = check.closed_natural(other)? else {
            continue;
        };
        let Ok(Some(type_)) = check.type_of_value(word) else {
            continue;
        };
        let Ok(expected) = check.as_type(type_) else {
            continue;
        };
        let made = luminus_rules::Typing::part_apart(check, move |check| {
            Ok::<_, Stop>(check.number(luminus_rules::Fresh::NEW, expected, false, &words)?)
        });
        let Ok(literal) = made else {
            continue;
        };
        let value = check.value(&literal)?;
        check.given_up(literal);
        return Ok(Some((unknown, word, value)));
    }
    Ok(None)
}

/// Solves `unknown` with `other`, or says why it waits.
fn solved_with(
    check: &mut Elaborator<'_>,
    unknown: Unknown,
    flexible: Value,
    other: Value,
) -> Result<Solving, Wrong> {
    // One unknown read in two environments that hold the same values for
    // its scope is one value, whatever it is solved to.
    if let (Shape::Unknown { environment, .. }, _) = check.shape(flexible)?
        && let (
            Shape::Unknown {
                unknown: found,
                environment: read_in,
            },
            _,
        ) = check.shape(other)?
        && found == unknown
    {
        let depth = check.writer().unknown_depth(unknown);
        let same = read_in == environment
            || check
                .differing(environment, read_in, depth)
                .is_some_and(|differ| differ.is_empty());
        return Ok(if same {
            Solving::Solved
        } else {
            Solving::Waits(unknown)
        });
    }
    let entry = crate::elaboration::unknowns(check).entry(unknown).clone();
    // A token is found by the search alone, and the value of a binding
    // decided late by the end of the block.
    let searched = match &entry.role {
        Purpose::Late => true,
        Purpose::Token { mark, .. } => {
            let (mark, type_) = (*mark, check.entry_type(unknown).ok_or(Wrong::Malformed)?);
            answered_by_search(check, mark, type_).map_err(|stop| match stop {
                Stop::Refusal(Refusal::Wrong(wrong)) => wrong,
                _ => Wrong::Malformed,
            })?
        }
        _ => false,
    };
    if searched {
        return Ok(Solving::Waits(unknown));
    }
    let made_under = entry.refined;
    let home = check.entry_environment(unknown).ok_or(Wrong::Malformed)?;
    // A branch entered since the unknown was made does not solve it with
    // a variable the branch learned the value of.
    if made_under != check.refinement() {
        match check.holds_refined(other, made_under) {
            Ok(false) => {}
            Ok(true) => return Ok(Solving::Waits(unknown)),
            Err(Refusal::Stuck(on)) => return Ok(Solving::Waits(on)),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
        }
    }
    let (Shape::Unknown { environment, .. }, flexible) = check.shape(flexible)? else {
        // The unknown applied to distinct variables out of its scope is
        // the function of them (Miller's pattern rule).
        if let Some(spine) = spine(check, unknown, flexible, home)?
            && let Some(type_) = check.entry_type(unknown)
        {
            // Of two unknowns the one of the deeper scope is solved, to
            // the function applied, before the function is pruned to what
            // the deeper one could be: a callee's binder left out, met
            // with a part of a loop's head (`heads.rs`).
            if let (
                Shape::Unknown {
                    unknown: found,
                    environment: read_in,
                },
                _,
            ) = check.shape(other)?
                && found != unknown
                && Some(read_in) == check.entry_environment(found)
                && check.scope_within(unknown, found)
                && check.solve_to(found, flexible, None)?.is_ok()
            {
                return Ok(Solving::Solved);
            }
            // A part of a loop's head that waits is solved to what holds
            // no unknown made after it: the decision reads it whole
            // (`heads.rs`), and a pair it is not solved by waits.
            let restricts = match crate::heads::waiting_part(check, unknown) {
                true => luminus_rules::Restricts::Nothing,
                false => luminus_rules::Restricts::Deeper,
            };
            return Ok(
                match check.solve_to_spine(unknown, type_, &spine, other, restricts)? {
                    Ok(()) => Solving::Solved,
                    Err(Escape::Waits(on)) => Solving::Waits(on),
                    Err(_) => Solving::Waits(unknown),
                },
            );
        }
        // What eliminates the unknown computes once it is solved. A
        // `match` on it may be inverted (`inverted`).
        if let (Shape::Neutral(neutral), _) = check.shape(flexible)? {
            let shape = check.neutral(neutral);
            if let (HeadShape::Unknown { unknown: met, .. }, Some(EliminationShape::Match(_)), None) =
                (shape.head, shape.elimination, shape.of)
                && met == unknown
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
        return Ok(match check.solve_to(unknown, other, Some(renaming))? {
            Ok(()) => Solving::Solved,
            Err(Escape::Waits(on)) => Solving::Waits(on),
            Err(_) => Solving::Waits(unknown),
        });
    }
    let (shape, other) = check.shape(other)?;
    let other_unknown = match shape {
        Shape::Unknown {
            unknown: found,
            environment: read_in,
        } => (Some(read_in) == check.entry_environment(found)).then_some(found),
        _ => None,
    };
    match check.solve_to(unknown, other, None)? {
        Ok(()) => Ok(Solving::Solved),
        Err(Escape::Wrong(wrong)) => Err(wrong),
        Err(Escape::Waits(on)) => Ok(Solving::Waits(on)),
        Err(Escape::OutOfScope | Escape::Occurs) => {
            // Of two unknowns the one of the deeper scope is solved.
            if let Some(found) = other_unknown
                && check.solve_to(found, flexible, None)?.is_ok()
            {
                return Ok(Solving::Solved);
            }
            Ok(Solving::Waits(unknown))
        }
    }
}

/// The variables an unknown is applied to, where it is read in its own
/// environment and each argument is a variable with no value, out of the
/// unknown's scope and met once: the spine of Miller's pattern. None for
/// any other value. O(the arguments, each looked for among those before
/// it).
fn spine(
    check: &mut Elaborator<'_>,
    unknown: Unknown,
    flexible: Value,
    home: Environment,
) -> Result<Option<Vec<luminus_rules::Local>>, Wrong> {
    let (Shape::Neutral(mut at), _) = check.shape(flexible)? else {
        return Ok(None);
    };
    let mut layers = Vec::new();
    loop {
        let shape = check.neutral(at);
        let Some(EliminationShape::Apply(arguments)) = shape.elimination else {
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
            let argument = check.argument_at(arguments, position)?;
            let Value::Local(local) = check.force(argument)? else {
                return Ok(None);
            };
            let of_scope = check.local_level(local, Some(unknown)).is_some();
            if of_scope || check.local_value(local).is_some() || spine.contains(&local) {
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
fn inverse(
    check: &mut Elaborator<'_>,
    unknown: Unknown,
    home: Environment,
    read: Environment,
) -> Result<Option<Renaming>, Wrong> {
    let depth = check.writer().unknown_depth(unknown);
    let Some(differ) = check.differing(home, read, depth) else {
        return Ok(None);
    };
    let mut renaming = Renaming {
        read: Some(read),
        ..Renaming::default()
    };
    for slot in differ {
        let Value::Local(local) = check.force(slot.read)? else {
            return Ok(None);
        };
        let of_scope = check.local_level(local, Some(unknown)).is_some();
        if of_scope || renaming.naming.iter().any(|(met, _)| *met == local) {
            return Ok(None);
        }
        renaming.naming.push((local, slot.level));
        if let Value::Local(hidden) = check.force(slot.home)? {
            renaming.hidden.push(hidden);
        }
    }
    Ok(Some(renaming))
}

/// Asks that a type found fit the type expected at a place: refused where
/// they differ, kept where the rules owe it (`luminus_rules`, `owed.rs`).
/// Then asks again every comparison that an unknown solved since has
/// woken.
pub(crate) fn fits(check: &mut Elaborator<'_>, found: Value, expected: Value, at: At) -> Elab<()> {
    let place = check.elaboration.place(at);
    compare(check, found, expected, place)?;
    drain(check)
}

/// Compares a type found with the type expected, blamed at `place`:
/// refused where they differ, kept where the rules owe it.
fn compare(check: &mut Elaborator<'_>, found: Value, expected: Value, place: Place) -> Elab<()> {
    let fitted = fitted(check, found, expected);
    match fitted.and_then(|fitted| answered_question(check, fitted)) {
        Ok(((), owed)) => {
            for (owed, on) in owed {
                owed_waits_at(check, owed, on, place);
            }
            Ok(())
        }
        Err(refusal) => Err(compare_refused(check, refusal, (found, expected), place)),
    }
}

/// Compares a type found with the type expected where no place is
/// blamed: what the rules owe is kept, and a refusal goes back to the
/// walk, which blames it.
pub(crate) fn fits_or_waits(
    check: &mut Elaborator<'_>,
    found: Value,
    expected: Value,
) -> Result<(), Refusal> {
    let fitted = fitted(check, found, expected)?;
    answered_kept(check, fitted)
}

/// The rules' fit of a type found to the type expected (`Check::fits`):
/// the one place it is asked, whose answer every asker here goes on from
/// (`answered_question`, `settled_question`).
fn fitted(
    check: &mut Elaborator<'_>,
    found: Value,
    expected: Value,
) -> Result<Fitted<()>, Refusal> {
    check.fits(found, expected)
}

/// Keeps a comparison the rules owe, where the walk stands, to ask it
/// again once the unknown it waits on is solved; at once where it waits
/// on none.
fn owed_waits(check: &mut Elaborator<'_>, owed: Owed, on: Option<Unknown>) {
    let run = &check.elaboration;
    let place = run.place(run.standing_at);
    owed_waits_at(check, owed, on, place);
}

/// `owed_waits`, blamed at `place` where it is refused.
fn owed_waits_at(check: &mut Elaborator<'_>, owed: Owed, on: Option<Unknown>, place: Place) {
    let step = Waiting::new(Waits::Owed(owed), place);
    let unknowns = crate::elaboration::unknowns(check);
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
fn owed_compared(check: &mut Elaborator<'_>, owed: Owed, place: Place, kept: u32) -> Elab<()> {
    let comparison = owed.comparison();
    let asked = check.owed_asked(owed);
    match asked.and_then(|fitted| answered_question(check, fitted)) {
        Ok(((), still)) => {
            let unknowns = crate::elaboration::unknowns(check);
            match still.first() {
                Some(&(_, Some(on))) => unknowns.wait(on, kept),
                // Owed on nothing the search can name: asked again where
                // the definition ends.
                Some(&(_, None)) => {}
                None => {
                    unknowns.settle(kept);
                }
            }
            Ok(())
        }
        Err(refusal) => {
            let sides = (comparison.found(), comparison.expected());
            Err(compare_refused(check, refusal, sides, place))
        }
    }
}

/// A comparison refused at a place: a mismatch says both types.
fn compare_refused(
    check: &mut Elaborator<'_>,
    refusal: Refusal,
    (found, expected): (Value, Value),
    place: Place,
) -> Stop {
    match refusal.is_mismatch() {
        true => crate::printer::mismatch(
            check,
            found,
            expected,
            "theory.md#conversion-and-equality",
            place.at,
        ),
        false => blame(check, Stop::Refusal(refusal), place.at),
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
    check: &mut Elaborator<'_>,
    unknown: Unknown,
    flexible: Value,
    other: Value,
) -> Elab<bool> {
    if check.writer().solution(unknown).is_some() {
        return Ok(false);
    }
    let Some(target) = crate::cases::constructor_head(check, other)? else {
        return Ok(false);
    };
    let Some(type_) = check.entry_type(unknown) else {
        return Ok(false);
    };
    let Some(count) = check.constructors_split(type_)? else {
        return Ok(false);
    };
    let mut heads = Vec::with_capacity(count);
    let mut chosen = None;
    for number in 0..count {
        // The head the constructor gives is read, and solving taken back.
        let tried = crate::elaboration::attempt(check, |check| {
            let head = solved_as(check, unknown, type_, number).and_then(|solved| match solved {
                true => crate::cases::constructor_head(check, flexible),
                false => Ok(None),
            });
            Ok(crate::elaboration::Tried::<(), _>::GivenUp(head))
        })?;
        let head = match tried {
            crate::elaboration::Tried::GivenUp(head) => head,
            crate::elaboration::Tried::Kept(()) => Ok(None),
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
    check: &mut Elaborator<'_>,
    unknown: Unknown,
    type_: Value,
    number: usize,
) -> Elab<bool> {
    let mut fields = Vec::new();
    let value = loop {
        let Some(at) = crate::unify::constructor_fields(check, type_, number, &fields)? else {
            return Ok(false);
        };
        if let Some(value) = at.value {
            break value;
        }
        let Some(&field_type) = at.fields.get(fields.len()) else {
            return Ok(false);
        };
        let (_, typed) = check.hole_of(field_type)?;
        fields.push(check.value(&typed)?);
    };
    Ok(check.solve_to(unknown, value, None)?.is_ok())
}

/// Takes up what was woken, until nothing is: a comparison is asked
/// again, and a walk goes on (`walk.rs`).
pub(crate) fn drain(check: &mut Elaborator<'_>) -> Elab<()> {
    drain_since(check, 0)
}

/// Takes up what was woken since `mark` (`Unknowns::woken_so_far`), and
/// what that wakes: what was woken before is left to whoever is taking
/// it up, a loop further out, so a step taken up comes after the one that
/// woke it and never after one that only stood beside it. A walk taken
/// up drains all that is woken once it is done (the mark goes back to
/// the first woken), so from the first one on, the loop reads from the
/// first woken: one loop, and no level of the stack for each walk taken
/// up. Where the run holds what is woken to the end of the statement,
/// nothing is taken up here: a step that cannot wait takes up what it
/// woke through `part_ends`, held or not, so this is private.
/// O(the steps taken up) beside what each costs.
fn drain_since(check: &mut Elaborator<'_>, mark: usize) -> Elab<()> {
    let woken = check.limits().tuning.woken;
    if crate::elaboration::unknowns(check).holds_woken(woken) {
        return Ok(());
    }
    let mut mark = mark;
    while let Some(kept) = crate::unknowns::next_ready(check, mark, woken) {
        let waiting = crate::elaboration::step(check, kept);
        match waiting.what {
            Waits::Done => {}
            Waits::Owed(owed) => {
                let place = waiting.place;
                luminus_rules::Typing::where_asked(check, &owed.comparison(), |check| {
                    owed_compared(check, owed, place, kept)
                })??;
            }
            Waits::Kind(ref question) => {
                let (question, place) = (question.clone(), waiting.place);
                crate::elaboration::unknowns(check).settle(kept);
                let asked = check.kind_asked(question);
                asked.map_err(|refusal| blame(check, Stop::Refusal(refusal), place.at))?;
            }
            // A walk taken up may solve what wakes the next, which is
            // taken up after it, before anything woken earlier.
            Waits::Walk(_) => {
                check.nested(|check| crate::walk::take_up_woken(check, kept))?;
                mark = 0;
            }
            Waits::Stages { unknown, ended } => {
                crate::elaboration::unknowns(check).settle(kept);
                let ending = match ended {
                    true => Ending::Taken,
                    false => Ending::Woken,
                };
                check.nested(|check| stages(check, Over::One(unknown.index()), ending))?;
            }
        }
    }
    Ok(())
}

/// Ends a statement: what woke is asked again, and then the stages are
/// run over the unknowns the statement made that are still open
/// (`stages`). Then a walk the statement left waiting that can choose
/// for itself does: a tuple whose type nothing gave makes its own.
///
/// A later statement never changes what a default gave, since it meets
/// the equation, and an unknown that no stage fills stays open for a
/// later statement to fix, until the definition ends. `since` is what
/// `Statement::begin` answered when the statement began. Each unknown
/// and each walk is looked at once, by the innermost statement around
/// it: O(those the statement made) for each stage, beside what each
/// solution wakes.
pub(crate) fn settle_statement(check: &mut Elaborator<'_>, since: Since) -> Elab<()> {
    at_an_end(check, |check| settled_statement(check, since))
}

/// Runs `end` where a statement, a scope inside it or the definition
/// ends: what the run held to the end of the statement (`Woken`) is taken
/// up there, so what a statement ends with, as a signature before its
/// body, is whole before what it types is read, as Lean and Agda finish
/// a header before its body.
fn at_an_end<T>(
    check: &mut Elaborator<'_>,
    end: impl FnOnce(&mut Elaborator<'_>) -> Elab<T>,
) -> Elab<T> {
    let was = crate::elaboration::unknowns(check).ends();
    let ended = end(check);
    crate::elaboration::unknowns(check).ended(was);
    ended
}

/// A part ends where it meets its type (`expression.rs`, `checked`):
/// what its meeting woke since `mark` is taken up, held or not, as at
/// the end of a statement.
pub(crate) fn part_ends(check: &mut Elaborator<'_>, mark: usize) -> Elab<()> {
    at_an_end(check, |check| drain_since(check, mark))
}

/// `settle_statement`, where held wakes are taken up.
fn settled_statement(check: &mut Elaborator<'_>, since: Since) -> Elab<()> {
    drain(check)?;
    stages(check, Over::Unsettled(since.unknowns), Ending::Statement)?;
    propositions_with_unknowns(check, since.unknowns)?;
    let mut next = since.walks;
    let mut chose = false;
    while let Some(kept) = crate::elaboration::unknowns(check).unsettled_walk_at(next) {
        next += 1;
        if let Some(chosen) = crate::walk::chooses(check, kept)? {
            take_up_chosen(check, chosen)?;
            chose = true;
        }
    }
    // What a walk that chose for itself fixed, as the type of the
    // environment of a lambda, and what it made, are asked of the stages
    // again, where the statement stands (`environment.rs`).
    if chose {
        stages(check, Over::Unsettled(since.unknowns), Ending::Statement)?;
        propositions_with_unknowns(check, since.unknowns)?;
    }
    crate::elaboration::unknowns(check).unknowns_settled(since.unknowns);
    crate::elaboration::unknowns(check).walks_settled(since.walks);
    Ok(())
}

/// Where a statement began among the unknowns and the walks that no end
/// of a statement has looked at.
#[derive(Clone, Copy)]
pub(crate) struct Since {
    unknowns: usize,
    walks: usize,
}

impl Since {
    /// What a statement that begins now is to look at when it ends.
    pub(crate) fn begin(check: &mut Elaborator<'_>) -> Self {
        let (unknowns, walks) = crate::elaboration::unknowns(check).unsettled();
        Self { unknowns, walks }
    }

    /// Every unknown and every walk of the definition.
    const WHOLE: Self = Self {
        unknowns: 0,
        walks: 0,
    };
}

/// A stage of the list, in its order (`language/syntax.md`, What is left
/// out, Defaults):
///
/// 1. the search, for a token that waited where its call ended, which
///    only a token as it stands answers here (`tokens/`), or that waits
///    on what a request before it claimed, taken up where that is
///    written (`tokens/waiting.rs`); it comes before the stages that read
///    what a token fixes, as the content a read asks `Full` of;
/// 2. the value of its type, where the type has one;
/// 3. the table of instances, for a binder at a slot the table fills;
/// 4. a hypothesis in scope;
/// 5. the decisions of proofs (`deciders.rs`);
/// 6. its default, the equation of the binder with it, which waits as
///    any comparison where the default reads an unknown not written yet.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    Token,
    OneValue,
    Table,
    Hypothesis,
    Deciders,
    Default,
}

const STAGES: [Stage; 6] = [
    Stage::Token,
    Stage::OneValue,
    Stage::Table,
    Stage::Hypothesis,
    Stage::Deciders,
    Stage::Default,
];

/// Where the stages are run from. What differs between them is which
/// stages take which unknown (`takes`) and when the deciders are asked
/// (`when`), and nothing else.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ending {
    /// Binders close before their statement ends: what a hypothesis
    /// among them answers is found while they are in scope.
    Scope,
    /// A proposition is answered where it stands, before the tokens of
    /// its statement: a decider that fails or waits leaves it for the end
    /// of the statement, which says why, as the part that made it marks.
    Stands,
    /// A statement ends.
    Statement,
    /// What an unknown waited on is solved, inside the statement that
    /// made it.
    Woken,
    /// What an unknown waited on where its statement had ended is solved:
    /// its stages are taken up as at that end, but one that answers
    /// nothing is left for a later statement, as at any wake.
    Taken,
    /// The definition ends: nothing more will be solved.
    Definition,
}

impl Ending {
    fn when(self) -> When {
        match self {
            Ending::Definition => When::Last,
            Ending::Stands => When::Quietly,
            Ending::Scope | Ending::Statement | Ending::Woken | Ending::Taken => When::Statement,
        }
    }

    /// Whether the statement that made the unknowns had ended: a stage
    /// that waits from here is taken up as at that end.
    fn ended(self) -> bool {
        matches!(self, Ending::Statement | Ending::Taken | Ending::Definition)
    }
}

/// Whether a stage takes an unknown of a role where the stages run from
/// `ending`. A default is given only where a statement ends: given
/// before, it fixes what the statement would fix; and at the end of the
/// definition the binder has it, with an equation that may still wait,
/// so no other stage takes the binder then.
fn takes(ending: Ending, stage: Stage, role: &Purpose) -> bool {
    let defaulted = matches!(
        role,
        Purpose::Binder {
            default: Some(_),
            ..
        } | Purpose::Token {
            default: Some(_),
            ..
        }
    );
    let left_out = matches!(role, Purpose::Binder { .. } | Purpose::Hole { .. });
    match stage {
        Stage::Token => {
            matches!(ending, Ending::Statement | Ending::Taken)
                && matches!(role, Purpose::Token { .. })
        }
        // A token is answered by the search alone (`ValueOpen`).
        Stage::OneValue => !matches!(ending, Ending::Scope | Ending::Stands),
        Stage::Table | Stage::Hypothesis => {
            left_out && !(ending == Ending::Definition && defaulted)
        }
        Stage::Deciders => decides(role),
        Stage::Default => matches!(ending, Ending::Statement | Ending::Taken) && defaulted,
    }
}

/// What a stage did with an unknown.
enum Staged {
    Solved,
    /// It waits on that unknown: the stages are run again once it is
    /// solved.
    Waits(Unknown),
    /// It does not answer for it.
    NotMine,
}

impl From<bool> for Staged {
    fn from(solved: bool) -> Self {
        if solved {
            Staged::Solved
        } else {
            Staged::NotMine
        }
    }
}

/// An unknown still open, as its entry says where a stage is asked of it.
struct Open {
    unknown: Unknown,
    type_: Value,
    at: At,
    role: Purpose,
}

/// An open unknown whose type is no token's: what a stage that builds a
/// value or picks one may be handed (the value of a type of one value,
/// the table, a default). A token is found, and built only by the search,
/// where no candidate answers and its constructor is visible
/// (`language/tokens.md`, Building): a stage that built one would make it
/// from nothing beside one in scope, or past a private constructor, and
/// the rules, which know no visibility, would admit it. So such a stage
/// takes this type, which only `ValueOpen::of` makes, and it reads the
/// class of the unknown's type, not the role it was made with: the role
/// is fixed where the unknown is made, before its type may be known.
mod value_open {
    use super::{Elab, Elaborator, Held, Open, Purpose};

    #[derive(Clone, Copy)]
    pub(super) struct ValueOpen<'a>(&'a Open);

    impl<'a> ValueOpen<'a> {
        /// The unknown, where its type is no token's: none where the
        /// class of its type is `tracked`, nor where a request of the
        /// search waits on that class or asks a fact, which the search
        /// answers.
        pub(super) fn of(check: &mut Elaborator<'_>, open: &'a Open) -> Elab<Option<Self>> {
            let searched = match open.role {
                Purpose::Token { mark, .. } => super::answered_by_search(check, mark, open.type_)?,
                _ => matches!(
                    check.held(None, open.type_, Held::Linear),
                    Ok(Held::Tracked)
                ),
            };
            Ok((!searched).then_some(Self(open)))
        }
    }

    impl std::ops::Deref for ValueOpen<'_> {
        type Target = Open;

        fn deref(&self) -> &Open {
            self.0
        }
    }
}
use value_open::ValueOpen;

/// Whether a request left to the search is the search's to answer, read
/// from its type: a token's, a fact, or one whose class is not known yet.
/// One whose type turned out to hold no token, as `instance: A.Instance`
/// once `A` is fixed, is a binder left out as any other: a comparison
/// solves it and a value stage fills it. O(the class of the type).
fn answered_by_search(check: &mut Elaborator<'_>, mark: Option<Class>, type_: Value) -> Elab<bool> {
    Ok(match check.held(mark, type_, Held::Linear) {
        Ok(Held::Tracked) | Err(Refusal::Stuck(_)) => true,
        _ => crate::tokens::is_fact(check, type_)?,
    })
}

impl Open {
    /// The unknown at `index`, where it is open: none where it is solved,
    /// was given up, or is the kind of a function type, which no stage
    /// answers.
    fn at(check: &mut Elaborator<'_>, index: usize) -> Elab<Option<Self>> {
        let entry = crate::elaboration::unknowns(check).at(index).clone();
        if check.entry_given_up(entry.unknown)
            || matches!(entry.role, Purpose::Kind)
            || check.writer().solution(entry.unknown).is_some()
        {
            return Ok(None);
        }
        Ok(Some(Self {
            unknown: entry.unknown,
            type_: check.entry_type(entry.unknown).ok_or(Wrong::Malformed)?,
            at: entry.place.at,
            role: entry.role.clone(),
        }))
    }
}

/// What the stages are run over: the unknowns no end of a statement has
/// looked at, from a place of that list on; those made from an index on;
/// or one.
#[derive(Clone, Copy)]
enum Over {
    Unsettled(usize),
    Made(usize),
    One(usize),
}

impl Over {
    /// How many there are now.
    fn count(self, check: &mut Elaborator<'_>) -> usize {
        let unknowns = crate::elaboration::unknowns(check);
        match self {
            Over::Unsettled(from) => unknowns.unsettled().0.saturating_sub(from),
            Over::Made(from) => unknowns.len().saturating_sub(from),
            Over::One(_) => 1,
        }
    }

    /// The index of the `n`th, where it still stands.
    fn index(self, check: &mut Elaborator<'_>, n: usize) -> Option<usize> {
        let unknowns = crate::elaboration::unknowns(check);
        match self {
            Over::Unsettled(from) => unknowns.unsettled_at(from + n),
            Over::Made(from) => (from + n < unknowns.len()).then_some(from + n),
            Over::One(index) => (n == 0).then_some(index),
        }
    }
}

/// The one driver of the stages: each unknown of `over` that is open is
/// offered each stage of the list in order, until one answers for it or
/// keeps it waiting. Every unknown is offered a stage before any is
/// offered the next, so every default comes after every other stage of
/// the unknowns around it: a decider that reads an unknown a default
/// fixes waits and is woken by it, as Rust's fallbacks run only once no
/// obligation can be selected. An unknown a stage makes is offered the
/// list once those before it are through. A stage that waits is kept
/// here, on the unknown it waits on (`Waits::Stages`), and a wake runs
/// the list again for it. Where a statement ends, an unknown no stage
/// answered that the program needs a value of, or a token, is an error.
/// Time: the stages of each unknown, each once.
fn stages(check: &mut Elaborator<'_>, over: Over, ending: Ending) -> Elab<()> {
    let mut begin = 0;
    loop {
        let end = over.count(check);
        if begin >= end {
            return Ok(());
        }
        if matches!(ending, Ending::Statement | Ending::Definition) {
            for n in begin..end {
                if let Some(index) = over.index(check, n) {
                    held_hole(check, index)?;
                }
            }
        }
        let mut answered = vec![false; end - begin];
        for stage in STAGES {
            for n in begin..end {
                if answered[n - begin] {
                    continue;
                }
                let Some(index) = over.index(check, n) else {
                    continue;
                };
                let Some(open) = Open::at(check, index)? else {
                    continue;
                };
                if !takes(ending, stage, &open.role) {
                    continue;
                }
                match staged(check, stage, &open, ending)? {
                    Staged::Solved => {
                        answered[n - begin] = true;
                        drain(check)?;
                    }
                    Staged::Waits(on) => {
                        answered[n - begin] = true;
                        // One that waits on itself is asked again when
                        // the definition ends.
                        if on != open.unknown {
                            let place = check.elaboration.place(open.at);
                            crate::elaboration::unknowns(check).wait_new(
                                on,
                                Waiting::new(
                                    Waits::Stages {
                                        unknown: open.unknown,
                                        ended: ending.ended(),
                                    },
                                    place,
                                ),
                            );
                        }
                    }
                    Staged::NotMine => {}
                }
            }
        }
        if ending == Ending::Statement {
            for n in begin..end {
                if !answered[n - begin]
                    && let Some(index) = over.index(check, n)
                {
                    unanswered(check, index)?;
                }
            }
        }
        begin = end;
    }
}

/// That a stage is asked by the driver of stages: the table of
/// instances, a hypothesis and the deciders each take one, and `staged`
/// is its one maker, so no other place runs a stage of its own.
pub(crate) struct ByStages(());

/// A stage asked of an unknown that is open.
fn staged(check: &mut Elaborator<'_>, stage: Stage, open: &Open, ending: Ending) -> Elab<Staged> {
    let by = ByStages(());
    Ok(match stage {
        // A token of a type not known yet waits for it, and so does one
        // no token answers whose type holds an unknown: the environment
        // the statement's lambda closes may fix it (`environment.rs`).
        Stage::Token if matches!(open.role, Purpose::Token { mark, .. } if !answered_by_search(check, mark, open.type_)?) => {
            Staged::NotMine
        }
        Stage::Token if matches!(open.role, Purpose::Token { .. }) => {
            match check.waits_on(open.type_)? {
                Some(on) => Staged::Waits(on),
                None => match token(check, open, ending)? {
                    Staged::NotMine => match check.unknown_held(open.type_)? {
                        Some(on) if on != open.unknown => Staged::Waits(on),
                        _ => Staged::NotMine,
                    },
                    staged => staged,
                },
            }
        }
        Stage::Token => token(check, open, ending)?,
        Stage::OneValue => match ValueOpen::of(check, open)? {
            Some(open) => one_value(check, open)?.into(),
            None => Staged::NotMine,
        },
        Stage::Table => match ValueOpen::of(check, open)? {
            Some(open) => from_table(check, &by, open)?.into(),
            None => Staged::NotMine,
        },
        Stage::Hypothesis => in_own_scope(check, open.unknown, |check, own| {
            hypothesis(check, &by, own, open.type_, open.at)
        })
        .map_err(Stop::from)
        .and_then(|found| found)
        .map_err(|stop| blame(check, stop, open.at))?
        .into(),
        Stage::Deciders => {
            let when = ending.when();
            match in_own_scope(check, open.unknown, |check, own| {
                crate::deciders::decide(check, &by, own, open.type_, open.at, when)
            })?? {
                Decision::Solved => Staged::Solved,
                Decision::Waits(on) => Staged::Waits(on),
                Decision::Open => Staged::NotMine,
            }
        }
        Stage::Default => match ValueOpen::of(check, open)? {
            Some(open) => {
                default(check, open)?;
                Staged::Solved
            }
            None => Staged::NotMine,
        },
    })
}

/// LUS2021 for a `_` given to a binder whose mark says it runs, whatever
/// a stage would give it.
fn held_hole(check: &mut Elaborator<'_>, index: usize) -> Elab<()> {
    let entry = crate::elaboration::unknowns(check).at(index).clone();
    if let (
        false,
        Purpose::Hole {
            owed: Some((mark, type_)),
        },
    ) = (check.entry_given_up(entry.unknown), &entry.role)
    {
        let (unknown, at, mark, type_) = (entry.unknown, entry.place.at, *mark, *type_);
        if let Ok(Held::Free | Held::Linear) = check.held(mark, type_, Held::Linear) {
            return Err(hole_runs(check, unknown, at));
        }
    }
    Ok(())
}

/// What a statement says of an unknown it made that no stage answered:
/// a token the search did not find, or a value of the program left out.
fn unanswered(check: &mut Elaborator<'_>, index: usize) -> Elab<()> {
    let Some(open) = Open::at(check, index)? else {
        return Ok(());
    };
    let at = open.at;
    let (owed, code) = match open.role {
        Purpose::Token { name, .. } => {
            return Err(check.elaboration.error(
                Code::NotBuiltYet,
                at,
                Message::new("the compiler does not search for the token `{name}` yet ({section})")
                    .with("name", Named::Text(name.unwrap_or_default()))
                    .with(
                        "section",
                        Named::Text("tokens.md#the-search-for-tokens".to_owned()),
                    ),
            ));
        }
        Purpose::Binder {
            default: None,
            owed,
            ..
        } => (owed, Code::WrongNumberOfArguments),
        Purpose::Hole { owed } => (owed, Code::HoleInRuntimePosition),
        _ => return Ok(()),
    };
    if let Some((mark, type_)) = owed
        && let Ok(Held::Free | Held::Linear) = check.held(mark, type_, Held::Linear)
    {
        return Err(check.elaboration.error(
            code,
            at,
            Message::new("a value of the program is asked here: write it"),
        ));
    }
    Ok(())
}

/// The stage of the search: a token that waited where its call ended,
/// found where it stands, with no move (`tokens/`); or the unknown it
/// waits on, where a request that waits holds what answers it or the
/// deciders cannot compare its part yet (`tokens/waiting.rs`). Taken up
/// where what it waited on is solved, or where the definition ends, it
/// answers or waits on, and says nothing where nothing answers: a part
/// that waited on its type, as a lambda's environment, is answered by
/// that part (`environment.rs`), and what is left is said where the
/// definition ends.
fn token(check: &mut Elaborator<'_>, open: &Open, ending: Ending) -> Elab<Staged> {
    let Purpose::Token { later, .. } = &open.role else {
        return Ok(Staged::NotMine);
    };
    let (unknown, type_, at) = (open.unknown, open.type_, open.at);
    // The token is found, and used where its binder stood, in the scope
    // the unknown was made in, under the refinement it was made under.
    let found = in_own_scope(check, unknown, |check, _| {
        let crate::names::At::Node(node) = at else {
            return Ok::<_, crate::elaboration::Stop>(Staged::NotMine);
        };
        // The search reads the path to where the request stood.
        let stood = crate::tokens::index::stand_at(check, Some(later));
        // Taken up once what it waited on is solved, the search says
        // nothing where nothing answers: a part that waited on its type,
        // as a lambda's environment, answers it (`environment.rs`), and
        // what is left is said where the definition ends.
        let settled = match ending {
            Ending::Statement => crate::tokens::settled(check, node, type_),
            _ => crate::elaboration::attempt(check, |check| {
                Ok(match crate::tokens::settled(check, node, type_) {
                    Ok(Some(settled)) => crate::elaboration::Tried::Kept(settled),
                    Ok(None) | Err(_) => crate::elaboration::Tried::GivenUp(()),
                })
            })
            .map(|tried| match tried {
                crate::elaboration::Tried::Kept(settled) => Some(settled),
                crate::elaboration::Tried::GivenUp(()) => None,
            }),
        };
        crate::tokens::index::stand_back(check, stood);
        let Some(settled) = settled? else {
            // A tuple of tokens, as the type of an environment, is built
            // where the request stood, each field found as a binder left
            // out is, as the search of a call builds it, where its
            // statement ends.
            if ending != Ending::Statement || !crate::tokens::buildable(check, type_)? {
                return Ok(Staged::NotMine);
            }
            let expected = check.as_type(type_)?;
            let (built, _) = luminus_rules::Typing::resumed(check, later, (), |check, ()| {
                crate::statements::block_value(check, node, None, Some(expected))
            })?;
            let fitted = check.fill_unknown(unknown, built?)?;
            crate::unify::fitted_at(check, fitted, at)?;
            return Ok(Staged::Solved);
        };
        let (value, path) = match settled {
            crate::tokens::Settled::Token(local, path) => {
                let mut value = Value::Local(local);
                for &field in &path {
                    value = check.field_of(value, field)?;
                }
                (value, Some((local, path)))
            }
            crate::tokens::Settled::Fact(value) => (value, None),
            crate::tokens::Settled::Waits(on) => return Ok(Staged::Waits(on)),
            crate::tokens::Settled::Refuted => {
                return crate::deciders::contradicted(check, unknown, type_, at).map(Staged::from);
            }
        };
        let held = match check.type_of_waiting(value)? {
            Some(held) => held,
            None => match path {
                Some((local, _)) => check.local_type(local),
                None => return Err(luminus_rules::Wrong::Malformed.into()),
            },
        };
        let tried = crate::elaboration::attempt(check, |check| {
            Ok(
                match crate::unify::fit(check, held, type_).is_ok()
                    && check.solve_to(unknown, value, None)?.is_ok()
                {
                    true => crate::elaboration::Tried::Kept(()),
                    false => crate::elaboration::Tried::GivenUp(()),
                },
            )
        })?;
        if let crate::elaboration::Tried::GivenUp(()) = tried {
            return Ok(Staged::NotMine);
        }
        // A token is used where its binder stood; a fact is copied.
        let Some((local, path)) = path else {
            return Ok(Staged::Solved);
        };
        let (used, _) = luminus_rules::Typing::resumed(check, later, (), |check, ()| {
            let subjects: Vec<luminus_rules::Subject> =
                path.iter().map(|_| check.subject()).collect();
            let mut part = check.variable(luminus_rules::Fresh::NEW, local)?;
            for (field, subject) in path.into_iter().zip(subjects.into_iter().rev()) {
                part = check.projection(luminus_rules::Fresh::NEW, part, &subject, field)?;
            }
            Ok::<_, crate::elaboration::Stop>(part)
        })?;
        let _used = used?;
        Ok(Staged::Solved)
    });
    found
        .map_err(Stop::from)
        .and_then(|found| found)
        .map_err(|stop| blame(check, stop, at))
}

/// The stage of the one value of a type. The type is read under the
/// refinement the unknown was made under: a branch that learned `a` is
/// `.Zero` has ended by now, and `a <= b` has one value there alone.
fn one_value(check: &mut Elaborator<'_>, open: ValueOpen<'_>) -> Elab<bool> {
    let (only, solved) = luminus_rules::Typing::in_scope_of(check, open.unknown, |check| {
        let only = check.one_value(open.type_);
        let solved = match only {
            Ok(Some(only)) => check
                .solve_to(open.unknown, only, None)
                .map(|solved| solved.is_ok()),
            _ => Ok(false),
        };
        (only, solved)
    })
    .map_err(|wrong| blame(check, wrong.into(), open.at))?;
    match only {
        Ok(Some(_)) => Ok(solved?),
        Ok(None) | Err(Refusal::Stuck(_)) => Ok(false),
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
            Err(blame(check, wrong.into(), open.at))
        }
    }
}

/// The stage of the table of instances (`operators.rs`, `from_table`),
/// in the scope and under the refinement the unknown was made in, before
/// any hypothesis or decider.
fn from_table(check: &mut Elaborator<'_>, by: &ByStages, open: ValueOpen<'_>) -> Elab<bool> {
    let filled = in_own_scope(check, open.unknown, |check, _| {
        crate::operators::from_table(check, by, open.unknown, open.type_)
    });
    filled
        .map_err(Stop::from)
        .and_then(|filled| filled)
        .map_err(|stop| blame(check, stop, open.at))
}

/// The stage of a default: the equation of the binder with it, a
/// comparison as any. Where its value reads an unknown the binder's scope
/// cannot write yet, it waits on that unknown and is taken up once it is
/// solved (`language/syntax.md`, Defaults).
fn default(check: &mut Elaborator<'_>, open: ValueOpen<'_>) -> Elab<()> {
    let (Purpose::Binder {
        default: Some(default),
        ..
    }
    | Purpose::Token {
        default: Some(default),
        ..
    }) = open.role
    else {
        return Err(Wrong::Malformed.into());
    };
    let (unknown, at) = (open.unknown, open.at);
    let place = crate::elaboration::unknowns(check).entry(unknown).place;
    // Read and compared in the unknown's scope, under its refinement.
    in_own_scope(check, unknown, |check, _| {
        let binder = check.unknown_read_here(unknown)?;
        compare(check, default, binder, place)
    })
    .map_err(Stop::from)
    .and_then(|compared| compared)
    .map_err(|stop| blame(check, stop, at))
}

/// That the walk stands where an unknown was made (`in_own_scope`). A
/// stage that reads the hypotheses or the locals of a scope to decide an
/// unknown takes one, so it reads that unknown's scope and no other.
pub(crate) struct Own {
    unknown: Unknown,
}

impl Own {
    /// The unknown whose scope the walk stands in.
    pub(crate) fn unknown(&self) -> Unknown {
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
pub(crate) fn in_own_scope<'s, T>(
    check: &mut Elaborator<'s>,
    unknown: Unknown,
    stage: impl FnOnce(&mut Elaborator<'s>, &Own) -> T,
) -> Result<T, Wrong> {
    let own = Own { unknown };
    let standing = crate::elaboration::standing_of(check, unknown);
    let here = check.elaboration.standing(check.writer().environment_now());
    if here.scope == standing.scope
        && here.environment == standing.environment
        && (here.self_value, here.self_type) == (standing.self_value, standing.self_type)
    {
        // The writer stands there already: the rules put the unknown's
        // refinement in force, and the parts in work are its own.
        return luminus_rules::Typing::in_scope_of(check, unknown, |check| stage(check, &own));
    }
    crate::elaboration::where_entry_stands(
        check,
        (unknown, crate::elaboration::Parts::Apart),
        |check| stage(check, &own),
    )
}

/// Whether the decisions of proofs answer for an unknown of a role: a
/// `_`, and a binder left out with no default, which its default answers
/// for otherwise.
fn decides(role: &Purpose) -> bool {
    // A fact a call left to the search that no fact in scope answers,
    // once what its type waited on is fixed, is decided as a binder
    // left out is.
    matches!(
        role,
        Purpose::Hole { .. } | Purpose::Binder { default: None, .. } | Purpose::Token { .. }
    )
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
    by_head: Map<Option<(usize, u32)>, Vec<Hypothesis>>,
    /// The equations, each under the head of each of its sides
    /// (`side_of`): a cast looks one up by the sides it asks
    /// (`equations_of_sides`).
    by_side: Map<Side, Vec<Hypothesis>>,
    /// The facts of function type that end in a type looked for in scope
    /// and no proposition, by the head of that result: a fact of a
    /// judgment read off a type, `function (n: Natural) ->
    /// Splits(F(n))` (`language/proofs.md`, Proofs).
    by_result_head: Map<(usize, u32), Vec<Hypothesis>>,
    /// The binders of a type no constructor of which can be built: each
    /// is a contradiction (`language/proofs.md`, Contradiction).
    never_built: Vec<Hypothesis>,
    /// The tokens, by the head of their type: each a local or a field at
    /// any depth of one (`tokens/`).
    by_token_head: Map<crate::tokens::Head, Vec<Token>>,
    /// The same tokens, by the root of their address as written
    /// (`addresses.rs`).
    by_root: Map<crate::addresses::Root, Vec<Token>>,
    /// The accesses, by the head of their part and of their content, as a
    /// side of an equation is kept (`side_of`): what the facts of tokens
    /// find at a term a decided procedure reads (`token_facts.rs`).
    by_term: Map<Side, Vec<(Token, Spoken)>>,
    /// The links the equations of addresses in scope make, by the local
    /// each defines and by the root it defines it under (`addresses.rs`).
    defined_by: Map<luminus_rules::Local, Vec<Linked>>,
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
    /// (`kept.rs`).
    read: crate::kept::Stamp,
    /// Whether its type was stuck where it was entered: a deeper
    /// refinement, or a solution of the unknown it waited on, may make it
    /// compute to a hypothesis.
    stuck: bool,
    /// The unknown its type waited on where it was entered.
    waited: Option<Unknown>,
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
    /// (`kept.rs`); the number it is entered under.
    fn enter(
        &mut self,
        _: &crate::kept::Aside,
        binder: u32,
        refined: Option<luminus_rules::Refinement>,
    ) -> u32 {
        self.entered += 1;
        self.indexed.push(Indexed {
            binder,
            entered: self.entered,
            refined,
            read: crate::kept::Stamp::NOTHING,
            stuck: false,
            waited: None,
        });
        self.entered
    }

    /// The binder at `place` read under `read`.
    fn read(&mut self, place: usize, read: crate::kept::Stamp) {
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
impl crate::logs::Log for Hypotheses {
    type Mark = usize;

    fn mark(&mut self) -> usize {
        std::mem::replace(&mut self.lowest, self.indexed.len())
    }

    fn keep(&mut self, lowest: usize) {
        self.lowest = self.lowest.min(lowest);
    }

    fn truncate(&mut self, lowest: usize) {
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
pub(crate) struct Token {
    position: u32,
    entered: u32,
    pub(crate) head: crate::tokens::Head,
    pub(crate) local: luminus_rules::Local,
    pub(crate) path: Vec<u32>,
    pub(crate) type_: Value,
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
pub(crate) fn head_of(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<(usize, u32)>> {
    // A judgment, by its former, before a definition of one unfolds to
    // what it states.
    if let Some((judgment, _)) = check.judgment_goal(type_)?
        && let Some(role) = crate::roles::Role::of_judgment(judgment)
        && let Some((block, member)) = check.elaboration.role(role)
    {
        return Ok(Some((
            crate::constructors::address(Some(block)).unwrap_or(0),
            member.index() as u32,
        )));
    }
    if matches!(
        check.known_head(type_)?,
        Some(Known::Equal { .. } | Known::Unit | Known::Empty)
    ) {
        return Ok(None);
    }
    crate::cases::former_of(check, type_)
}

/// Enters the hypotheses of the binders of the scope that are not
/// entered yet.
fn enter_hypotheses(check: &mut Elaborator<'_>, _: &Own) -> Elab<()> {
    enter_scope(check)
}

/// Enters the hypotheses and the tokens of the binders of the scope
/// where the walk stands that are not entered yet.
fn enter_scope(check: &mut Elaborator<'_>) -> Elab<()> {
    crate::kept::aside(check, entered_scope)
}

/// `enter_scope`, set aside from the reading around it (`kept.rs`).
fn entered_scope(check: &mut Elaborator<'_>, aside: &crate::kept::Aside) -> Elab<()> {
    let run = &mut check.elaboration;
    let mut kept = run.indexed_standing(&run.logs.hypotheses.indexed, |indexed| indexed.binder);
    if !crate::kept::reads_kept(check) {
        kept = 0;
    }
    // A binder whose reading read what a refinement no longer in force
    // gave read what a branch learned that does not hold here: entered
    // again, with each binder after it. One that read none holds in
    // every branch, as a cell of the rules' region does.
    let hypotheses = &mut check.elaboration.logs.hypotheses;
    let indexed = &hypotheses.indexed;
    hypotheses
        .read_refined
        .retain(|&place| (place as usize) < kept.min(indexed.len()));
    let read_refined = hypotheses.read_refined.clone();
    for place in read_refined {
        if !check.elaboration.logs.hypotheses.indexed[place as usize]
            .read
            .holds(check)
        {
            kept = kept.min(place as usize);
            break;
        }
    }
    let hypotheses = &mut check.elaboration.logs.hypotheses;
    hypotheses
        .read_refined
        .retain(|&place| (place as usize) < kept);
    // A binder whose type was stuck where it was entered may be a
    // hypothesis under the refinement in force now, or now that the
    // unknown it waited on is solved.
    let refined = check.refinement();
    let hypotheses = &mut check.elaboration.logs.hypotheses;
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
        moved || waited.is_some_and(|unknown| check.writer().solution(unknown).is_some())
    }) {
        kept = kept.min(place as usize);
    }
    let hypotheses = &mut check.elaboration.logs.hypotheses;
    hypotheses.stuck.retain(|&place| (place as usize) < kept);
    check.elaboration.logs.hypotheses.left(kept);
    for position in kept..check.elaboration.scope.len() {
        let entry = &check.elaboration.scope[position];
        let (value, binder) = (entry.local, entry.binder);
        let entered = check
            .elaboration
            .logs
            .hypotheses
            .enter(aside, binder, refined);
        let place = check.elaboration.logs.hypotheses.indexed.len() - 1;
        // A join point is no hypothesis: its name is never a value, and
        // inside its own function a call of it is the recursion of the
        // body in work, which only its list makes stand.
        let Value::Local(local) = value else {
            continue;
        };
        if check.is_join_point(local) {
            continue;
        }
        // The binder of the parts a loop's head opens is no hypothesis
        // either: its fields are the checker's names for what the head
        // opens, which the program never wrote, and a binder left out
        // found among them would take the part of another token.
        if crate::heads::is_opened_binder(check, local) {
            continue;
        }
        let start = check.reading_starts();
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
        let held = check
            .held_local(local)
            .unwrap_or(luminus_rules::Held::Ghost);
        let type_ = check.local_type(local);
        if matches!(check.weak_head(type_)?, Value::Neutral(_)) {
            let waited = check.unknown_held(type_)?;
            let hypotheses = &mut check.elaboration.logs.hypotheses;
            let place = hypotheses.indexed.len() - 1;
            hypotheses.indexed[place].stuck = true;
            hypotheses.indexed[place].waited = waited;
            hypotheses.stuck.push(place as u32);
        }
        if matches!(check.built(type_), Ok(luminus_rules::Built::Never)) {
            let found = Hypothesis {
                position: position as u32,
                order: next(),
                entered,
                value,
                type_,
            };
            check.elaboration.logs.hypotheses.never_built.push(found);
        }
        let mut work = vec![(
            value,
            check.local_type(local),
            Vec::new(),
            Vec::new(),
            held,
            false,
        )];
        while let Some((value, type_, inside, path, held, hidden)) = work.pop() {
            if let Some([_, left, right]) = check.equal_sides(type_)? {
                let found = Hypothesis {
                    position: position as u32,
                    order: next(),
                    entered,
                    value,
                    type_,
                };
                let (left, right) = (side_of(check, left)?, side_of(check, right)?);
                let by_side = &mut check.elaboration.logs.hypotheses.by_side;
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
                && !matches!(
                    check.known_head(type_),
                    Ok(Some(luminus_rules::terms::Known::Frame))
                )
                && let Some(head) = crate::tokens::token_head(check, type_)?
            {
                let address = crate::tokens::address_of(check, type_)?;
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
                if let Some([_, _, content, part]) = check.access_parts(type_)? {
                    // A content is kept by the value it holds, which is what
                    // a hole reads, read as it stands: filling the index
                    // decides no part (`kept.rs`).
                    let content = crate::heads::content_value(
                        check,
                        crate::shapes::Stands::AsItStands,
                        content,
                    )?
                    .flatten()
                    .unwrap_or(content);
                    for (term, spoken) in [(part, Spoken::Part), (content, Spoken::Content)] {
                        let side = match side_of(check, term)? {
                            Side::Other if waits_on_a_part(check, term)? => Side::Waiting,
                            side => side,
                        };
                        if side != Side::Other {
                            terms.push((side, spoken));
                        }
                    }
                }
                let hypotheses = &mut check.elaboration.logs.hypotheses;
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
                let hypotheses = &mut check.elaboration.logs.hypotheses;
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
            if matches!(check.found_in_scope(type_), Ok(true))
                || crate::deciders::answers(check, type_, false)?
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
                    .elaboration
                    .logs
                    .hypotheses
                    .by_head
                    .entry(head)
                    .or_default()
                    .push(found);
                // A function type to a proposition that is a judgment, as
                // `NoSize` is, is a fact of that judgment too.
                if head.is_none()
                    && let Some(result) = result_head(check, type_)?
                {
                    check
                        .elaboration
                        .logs
                        .hypotheses
                        .by_result_head
                        .entry(result)
                        .or_default()
                        .push(found);
                }
                // A record stated of values is a hypothesis, and so is
                // each of its fields.
                if !matches!(check.class_of(type_), Ok(class) if !class.proposition) {
                    continue;
                }
            } else if let Some(head) = result_head(check, type_)? {
                let found = Hypothesis {
                    position: position as u32,
                    order: next(),
                    entered,
                    value,
                    type_,
                };
                check
                    .elaboration
                    .logs
                    .hypotheses
                    .by_result_head
                    .entry(head)
                    .or_default()
                    .push(found);
                continue;
            } else if crate::deciders::answers(check, type_, true)? {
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
                    .elaboration
                    .logs
                    .hypotheses
                    .by_head
                    .entry(None)
                    .or_default()
                    .push(found);
                continue;
            }
            let Ok(Some((fields, signs))) = crate::expression::field_signs(check, type_) else {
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
                let field_type = check.parameter(&telescope)?;
                let field_value = check.field_of(value, field as u32)?;
                crate::unify::give_fitted(check, &mut telescope, field_value)?;
                let mut deeper = path.clone();
                deeper.push(field as u32);
                let field_held = check
                    .held(mark, field_type, held)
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
        let read = crate::kept::Stamp::read_since(check, start);
        check.elaboration.logs.hypotheses.read(place, read);
    }
    Ok(())
}

/// The link an equation of two addresses makes (`addresses.rs`); none
/// for any other type.
fn address_link(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<crate::addresses::Link>> {
    if !matches!(check.known_head(type_)?, Some(Known::Equal { .. })) {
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
    let of = check.argument_at(arguments, 0)?;
    if !crate::addresses::is_address_type(check, of)? {
        return Ok(None);
    }
    let left = check.argument_at(arguments, 1)?;
    let right = check.argument_at(arguments, 2)?;
    crate::addresses::link(check, left, right)
}

/// The links in scope where the walk stands that define a local, or that
/// define a local under a root. O(those links).
pub(crate) fn defined_by(
    check: &mut Elaborator<'_>,
    local: luminus_rules::Local,
) -> Elab<Vec<crate::addresses::Link>> {
    enter_scope(check)?;
    let hypotheses = &check.elaboration.logs.hypotheses;
    Ok(live_links(hypotheses, hypotheses.defined_by.get(&local)))
}

pub(crate) fn defined_under(
    check: &mut Elaborator<'_>,
    root: luminus_rules::Local,
) -> Elab<Vec<crate::addresses::Link>> {
    enter_scope(check)?;
    let hypotheses = &check.elaboration.logs.hypotheses;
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
/// loop's head and so may be at any address (`addresses::Root::Waiting`):
/// whoever reads them compares each address. Innermost first. O(the
/// tokens of those roots).
pub(crate) fn tokens_at(
    check: &mut Elaborator<'_>,
    roots: &[crate::addresses::Root],
) -> Elab<Vec<Token>> {
    enter_scope(check)?;
    let run = &mut check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let waiting = crate::addresses::Root::Waiting;
    let mut found: Vec<Token> = roots
        .iter()
        .filter(|&root| *root != waiting)
        .chain(std::iter::once(&waiting))
        .filter_map(|root| run.logs.hypotheses.by_root.get(root))
        .flatten()
        .filter(|token| standing(indexed, token.position, token.entered))
        .cloned()
        .collect();
    found.sort_by_key(|token| std::cmp::Reverse(token.position));
    Ok(found)
}

/// Which term of an access a key of `by_term` is the head of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Spoken {
    Part,
    Content,
}

/// The accesses in scope where the walk stands whose part or content may
/// be `term`: those kept under its head, and those whose part or content
/// is a part of a loop's head not decided, innermost first, each with
/// which of the two; the caller compares. None for a term with no head.
/// O(the accesses of that head and of the parts not decided).
pub(crate) fn accesses_holding(
    check: &mut Elaborator<'_>,
    term: Value,
) -> Elab<Vec<(Token, Spoken)>> {
    let side = side_of(check, term)?;
    if side == Side::Other {
        return Ok(Vec::new());
    }
    enter_scope(check)?;
    let run = &mut check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let mut found: Vec<(Token, Spoken)> = [side, Side::Waiting]
        .iter()
        .filter_map(|key| run.logs.hypotheses.by_term.get(key))
        .flatten()
        .filter(|(token, _)| standing(indexed, token.position, token.entered))
        .cloned()
        .collect();
    found.sort_by_key(|(token, _)| std::cmp::Reverse(token.position));
    Ok(found)
}

/// Whether a term is a part of a loop's head not decided, as it stands:
/// an access whose part or content it is is kept under `Side::Waiting`.
fn waits_on_a_part(check: &mut Elaborator<'_>, term: Value) -> Elab<bool> {
    Ok(check
        .waits_on(term)?
        .is_some_and(|unknown| crate::heads::waiting_part(check, unknown)))
}

/// The tokens in scope where the walk stands whose type has the head
/// `head`, innermost first. O(the tokens of that head).
pub(crate) fn tokens_here(
    check: &mut Elaborator<'_>,
    head: &crate::tokens::Head,
) -> Elab<Vec<Token>> {
    enter_scope(check)?;
    let run = &mut check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let mut found: Vec<Token> = run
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
pub(crate) fn never_built_here(check: &mut Elaborator<'_>) -> Elab<Option<(Value, Value)>> {
    enter_scope(check)?;
    let hypotheses = &check.elaboration.logs.hypotheses;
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
pub(crate) fn facts_here(
    check: &mut Elaborator<'_>,
    head: (usize, u32),
) -> Elab<Vec<(Value, Value)>> {
    enter_scope(check)?;
    let run = &check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let mut found: Vec<&Hypothesis> = run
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
/// the search may take any of them inside it (`tokens/`). O(the tokens
/// in scope).
pub(crate) fn live_tokens(check: &mut Elaborator<'_>) -> Elab<Vec<(usize, luminus_rules::Local)>> {
    enter_scope(check)?;
    let run = &check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let mut found: Vec<(usize, luminus_rules::Local, Vec<u32>)> = run
        .logs
        .hypotheses
        .by_token_head
        .values()
        .flatten()
        .filter(|token| standing(indexed, token.position, token.entered))
        .map(|token| (token.position as usize, token.local, token.path.clone()))
        .collect();
    found.sort_by_key(|&(position, _, _)| position);
    let mut live: Vec<(usize, luminus_rules::Local)> = Vec::new();
    for (position, local, path) in found {
        let origin = check.elaboration.origin_of(local);
        let innermost = check
            .elaboration
            .standing_for(origin)
            .is_none_or(|(_, standing)| standing == local);
        if live.last().is_some_and(|&(_, last)| last == local)
            || !innermost
            || check.local_value(local).is_some()
            || crate::tokens::index::spent(check, local, &path).is_some()
        {
            continue;
        }
        live.push((position, local));
    }
    Ok(live)
}

/// Every token of the scope where the walk stands that no use on the path
/// to here spent, each a local or a field at any depth of one, with its
/// place in the scope, in the order of the scope: what a path leaves
/// where paths meet (`meetings.rs`). O(the tokens of the scope).
pub(crate) fn live_held(check: &mut Elaborator<'_>) -> Elab<Vec<(usize, crate::tokens::Held)>> {
    enter_scope(check)?;
    let run = &check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let mut found: Vec<Token> = run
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
        let origin = check.elaboration.origin_of(token.local);
        let innermost = check
            .elaboration
            .standing_for(origin)
            .is_none_or(|(_, standing)| standing == token.local);
        if !innermost {
            continue;
        }
        // A field of a record a statement opened is the name the
        // statement gave it, used by that name or by the path.
        if let Some(field) = named_field(check, token.local, &token.path)? {
            if crate::tokens::index::spent_through_field(check, token.local, &token.path).is_some()
            {
                by_path.push(field);
            }
            continue;
        }
        if read_through_names(check, token.local, &token.path) {
            continue;
        }
        if spent_whole(check, token.local, &token.path, token.type_)?.is_some() {
            continue;
        }
        live.push((
            token.position as usize,
            crate::tokens::Held {
                local: token.local,
                path: token.path,
                type_: token.type_,
            },
        ));
    }
    live.retain(|(_, held)| !(held.path.is_empty() && by_path.contains(&held.local)));
    Ok(live)
}

/// Where the path to here used a token: a use of it, or of a field read
/// of it on the way; of a record, a use of each field used once, or a
/// statement that opened it into names, which hold its fields.
/// O(the uses of the local, and the fields of a record).
pub(crate) fn spent_whole(
    check: &mut Elaborator<'_>,
    local: luminus_rules::Local,
    path: &[u32],
    type_: Value,
) -> Elab<Option<Option<crate::names::Place>>> {
    if let Some(place) = crate::tokens::index::spent(check, local, path) {
        return Ok(Some(crate::names::Place::of_spot(place)));
    }
    // A record a statement opened into names holds its fields there.
    if path.is_empty() && crate::tokens::index::opened_into_names(check, local) {
        return Ok(Some(None));
    }
    let Some(fields) = check.fields(type_)? else {
        return Ok(None);
    };
    let Some(mut telescope) = fields.telescope else {
        return Ok(None);
    };
    let mut value = Value::Local(local);
    for &field in path {
        value = check.field_of(value, field)?;
    }
    let mut last = None;
    for field in 0..fields.count as u32 {
        if telescope.given() >= telescope.count() {
            break;
        }
        let field_type = check.parameter(&telescope)?;
        let held = check.held(None, field_type, luminus_rules::Held::Linear);
        if matches!(
            held,
            Ok(luminus_rules::Held::Linear | luminus_rules::Held::Tracked)
        ) {
            let mut deeper = path.to_vec();
            deeper.push(field);
            match check.nested(|check| spent_whole(check, local, &deeper, field_type))? {
                Some(place) => last = Some(place),
                None => return Ok(None),
            }
        }
        let field_value = check.field_of(value, field)?;
        crate::unify::give_fitted(check, &mut telescope, field_value)?;
    }
    Ok(last)
}

/// Whether the token at `path` of `local` is a field of a record a
/// statement opened into names that its value does not name: it is read
/// through those names, so the field is no token of its own, and the
/// field and its name are not two tokens. O(the uses of the local).
pub(crate) fn read_through_names(
    check: &mut Elaborator<'_>,
    local: luminus_rules::Local,
    path: &[u32],
) -> bool {
    !path.is_empty() && crate::tokens::index::opened_into_names(check, local)
}

/// The name a statement gave the field at `path` of a record it opened:
/// the variable the record is defined to hold there, as a statement that
/// opens a variable defines it (`luminus_rules`, `open_statement`). None
/// for any other path. O(the path).
pub(crate) fn named_field(
    check: &mut Elaborator<'_>,
    local: luminus_rules::Local,
    path: &[u32],
) -> Elab<Option<luminus_rules::Local>> {
    if path.is_empty() {
        return Ok(None);
    }
    let Some(mut value) = check.local_value(local) else {
        return Ok(None);
    };
    for &field in path {
        value = check.field_of(value, field)?;
    }
    Ok(match check.force(value)? {
        Value::Local(field) if field != local => Some(field),
        _ => None,
    })
}

/// Whether a type is a `type` of another module that does not export a
/// constructor of it: the search opens and builds no value of it.
pub(crate) fn private_constructor(check: &mut Elaborator<'_>, type_: Value) -> Elab<bool> {
    let Some((mentioned, _)) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(false);
    };
    let run = &check.elaboration;
    let hidden = run
        .constructors(mentioned.block, mentioned.member)
        .is_some_and(|constructors| constructors.iter().any(|constructor| !constructor.public));
    Ok(hidden && run.home(mentioned.block).is_some())
}

/// Fills an unknown with a hypothesis in scope, where its type is one
/// that is looked for there: a fact by the search (`tokens/facts.rs`);
/// a proposition that holds no unknown by the innermost variable, or
/// field of a record or of a tuple in scope, whose type converts with
/// it, any proof saying the same (`language/syntax.md`, A proposition
/// left out). The cost is that of `Hypotheses`.
fn hypothesis(
    check: &mut Elaborator<'_>,
    _: &ByStages,
    own: &Own,
    type_: Value,
    at: At,
) -> Elab<bool> {
    let unknown = own.unknown();
    if crate::tokens::is_fact(check, type_)? {
        return crate::tokens::fact(check, own, type_, at);
    }
    if !matches!(check.found_in_scope(type_), Ok(true)) {
        return Ok(false);
    }
    for (value, held) in candidates(check, own, type_)? {
        if check.converts_as_it_stands(held, type_)?
            && check.solve_to(unknown, value, None)?.is_ok()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The head a side of an equation is kept under: a variable, the member
/// at the head of a call or a constructor, or none for any other value.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Side {
    Variable(luminus_rules::Local),
    Member(usize, u32),
    /// A part of a loop's head not decided: it may become any term, so
    /// every lookup reads it and compares (`accesses_holding`).
    Waiting,
    Other,
}

/// The head a value is kept under as a side of an equation, as it stands.
fn side_of(check: &mut Elaborator<'_>, value: Value) -> Elab<Side> {
    Ok(match check.shape(value)?.0 {
        Shape::Local(local) => Side::Variable(local),
        Shape::Rigid(mentioned, _) => Side::Member(
            crate::constructors::address(mentioned.block).unwrap_or(0),
            mentioned.member.index() as u32,
        ),
        Shape::Neutral(neutral) => match crate::equality::called(check, neutral) {
            Some((block, member, _)) => Side::Member(
                crate::constructors::address(block).unwrap_or(0),
                member.index() as u32,
            ),
            None => Side::Other,
        },
        _ => Side::Other,
    })
}

/// The equations in scope that may have a side that is `one` or `other`,
/// each proof and type, innermost first: those kept under the head of
/// either, and those whose side has no head. O(those equations).
pub(crate) fn equations_of_sides(
    check: &mut Elaborator<'_>,
    (one, other): (Value, Value),
) -> Elab<Vec<(Value, Value)>> {
    enter_scope(check)?;
    let mut keys = vec![side_of(check, one)?, side_of(check, other)?, Side::Other];
    keys.dedup();
    let mut found: Vec<Hypothesis> = Vec::new();
    let run = &mut check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    for key in keys {
        if let Some(kept) = run.logs.hypotheses.by_side.get(&key) {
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
fn candidates(check: &mut Elaborator<'_>, own: &Own, type_: Value) -> Elab<Vec<(Value, Value)>> {
    enter_hypotheses(check, own)?;
    let head = head_of(check, type_)?;
    let mut candidates: Vec<Hypothesis> = Vec::new();
    for key in [head, None] {
        let run = &mut check.elaboration;
        let indexed = std::mem::take(&mut run.logs.hypotheses.indexed);
        if let Some(kept) = run.logs.hypotheses.by_head.get_mut(&key) {
            kept.retain(|found| standing(&indexed, found.position, found.entered));
            candidates.extend(kept.iter().copied());
        }
        run.logs.hypotheses.indexed = indexed;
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

/// The propositions of a statement whose types hold an unknown, which no
/// stage answered: at the end of the statement, after the tokens, the
/// hypotheses that unify with each answer it in order, the innermost
/// first, and the one taken fixes the unknown. Where a later proposition
/// is then left with no answer, the next is tried (`language/syntax.md`,
/// A proposition left out). Where no choice answers them all, none is
/// kept, and what stays open is said where the definition ends. Every
/// choice is a variable in scope, erased, so none changes what runs.
/// Time: the product of the hypotheses that unify with each, at worst,
/// each tried by one comparison; one where the first choices answer.
fn propositions_with_unknowns(check: &mut Elaborator<'_>, since: usize) -> Elab<()> {
    let mut open = Vec::new();
    let mut next = since;
    while let Some(index) = crate::elaboration::unknowns(check).unsettled_at(next) {
        next += 1;
        let entry = crate::elaboration::unknowns(check).at(index).clone();
        if check.entry_given_up(entry.unknown)
            || !matches!(
                entry.role,
                Purpose::Binder { default: None, .. } | Purpose::Hole { .. }
            )
            || check.writer().solution(entry.unknown).is_some()
        {
            continue;
        }
        let unknown = entry.unknown;
        let type_ = check.entry_type(unknown).ok_or(Wrong::Malformed)?;
        // A fact is the search's: it unified its open arguments with
        // each fact in scope when the statement ended.
        if in_own_scope(check, unknown, |check, _| {
            matches!(check.found_in_scope(type_), Ok(true))
                && !matches!(crate::tokens::is_fact(check, type_), Ok(true))
        })? {
            open.push((unknown, type_));
        }
    }
    if !open.is_empty() {
        answer_all(check, &open)?;
    }
    Ok(())
}

/// Answers each of `open` in order by the hypotheses that unify with it,
/// innermost first: whether every one is answered. A choice that leaves a
/// later one with no answer is given up with what it solved, and the next
/// is tried. The choices made are a stack of their own, one for each
/// proposition, so the depth is no nesting.
fn answer_all<'s>(check: &mut Elaborator<'s>, open: &[(Unknown, Value)]) -> Elab<bool> {
    // For each proposition answered so far: what may answer it, the next
    // of those to try, and the attempt the one taken was made in.
    struct Choice<'s> {
        found: Vec<(Value, Value)>,
        next: usize,
        trial: Option<crate::elaboration::Attempt<'s>>,
    }
    let mut choices: Vec<Choice<'s>> = Vec::with_capacity(open.len());
    loop {
        let at = choices.len();
        if at == open.len() {
            for choice in choices.into_iter().rev() {
                if let Some(trial) = choice.trial {
                    crate::elaboration::keep(check, trial);
                }
            }
            return Ok(true);
        }
        let (unknown, type_) = open[at];
        if check.writer().solution(unknown).is_some() {
            choices.push(Choice {
                found: Vec::new(),
                next: 0,
                trial: None,
            });
            continue;
        }
        let found = in_own_scope(check, unknown, |check, own| candidates(check, own, type_))??;
        choices.push(Choice {
            found,
            next: 0,
            trial: None,
        });
        // Take the next choice that fits at the top, giving up the choices
        // below it that have none left.
        loop {
            let Some(top) = choices.last_mut() else {
                return Ok(false);
            };
            if let Some(trial) = top.trial.take() {
                crate::elaboration::give_up(check, trial);
            }
            let (unknown, type_) = open[choices.len() - 1];
            let top = choices.last_mut().ok_or(Wrong::Malformed)?;
            let Some(&(value, held)) = top.found.get(top.next) else {
                choices.pop();
                continue;
            };
            top.next += 1;
            let trial = crate::elaboration::begin_attempt(check);
            let fits = in_own_scope(check, unknown, |check, _| {
                Ok::<_, crate::elaboration::Stop>(
                    crate::unify::fit(check, held, type_).is_ok()
                        && check.solve_to(unknown, value, None)?.is_ok(),
                )
            })??;
            if fits && drain(check).is_ok() {
                choices.last_mut().ok_or(Wrong::Malformed)?.trial = Some(trial);
                break;
            }
            crate::elaboration::give_up(check, trial);
        }
    }
}

/// The head of the result of a function type, where that result is
/// looked for in scope and has a former at its head; none for any other
/// type. O(the binders).
fn result_head(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<(usize, u32)>> {
    if !matches!(check.weak_head(type_)?, Value::FunctionType(_)) {
        return Ok(None);
    }
    let mut telescope = check.telescope(type_)?;
    while telescope.given() < telescope.count() {
        check.bind(&mut telescope)?;
    }
    let result = check.result(&telescope)?;
    if !matches!(check.found_in_scope(result), Ok(true)) {
        return Ok(None);
    }
    head_of(check, result)
}

/// A fact of the scope: its value, its type, and whether it is of
/// function type.
pub(crate) type Fact = (Value, Value, bool);

/// The facts in scope whose type has the head `head`, or is a function
/// type whose result has it, innermost first: each value, type, and
/// whether it is of function type. O(the facts of that head).
pub(crate) fn facts_of_head(
    check: &mut Elaborator<'_>,
    own: &Own,
    head: (usize, u32),
) -> Elab<Vec<Fact>> {
    enter_hypotheses(check, own)?;
    let run = &mut check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let stands = |found: &Hypothesis| standing(indexed, found.position, found.entered);
    let mut found: Vec<(u32, Value, Value, bool)> = Vec::new();
    if let Some(plain) = run.logs.hypotheses.by_head.get(&Some(head)) {
        found.extend(
            plain
                .iter()
                .filter(|fact| stands(fact))
                .map(|fact| (fact.position, fact.value, fact.type_, false)),
        );
    }
    if let Some(over) = run.logs.hypotheses.by_result_head.get(&head) {
        found.extend(
            over.iter()
                .filter(|fact| stands(fact))
                .map(|fact| (fact.position, fact.value, fact.type_, true)),
        );
    }
    found.sort_by_key(|fact| std::cmp::Reverse(fact.0));
    Ok(found
        .into_iter()
        .map(|(_, value, type_, over)| (value, type_, over))
        .collect())
}

/// The facts in scope of function type, innermost first: each value and
/// type. A function type to a proposition is kept with no head, beside
/// the facts that may compute to any type. O(the facts with no head and
/// those of function type).
pub(crate) fn function_facts(check: &mut Elaborator<'_>, own: &Own) -> Elab<Vec<(Value, Value)>> {
    enter_hypotheses(check, own)?;
    let run = &check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let stands = |found: &Hypothesis| standing(indexed, found.position, found.entered);
    let mut found: Vec<Hypothesis> = run
        .logs
        .hypotheses
        .by_head
        .get(&None)
        .into_iter()
        .flatten()
        .chain(run.logs.hypotheses.by_result_head.values().flatten())
        .filter(|fact| stands(fact))
        .copied()
        .collect();
    found.sort_by_key(|fact| std::cmp::Reverse(fact.position));
    let mut facts = Vec::with_capacity(found.len());
    for fact in found {
        if matches!(check.weak_head(fact.type_)?, Value::FunctionType(_)) {
            facts.push((fact.value, fact.type_));
        }
    }
    Ok(facts)
}

/// Every hypothesis in scope, outermost first: its value and its type.
/// O(the hypotheses in scope), beside entering those not entered yet.
pub(crate) fn hypotheses_in_scope(
    check: &mut Elaborator<'_>,
    own: &Own,
) -> Elab<Vec<(Value, Value)>> {
    enter_hypotheses(check, own)?;
    let run = &mut check.elaboration;
    let indexed = &run.logs.hypotheses.indexed;
    let mut all: Vec<Hypothesis> = run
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

/// Runs the stages that read the scope over the unknowns made since
/// `since` (`Ending::Scope`): where a type is written under binders that
/// close before its statement ends, its hypotheses are found while they
/// are in scope. The unknowns stay for the end of their statement.
pub(crate) fn settle_hypotheses(check: &mut Elaborator<'_>, since: Since) -> Elab<()> {
    at_an_end(check, |check| {
        drain(check)?;
        stages(check, Over::Unsettled(since.unknowns), Ending::Scope)
    })
}

/// Runs the stages that read the scope over one unknown, where the walk
/// stands (`Ending::Stands`): a proposition a call leaves out whose type
/// holds no unknown, answered by a hypothesis in scope or a decider
/// before the tokens of its statement are searched (`language/syntax.md`,
/// A proposition left out). One that no stage answers stays for the end
/// of its statement, which says why.
pub(crate) fn answered_where_it_stands(check: &mut Elaborator<'_>, unknown: Unknown) -> Elab<()> {
    at_an_end(check, |check| {
        drain(check)?;
        stages(check, Over::One(unknown.index()), Ending::Stands)
    })
}

/// Asks at last the comparisons kept at these places that still wait:
/// two calls of one definition whose opened forms wait on an unknown are
/// compared by their arguments, which may solve it. The end of a
/// definition asks every one, and a difference is refused there
/// (`blames`); a binding by a pattern asks those its value's type waits
/// on (`pattern_asks`) and leaves a difference to the end.
fn ask_at_last(check: &mut Elaborator<'_>, kept: Vec<usize>, blames: bool) -> Elab<()> {
    for kept in kept {
        let waiting = crate::elaboration::step(check, kept as u32);
        let Waits::Owed(owed) = waiting.what else {
            continue;
        };
        let place = waiting.place;
        let comparison = owed.comparison();
        let (found, expected) = (comparison.found(), comparison.expected());
        // Kept where the rules discharge it; what any other answer did is
        // taken back.
        // An answer given up leaves what it waits on, or that the two are
        // apart, and none of its values.
        let tried = luminus_rules::Typing::where_asked(check, &comparison, |check| {
            crate::elaboration::attempt(check, |check| {
                Ok(match owed_at_last(check, owed) {
                    Ok(AtLast::Discharged) => crate::elaboration::Tried::Kept(()),
                    Ok(other) => crate::elaboration::Tried::GivenUp(Ok(other)),
                    Err(wrong) => crate::elaboration::Tried::GivenUp(Err(wrong)),
                })
            })
        })?;
        let compared = match tried? {
            crate::elaboration::Tried::Kept(()) => Ok(AtLast::Discharged),
            crate::elaboration::Tried::GivenUp(other) => other,
        };
        match compared {
            Ok(AtLast::Discharged) => {
                crate::elaboration::unknowns(check).settle(kept as u32);
                drain(check)?;
            }
            Ok(AtLast::Waits(on)) => {
                // A value the end of the block decides is compared then.
                // Only a comparison waits for it: a step of the walk that
                // reads it is forced below. The call it stands for is of
                // a member of this block, whose cycle reaches the body in
                // work, so it does not unfold in this statement
                // (`language/syntax.md`, When a definition unfolds), and
                // the step would not go on with the call in its place
                // either; two such calls are one where a comparison
                // meets them, which is why a comparison is kept.
                if blames
                    && check
                        .elaboration
                        .logs
                        .late
                        .iter()
                        .any(|late| Some(late.unknown()) == on)
                {
                    let unknowns = crate::elaboration::unknowns(check);
                    unknowns.settle(kept as u32);
                    let run = &mut check.elaboration;
                    run.logs
                        .late_comparisons
                        .push(crate::elaboration::LateComparison { owed, place });
                }
            }
            Ok(AtLast::Apart) if !blames => {}
            Ok(AtLast::Apart) => {
                let error = luminus_rules::Typing::where_asked(check, &comparison, |check| {
                    crate::printer::mismatch(
                        check,
                        found,
                        expected,
                        "theory.md#conversion-and-equality",
                        place.at,
                    )
                })?;
                return Err(error);
            }
            Err(wrong) => {
                return Err(blame(check, wrong.into(), place.at));
            }
        }
    }
    Ok(())
}

/// What a comparison owed comes to where it is asked at last.
pub(crate) enum AtLast {
    /// Conversion found it equal, and the rules discharged it.
    Discharged,
    /// It still waits, on this unknown where one is named.
    Waits(Option<Unknown>),
    Apart,
}

/// Asks a comparison owed at last (`Check::at_last`), where it was asked:
/// two calls of one definition that wait are compared by their
/// arguments, and the pairs are gone on from so too. The rules ask it
/// whole and then the pairs again, and discharge it where it is equal.
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
pub(crate) fn owed_at_last(check: &mut Elaborator<'_>, owed: Owed) -> Result<AtLast, Wrong> {
    luminus_rules::Typing::at_last(check, |check| {
        let asked = check.owed_asked(owed);
        match asked.and_then(|fitted| answered_question(check, fitted)) {
            Ok(((), still)) => Ok(match still.first() {
                Some(&(_, on)) => AtLast::Waits(on),
                None => AtLast::Discharged,
            }),
            Err(Refusal::Stuck(on)) => Ok(AtLast::Waits(Some(on))),
            Err(refusal @ (Refusal::Differs(..) | Refusal::Wrong(_))) if refusal.is_mismatch() => {
                Ok(AtLast::Apart)
            }
            Err(Refusal::Wrong(Wrong::Level) | Refusal::Differs(Wrong::Level, _)) => {
                Ok(AtLast::Apart)
            }
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    })
}

/// A binding by a pattern takes its value apart where it stands, so its
/// rows read the type of the value there: what the walk of the value woke
/// is asked again, and the comparisons that still wait on an unknown the
/// type holds are asked at last, as the end of the definition asks them.
pub(crate) fn pattern_asks(check: &mut Elaborator<'_>, type_: Value) -> Elab<()> {
    at_an_end(check, |check| patterns_asked(check, type_))
}

/// `pattern_asks`, where held wakes are taken up: the value of a binding
/// by a pattern ends there, as a statement does, since the rest of its
/// block reads what it takes apart.
fn patterns_asked(check: &mut Elaborator<'_>, type_: Value) -> Elab<()> {
    drain(check)?;
    let unknowns = check.unknowns_held(type_)?;
    comparisons_asked(check, &unknowns)
}

/// A step that reads where it stands and needs these unknowns solved, as
/// where paths meet a request that waits on them (`tokens/waiting.rs`,
/// `pressed`): the comparisons that still wait on them are asked at last,
/// as a binding by a pattern asks those its value's type waits on.
pub(crate) fn asked_for(check: &mut Elaborator<'_>, unknowns: &[Unknown]) -> Elab<()> {
    at_an_end(check, |check| {
        drain(check)?;
        comparisons_asked(check, unknowns)
    })
}

/// The comparisons that wait on these unknowns, asked at last in the
/// order they were kept, a difference left to the end of the definition.
fn comparisons_asked(check: &mut Elaborator<'_>, unknowns: &[Unknown]) -> Elab<()> {
    let mut kept = Vec::new();
    for &unknown in unknowns {
        let unknowns = &crate::elaboration::unknowns(check);
        let mut next = unknowns.first_waiting(unknown);
        while let Some(at) = next {
            if matches!(unknowns.step(at).what, Waits::Owed { .. })
                && !kept.contains(&(at as usize))
            {
                kept.push(at as usize);
            }
            next = unknowns.next_waiting(at);
        }
    }
    kept.sort_unstable();
    ask_at_last(check, kept, false)
}

/// The stages of these unknowns, where still open, as where their
/// statement ends, defaults and all: a step that reads where it stands
/// presses them, as at the end of their statement (`tokens/waiting.rs`,
/// `pressed`). One no stage answers stays open.
pub(crate) fn defaults_for(check: &mut Elaborator<'_>, unknowns: &[Unknown]) -> Elab<()> {
    at_an_end(check, |check| {
        for &unknown in unknowns {
            if check.writer().solution(unknown).is_none() && !check.entry_given_up(unknown) {
                stages(check, Over::One(unknown.index()), Ending::Taken)?;
            }
        }
        drain(check)
    })
}

/// LUS2002 for an unknown nothing fixed, where it was made, as the end of
/// the definition says it (`finished`): where paths meet, a request that
/// still waits on it is answered by nothing more that comes.
pub(crate) fn cannot_infer(check: &mut Elaborator<'_>, unknown: Unknown) -> Stop {
    let Some(entry) = crate::elaboration::unknowns(check).get(unknown).cloned() else {
        return Wrong::Malformed.into();
    };
    let message = open_message(&entry.role);
    check.elaboration.error_found_by(
        Code::CannotInfer,
        open_section(&entry.role),
        entry.place.at,
        message,
    )
}

/// Ends a definition: the comparisons that still wait are asked at last,
/// and an unknown made since `first` that has no solution cannot be
/// inferred.
pub(crate) fn finish(check: &mut Elaborator<'_>, first: usize) -> Elab<()> {
    check.elaboration.finishing = true;
    let finished = at_an_end(check, |check| finished(check, first));
    // A declared type finishes before its body is walked: the body is
    // not at its end.
    check.elaboration.finishing = false;
    finished
}

/// `finish`, where held wakes are taken up.
fn finished(check: &mut Elaborator<'_>, first: usize) -> Elab<()> {
    settle_statement(check, Since::WHOLE)?;
    // The literals are decided first: a number that still waits on its
    // type is of the numbers the checker reasons with, where nothing
    // runs.
    for kept in 0..crate::unknowns::steps(check) {
        if let Some(chosen) = crate::walk::decided(check, kept as u32) {
            take_up_chosen(check, chosen)?;
            drain(check)?;
        }
    }
    let every = (0..crate::unknowns::steps(check)).collect();
    ask_at_last(check, every, true)?;
    // A type that an unknown fixed since may have one value.
    stages(check, Over::Made(first), Ending::Definition)?;
    let count = crate::elaboration::unknowns(check).len();
    let unsolved = (first..count).find(|&index| {
        let entry = crate::elaboration::unknowns(check).at(index).clone();
        let (run, writer) = (&check.elaboration, check.writer());
        let found = match entry.role {
            Purpose::Kind => writer.kind_found(entry.unknown).is_some(),
            _ => writer.solution(entry.unknown).is_some(),
        };
        // A value the end of the block decides is not found yet.
        let late = run
            .logs
            .late
            .iter()
            .any(|late| late.unknown() == entry.unknown);
        !check.entry_given_up(entry.unknown) && !found && !late
    });
    let Some(index) = unsolved else {
        return Ok(());
    };
    let entry = crate::elaboration::unknowns(check).at(index).clone();
    let run = &mut check.elaboration;
    let (at, unknown) = (entry.place.at, entry.unknown);
    if let (Purpose::Part, At::Node(node)) = (&entry.role, at) {
        // The walk of a part waited to the end on the type it reads.
        let statement = run.statement;
        let constructs = |node| {
            matches!(
                statement.expression(node),
                Expression::Constructor { .. } | Expression::UnnamedConstructor { .. }
            )
        };
        let constructed = match statement.expression(node) {
            Expression::Operand { primary, .. } if constructs(primary) => Some(primary),
            _ if constructs(node) => Some(node),
            _ => None,
        };
        // A constructor whose type expected waited to the end: where a
        // type is expected and is no `type` known, the fault is that of a
        // constructor the type has not (LUS2024), as where the type is
        // written in place; with no type expected, nothing gives it one.
        if let Some(constructed) = constructed {
            let expected = check.entry_type(unknown);
            // A type expected that is an unknown at its head gives none.
            let typed = match expected {
                Some(expected) => {
                    let weak = check.weak_head(expected)?;
                    (!matches!(weak, Value::Unknown(_))).then_some(expected)
                }
                None => None,
            };
            let run = &mut check.elaboration;
            let Some(expected) = typed else {
                return Err(run.error(
                    Code::ConstructorWithoutType,
                    at,
                    Message::new(
                        "nothing gives this constructor its type: write the type before the dot",
                    ),
                ));
            };
            let written = match run.statement.expression(constructed) {
                Expression::Constructor { name, .. } => Some(run.statement.token_text(name)),
                _ => None,
            };
            let type_text = crate::printer::printed_in(check, expected, unknown);
            return Err(crate::constructors::unknown_constructor_of(
                check,
                constructed,
                written,
                &[],
                type_text,
            ));
        }
        let (code, message) = match statement.expression(node) {
            Expression::Lambda { .. } => (
                Code::CannotInfer,
                "nothing gives the type of this function: write the types of its binders",
            ),
            _ => (
                Code::CannotInfer,
                "nothing gives the type this reads: write it",
            ),
        };
        return Err(run.error_found_by(code, "syntax.md#application", at, Message::new(message)));
    }
    let message = open_message(&entry.role);
    Err(run.error_found_by(Code::CannotInfer, open_section(&entry.role), at, message))
}

/// LUS9004 for what a part cannot wait for yet, said at the place of the
/// unknown it read, or at `at` where it is none of the block's: the
/// search for tokens writes its moves where it stands, and the measure is
/// searched where its part ends (`scratchpad/foundation/audit/plan/plan.md`,
/// unit 26).
pub(crate) fn waits_not_yet(check: &mut Elaborator<'_>, on: Unknown, at: At) -> Stop {
    let at = crate::elaboration::unknowns(check)
        .get(on)
        .map_or(at, |entry| entry.place.at);
    check.elaboration.error(
        Code::NotBuiltYet,
        at,
        Message::new(
            "what is read here is fixed later, and the compiler does not wait for it there yet: write it",
        ),
    )
}

/// LUS2021: a `_` where a value of the program is asked, with the value
/// unification gave it, "write `head` here" (`language/syntax.md`,
/// Holes).
fn hole_runs(check: &mut Elaborator<'_>, unknown: Unknown, at: At) -> Stop {
    let message = match crate::printer::printed_solution(check, unknown) {
        Some(value) => Message::new("a value of the program is asked here: write `{value}` here")
            .with("value", Named::Text(value)),
        None => Message::new("a value of the program is asked here: write it"),
    };
    check
        .elaboration
        .error(Code::HoleInRuntimePosition, at, message)
}

/// What LUS2002 says of an unknown nothing fixed, by what it stands for
/// (`language/syntax.md`, Application): a binder a call leaves out and a
/// token by name, with the entry that fixes it.
/// The section whose rule an unknown left open breaks: a token's is the
/// search for tokens, and every other is found as a binder a call leaves
/// out is.
pub(crate) fn open_section(role: &Purpose) -> &'static str {
    match role {
        Purpose::Token { .. } => "tokens.md#the-search-for-tokens",
        Purpose::Binder { .. }
        | Purpose::Hole { .. }
        | Purpose::Late
        | Purpose::Kind
        | Purpose::Made
        | Purpose::Part => "syntax.md#application",
    }
}

pub(crate) fn open_message(role: &Purpose) -> Message {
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
        Purpose::Hole { .. } => Message::new("nothing fixes the value of this `_`: write it"),
        Purpose::Late => {
            Message::new("this reads a value the end of the block decides, which is not found yet")
        }
        Purpose::Kind => Message::new(
            "nothing fixes whether this function runs: write the type its result is left to be",
        ),
        Purpose::Made | Purpose::Part => {
            Message::new("nothing fixes the type this reads: write it")
        }
    }
}
