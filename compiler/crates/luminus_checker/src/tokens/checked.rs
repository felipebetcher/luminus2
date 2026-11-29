//! The drivers of a part found where a type is asked: the one driver of
//! the rule `checked` (`checked`, `by_rule`), where a part stands
//! (`stand_at`), an unknown made to stand for a part (`placeholder_at`,
//! `unknown_type`), a field written (`field_written`), and the one
//! driver of the rule of a call and of a tuple (`driven`, `called`,
//! `tupled`), which answers each step. The walk of the forms is
//! `walk/expression.rs` and the entries of a call are `walk/call.rs`.
//!
//! Time: O(1) beside the rule and the walk of the part; a call costs its
//! steps, each answered once.

use crate::state::elaboration::{Elab, Elaborator};
use crate::state::unknowns::Purpose;
use crate::tokens::in_front::Writing;
use crate::walk::call::Answer;
use luminus_names::names::At;
use luminus_rules::terms::{Class, Unknown};
use luminus_rules::{CallStep, Expected, Fresh, Parameter, Typed, Value};
use luminus_syntax::Node;

/// The unknown that stands for a part whose walk waits, at a node: it
/// holds what the part will hold (`Check::walk_waits`).
pub(crate) fn placeholder_at(
    check: &mut Elaborator<'_>,
    expected: Expected,
    at: At,
) -> Elab<(Unknown, Typed)> {
    let (unknown, typed) = check.walk_waits(expected)?;
    let computed = check.computed_here();
    let place = check.elaboration.place(at);
    let entry = crate::state::elaboration::unknowns(check).entry_mut(unknown);
    (entry.role, entry.place, entry.computed) = (Purpose::Part, place, computed);
    Ok((unknown, typed))
}

/// A type left to be found, at a node: an unknown that is some type.
pub(crate) fn unknown_type(check: &mut Elaborator<'_>, at: At) -> Elab<Typed> {
    let (unknown, typed) = check.type_hole()?;
    let place = check.elaboration.place(at);
    crate::state::elaboration::unknowns(check)
        .entry_mut(unknown)
        .place = place;
    Ok(typed)
}

/// Says where what is walked next stands, for the count of uses.
pub(crate) fn stand_at(check: &mut Elaborator<'_>, at: luminus_names::names::At) {
    let run = &mut check.elaboration;
    run.standing_at = at;
    let place = run.place(at);
    check.at(place.spot());
}

/// A part against the type expected, the one place where the two meet:
/// the rule fits them; else a list of cells is seen as the array
/// expected; else, where the two are one function at arguments proved
/// equal, the part is cast (`walk/casts.rs`); else the mismatch, with where
/// the comparison says the two differ. The cast is tried only where the
/// rule refused, so a part that fits pays nothing for it.
///
/// What the meeting solved wakes the parts that waited on it, and they
/// are taken up here, before the part is given back: the part ends where
/// it meets its type, as a statement ends, so whoever reads its value
/// next reads no part of it still open that could go on (`tokens/stages.rs`,
/// `part_ends`). A `match` that read an operand still open would wait,
/// and one taken up after the loop around it went on no longer stands
/// in that loop. Only what this meeting woke: what was woken before it
/// is being taken up further out. O(1) where nothing woke.
pub(crate) fn checked(
    check: &mut Elaborator<'_>,
    node: Node,
    typed: Typed,
    expected: Expected,
) -> Elab<Typed> {
    let woken = crate::state::unknowns::woken_so_far(check);
    let meets = check.elaboration.lent.meets;
    let met = meets(check, node, typed, expected)?;
    crate::asking::woken::part_ends(check, woken)?;
    Ok(met)
}

/// The rule of a part found where a type is asked (`Check::checked`),
/// driven: the part at the type, or given back where the two differ.
pub(crate) fn by_rule(
    check: &mut Elaborator<'_>,
    typed: Typed,
    expected: Expected,
) -> Elab<luminus_rules::Checked> {
    let next = check.checked(typed, expected)?;
    crate::asking::unify::next(check, next)
}

/// A sort written at a new site, with its type: the sort one level up,
/// so that a type written back from it stands at the level it has. A
/// sort written `lowest` is at the lowest level, and has no site.
pub(crate) fn sort(check: &mut Elaborator<'_>, class: Option<Class>, lowest: bool) -> Elab<Typed> {
    Ok(check.sort(Fresh::NEW, class, lowest)?)
}

/// A term whose type the rules find. A part the rules only check
/// against a type (`Check::inferable`) that stands as the value a field
/// is read of, a pattern opens or a `match` looks at is bound by a
/// sequence with its type, which gives its name. `began` is where its
/// walk began.
pub(crate) fn with_its_type(
    check: &mut Elaborator<'_>,
    typed: Typed,
    began: luminus_rules::Began,
) -> Elab<Typed> {
    if check.inferable(&typed) {
        check.began_unused(began)?;
        return Ok(typed);
    }
    // A part walked apart stays apart: the block of its name stands
    // where a rule takes it, as the part would have.
    match typed.standing_anywhere() {
        Ok(walked) => {
            let block = luminus_rules::Typing::part_apart(check, move |check| {
                bound_with_type(check, walked, began)
            })?;
            Ok(block)
        }
        Err(typed) => bound_with_type(check, typed, began),
    }
}

/// A part bound to a name, as the block `{ name = part; name }`, which
/// states the type of the part.
pub(crate) fn bound_with_type(
    check: &mut Elaborator<'_>,
    typed: Typed,
    began: luminus_rules::Began,
) -> Elab<Typed> {
    let depth = check.elaboration.scope.len();
    let mut writing = Writing::new(check, 1, None);
    let binding = check.bind_in_front(&mut writing.sequence, (typed, began), None, false)?;
    writing.entered(check, None, binding);
    let Value::Local(local) = binding else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let name = check.variable(Fresh::NEW, local)?;
    writing.finish(check, depth, name)
}

/// The field of that number of a value the checker wrote, with its
/// type.
pub(crate) fn field_written(check: &mut Elaborator<'_>, typed: Typed, field: u32) -> Elab<Typed> {
    let subject = check.subject();
    Ok(check.projection(Fresh::NEW, typed, &subject, field)?)
}

/// The checker's driver of the rule of a call or of a tuple
/// (`luminus_rules`, `call.rs`), from its first step: `argument`
/// answers each binder the rule asks, which `last` says whether it gives
/// last. Where the other arguments are walked, the search for what is
/// given last runs, before any of them is asked again; a comparison the
/// rule finds blocked is solved from its pairs where one value fits, and
/// what still waits is kept to be asked again once its unknown is solved
/// (`asking/unify.rs`, `undecided`), and the rule goes on. The call is the call
/// in work while its arguments are walked (`tokens/`, `CallInWork`).
/// O(the binders) beside what each argument and each step costs.
pub(crate) fn driven<'s, A: Into<Answer>>(
    check: &mut Elaborator<'s>,
    last: Vec<bool>,
    step: CallStep,
    mut argument: impl FnMut(&mut Elaborator<'s>, Parameter) -> Elab<A>,
) -> Elab<Typed> {
    check
        .elaboration
        .context
        .push(crate::tokens::CallInWork::new(last));
    let typed = steps(check, step, &mut argument);
    check.elaboration.context.pop::<crate::tokens::CallInWork>();
    typed
}

/// The rule of a call of `function`, which the walk asked `subject` of,
/// driven over `count` arguments of which it gives none last.
pub(crate) fn called<'s, A: Into<Answer>>(
    check: &mut Elaborator<'s>,
    function: Typed,
    subject: &luminus_rules::Subject,
    count: usize,
    argument: impl FnMut(&mut Elaborator<'s>, Parameter) -> Elab<A>,
) -> Elab<Typed> {
    let step = check.call(luminus_rules::Fresh::NEW, function, subject, count)?;
    driven(check, Vec::new(), step, argument)
}

/// The rule of a tuple of `count` fields at the type expected, driven,
/// giving none last.
pub(crate) fn tupled<'s, A: Into<Answer>>(
    check: &mut Elaborator<'s>,
    expected: Expected,
    count: usize,
    field: impl FnMut(&mut Elaborator<'s>, Parameter) -> Elab<A>,
) -> Elab<Typed> {
    let step = check.tuple(luminus_rules::Fresh::NEW, expected, count)?;
    driven(check, Vec::new(), step, field)
}

/// The steps of `driven`, each answered until the call is typed.
pub(crate) fn steps<'s, A: Into<Answer>>(
    check: &mut Elaborator<'s>,
    mut step: CallStep,
    argument: &mut impl FnMut(&mut Elaborator<'s>, Parameter) -> Elab<A>,
) -> Elab<Typed> {
    // Where the search for what is given last is blamed: at the first
    // binder given last.
    let mut searched_at = None;
    loop {
        step = match step {
            CallStep::Asks(asking) => match argument(check, asking.parameter())?.into() {
                Answer::Given(part) => asking.answer(check, part)?,
                Answer::Last(node) => {
                    searched_at.get_or_insert(node);
                    let position = asking.parameter().position;
                    let (next, variable) = asking.answer_last(check)?;
                    crate::tokens::stands_for(check, position, variable);
                    next
                }
            },
            CallStep::OthersWalked(walked) => {
                if let Some(node) = searched_at {
                    crate::tokens::search_call(check, node)?;
                }
                walked.go_on(check)?
            }
            CallStep::AsksAgain(asking) => match argument(check, asking.parameter())?.into() {
                Answer::Given(part) => asking.answer(check, part)?,
                Answer::Last(_) => return Err(luminus_rules::Wrong::Malformed.into()),
            },
            CallStep::Waits(waiting) => crate::asking::unify::went_on(check, *waiting)?,
            CallStep::Typed(typed) => return Ok(typed),
        }
    }
}
