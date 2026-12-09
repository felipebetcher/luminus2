//! A part that gives a new value, bound in front of its statement
//! (`language/syntax.md`, Blocks).
//!
//! A call that is no term gives a new value, and what it gives has a name:
//! the rules refuse one inside a part they look at or give to a
//! binder (`luminus_rules`, `action.rs`). So where the walk of an
//! argument, of a callee, of the value a field is read of, of a scrutinee
//! or of a value a pattern opens raised one, `named` writes the part as a
//! statement of the sequence around it, in front of the statement in work,
//! and the part is the name of that statement. It asks after the part is
//! walked, where it stands and against the type expected of it, so nothing
//! is walked twice. A block or a `match` that gives a new value is bound
//! the same way, since the rule asks of the part and not of its form.
//!
//! **Where it is bound.** A front is a sequence a name can be added to: a
//! block with statements, and the body of a function or of a branch,
//! which becomes a sequence when its first name is bound. A block with no
//! statement only groups, and has none. Nothing is bound at the top level,
//! where nothing runs. A part whose walk is taken up after other terms
//! were written around where it stood is bound in the place kept for it
//! (`taken_up.rs`, `in_its_place`), and one that has none, since nothing ran
//! where it stood, binds nothing (`closed`).
//!
//! **The terms written before.** The name opens a binder under terms of
//! the statement that are written already, as the arguments before the
//! part. Such a term is raised by the writer where it is used
//! (`luminus_rules`, `Writing::raise`), which costs O(1) and nothing
//! where no name was bound since the term was written.
//!
//! A new form that walks a part and then gives it to a rule asks `named`
//! after the walk. A new body that is a block of its own is walked inside
//! `body`.
//!
//! **A part that waits.** A part whose walk waits on an unknown has its
//! place reserved in front when it is kept, and is the first name of it;
//! the walk taken up settles the statement (`settle`). Where the sequence it stands in ended before, what holds
//! the sequence was written as a term: a new value is then refused as
//! where none was reserved, since the function the sequence is the body
//! of may have been given to a call whose verdict read it.
//!
//! **A member not decided yet.** A call of a member of the cycle in work
//! whose answer is not known is bound the same way, as a binding that
//! keeps the call for its value and the members it leans on: that is a
//! valid term whichever way the members are decided, and the end of the
//! block reads whether a rule opened the value (`luminus_checker_asking`, `actions.rs`).
//!
//! Time: O(1) for each part asked, and for one that is bound its type
//! written back. Space: one statement for each part bound.

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_tokens::call::checked::stand_at;
use luminus_checker_tokens::in_front::{
    Front, InFront, Reservation, bind, decided_late, with_sequence,
};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::{Began, Fresh, Typed, Verdict};

/// Walks a part with no front around it: one whose walk is taken up
/// late where nothing ran, which has no place.
pub(crate) fn closed<'s, T>(
    check: &mut Walking<'s>,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Stopping<T> {
    luminus_checker_tokens::view::framed(check, Front::Closed, walk)?.1
}

/// The term of a part a rule looks at or gives to a binder, walked since
/// it `began`: the part itself where it is a term, and otherwise
/// the name of a statement that binds it in front of the statement in
/// work.
pub(crate) fn named(
    check: &mut Walking<'_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Stopping<Typed> {
    named_in_front(check, node, began, typed).map(|(typed, _)| typed)
}

/// As `named`, and whether the part was bound in front: its name is then
/// a part of its own, which a rule takes in a subject of its own.
pub(crate) fn named_in_front(
    check: &mut Walking<'_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Stopping<(Typed, bool)> {
    match named_or_kept(check, node, began, typed)? {
        (typed, Some(began)) => {
            check.checker.rules.counting().began_unused(began)?;
            Ok((typed, false))
        }
        (name, None) => Ok((name, true)),
    }
}

/// As `named`, the part then given where the rules infer
/// (`checked::with_its_type`): bound with its type where it only checks,
/// from where it began where it was not bound in front, and its name
/// where it was.
pub(crate) fn named_with_its_type(
    check: &mut Walking<'_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Stopping<Typed<luminus_rules::terms::Inferable>> {
    let (typed, began) = match named_or_kept(check, node, began, typed)? {
        (typed, Some(began)) => (typed, began),
        (name, None) => (name, check.checker.rules.counting().began()),
    };
    luminus_checker_tokens::call::checked::with_its_type(
        &mut check.tokens().checker.rules,
        typed,
        began,
    )
}

/// As `named`: the name of the statement that binds the part in front,
/// or the part itself with what it began at, which nothing took.
fn named_or_kept(
    check: &mut Walking<'_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Stopping<(Typed, Option<Began>)> {
    // The rules say whether the part needs a statement in front: where
    // no call that is no term may stand, they refuse it where it stands
    // (rule 6 of `language/theory.md`, Rules), and it is left in place.
    let verdict = check.checker.rules.count_kept().front_needed(&began);
    if verdict == Verdict::Term {
        return Ok((typed, Some(began)));
    }
    // Code stands here: what is left is whether a statement stands to
    // bind it into, which is the checker's own state.
    let given = (began, typed);
    let written = with_sequence(check, given, |check, writing, (began, typed)| {
        let depth = writing.depth;
        (
            depth,
            bind(
                &mut check.tokens(),
                writing,
                (node, began, None),
                typed,
                false,
            ),
        )
    });
    let (depth, bound) = match written {
        InFront::Written(written) => written,
        InFront::NoneStands((began, typed)) if verdict == Verdict::Undecided => {
            // It stands where it is: refused where a member it leans on
            // is an action.
            let spot = check.checker.here.place(at_node(node)).spot();
            check
                .checker
                .rules
                .counting()
                .stands_leaning(&began, spot)?;
            return Ok((typed, Some(began)));
        }
        InFront::NoneStands(_) => {
            return Err(check.checker.error_found_by(
                Code::CannotInfer,
                "syntax.md#application",
                at_node(node),
                Message::new(
                    "the type of what is called here was not known when its statement was read, and the call gives a new value: write the type",
                ),
            ));
        }
    };
    let local = bound?;
    // A call bound in front is a statement of its own: what a `Frozen`
    // thawed for it is frozen again right after it.
    crate::front::refreezing::frozen_in_front(check, node, depth)?;
    stand_at(check.tokens().checker, at_node(node));
    // The name stands as the part did: apart, where a rule takes it.
    let name = luminus_rules::Typing::part_apart(check, |check| {
        check.typing().variable(Fresh::NEW, local)
    })?;
    Ok((name, None))
}

/// What is said of a part bound in front of its statement where no
/// statement takes it: a call that is no term, a loop, a part that
/// writes a local, an operator of the machine, a read through an access.
/// The rules answer first what the position is: where no call that is no
/// term may stand, nothing runs, and the part is refused as such a call
/// is (rule 6 of `language/theory.md`, Rules; `language/syntax.md`,
/// Blocks). Where code stands, the statement the part needs is the
/// checker's own to give, and a walk that has none is a form it does not
/// build (`what`, `section`).
// tidy(decides call_is_no_term): a part no statement takes, where the rules say nothing runs
pub(crate) fn no_statement_takes(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
    what: &'static str,
    section: &'static str,
) -> luminus_checker_state::checker::Stop {
    if !check.rules.count_kept().position_here().new_value_stands() {
        return check.error_found_by(
            Code::CallIsNoTerm,
            "theory.md#rules",
            at_node(node),
            Message::new("{what} runs, and nothing runs here")
                .with("what", luminus_diagnostics::Value::Text(what.to_owned())),
        );
    }
    crate::walk::entries::not_built(check, node, what, section).into()
}

/// Binds a part in front of the statement in work under a name of the
/// source, which stands for it from there, and answers its local: none
/// where no sequence stands to take the statement.
pub(crate) fn bound_named<'s>(
    check: &mut Walking<'s>,
    node: Node,
    began: Began,
    typed: Typed,
    name: &'s str,
) -> Stopping<Option<luminus_rules::Local>> {
    let written = with_sequence(check, (began, typed), |check, writing, (began, typed)| {
        let depth = writing.depth;
        (
            depth,
            bind(
                &mut check.tokens(),
                writing,
                (node, began, Some(name)),
                typed,
                false,
            ),
        )
    });
    let (depth, bound) = match written {
        InFront::Written(written) => written,
        InFront::NoneStands((began, _)) => {
            check.checker.rules.counting().began_unused(began)?;
            return Ok(None);
        }
    };
    let local = bound?;
    crate::front::refreezing::frozen_in_front(check, node, depth)?;
    stand_at(check.tokens().checker, at_node(node));
    Ok(Some(local))
}

/// Whether a part the checker computes, a `constant` or a cell read at a
/// closed index, is bound in front of the statement in work as a
/// constant: where code of a function stands (`Here::in_code`), and a
/// statement stands in front to take it, which is the checker's own
/// state. Elsewhere it is read in its place, inside what is computed
/// around it (`language/values.md`, Constants and keys).
pub(crate) fn constant_in_front(check: &mut luminus_checker_tokens::view::Tokens<'_, '_>) -> bool {
    check.checker.rules.count_kept().position_here().in_code()
        && check
            .tokens
            .token_frames()
            .any::<luminus_checker_tokens::in_front::Front>()
}

/// Binds a part the checker computed in front of the statement in work,
/// as a constant (`language/values.md`, Constants and keys), and answers
/// its name; the part itself where no sequence stands to take the
/// statement.
pub(crate) fn constant(
    check: &mut Walking<'_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Stopping<Result<Typed, Typed>> {
    let written = with_sequence(check, (began, typed), |check, writing, (began, typed)| {
        bind(
            &mut check.tokens(),
            writing,
            (node, began, None),
            typed,
            true,
        )
    });
    let bound = match written {
        InFront::Written(bound) => bound,
        InFront::NoneStands((began, typed)) => {
            check.checker.rules.counting().began_unused(began)?;
            return Ok(Err(typed));
        }
    };
    let local = bound?;
    stand_at(check.tokens().checker, at_node(node));
    Ok(Ok(check.typing().variable(Fresh::NEW, local)?))
}

/// Binds a part the checker computes in front of the statement in work,
/// as a constant entered under `name`, and answers its local: none where
/// no sequence stands to take the statement.
pub(crate) fn bound_constant<'s>(
    check: &mut luminus_checker_tokens::view::Tokens<'_, 's>,
    (node, name): (Node, &'s str),
    began: Began,
    typed: Typed,
) -> Stopping<Option<luminus_rules::Local>> {
    let written = with_sequence(check, (began, typed), |check, writing, (began, typed)| {
        bind(
            &mut check.tokens(),
            writing,
            (node, began, Some(name)),
            typed,
            true,
        )
    });
    match written {
        InFront::Written(bound) => Ok(Some(bound?)),
        InFront::NoneStands((began, _)) => {
            check.checker.rules.counting().began_unused(began)?;
            Ok(None)
        }
    }
}

/// Decides what a statement reserved in front binds, once its part was
/// walked, by the verdict of what was typed in it, and keeps that
/// verdict for whatever leaned on the statement (`Leaned::Reserved`).
/// The sequence it stands in holds the verdict when it ends; where it
/// ended first, it leaned on the statement there (`Writing::finish`),
/// and so did each function whose body holds it.
pub(crate) fn settle(
    check: &mut Walking<'_>,
    reservation: Reservation,
    (gave, term_given): (luminus_rules::WalkGave, Option<luminus_rules::Value>),
) -> Stopping<()> {
    let verdict = gave.verdict();
    let local = reservation.reserved.local();
    let unknown = reservation.reserved.unknown();
    let held = check
        .checker
        .rules
        .writing()
        .settle_reserved(reservation.reserved, (gave, term_given))?;
    // The binding stands in the sequence it was reserved in, under the
    // refinement in force there, and not where the walk taken up left
    // the writer: what is set aside of its value is set aside there.
    let there = (unknown, luminus_checker_state::checker::Parts::Kept);
    luminus_checker_state::checker::where_entry_stands(check, there, |check| {
        decided_late(&mut check.asking(), local)
    })??;
    check.tokens.reservation_closed(unknown);
    if !check.tokens.sequence_ended(reservation.serial) && verdict != Verdict::Term {
        check.tokens.held_late(reservation.serial, held);
    }
    Ok(())
}
