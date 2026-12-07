//! The environment of a lambda (`language/syntax.md`, A lambda's
//! environment).
//!
//! A callee may take, beside a function binder, an environment for the
//! lambda it is given: a binder `Kept: tracked Type = _`, a value
//! `kept: Kept = _`, and a function binder whose type takes a `Kept`.
//! No name is read: a lambda is walked with an environment where a
//! binder of the type expected of it is of a type that is an unknown of a
//! `tracked` sort, left open once every other stage of its statement ran
//! (`function.rs`, the lambda waits on it until then). That binder is
//! the environment.
//!
//! Inside the lambda, a token of the scope around is no capture: the
//! first use of one on a path, by its name or by the search, reserves a
//! name in front of the statement in work (`in_front::reserved`), and the
//! part of that name is the field of the environment binder that holds
//! the token, a step that waits on the type of the environment
//! (`luminus_checker_tokens`, `waiting.rs`, `TokensStep::Kept`). The
//! result is part of the body: a field it leaves out, found by the search,
//! reaches a token of the scope around as the body does. So the type is
//! solved once the walk of the body is done, its result whole, to the
//! tuple of those tokens, in the order of their first use, each field
//! found where it is left out (`= _`); that wakes each reserved part,
//! walked where it stood. An end with no value whose type holds the
//! environment's own, a result that gives the environment back, whole or
//! as a field, cannot be built before that type is known: it waits on it (`steps.rs`,
//! `Step::End`) and is taken up where it stood once the type is solved,
//! so its fields are found among the tokens the body holds. The
//! callee's `kept = _` waits on the same type and is found by the search,
//! field by field. So the lambda reads the tokens through its binder and
//! captures none, and the rules judge the term as any other: the count
//! of the environment binder by its fields.
//!
//! A binding by a pattern opens its value as the last thing its statement
//! does: where the value's type waits, what the statement left open is
//! filled first, the lambda and its environment among it
//! (`block.rs`), so `(t = a, o = b) = once(step = ...)` opens the
//! tuple of the tokens the body used. Its fields are found where left
//! out, so the pattern names them.
//!
//! This is closure conversion with an explicit environment. rustc types a
//! closure's captures as an inference variable that the analysis of its
//! body fills, in the order of first mention, and the body reads them
//! through the environment parameter (`rustc_hir_typeck/src/upvar.rs`,
//! `closure.rs`; `rustc_mir_build`, `insert_upvar_arg`). Here the
//! environment is a binder the callee declares, and only tokens go in it:
//! what is erased is captured as it is.
//!
//! Time: for each use of a token of the scope around, O(the tokens
//! reached so far through the environment); the tuple once, O(the
//! tokens). Space: one entry of the log for each use.

use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_tokens::in_front::EnvironmentInWork;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::terms::{Class, Read as _, Unknown};
use luminus_rules::{BinderPart, DefaultPart, Held as Holding, Local, Typed, Value};

use crate::walk::root::Walking;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_tokens::in_front::{in_force, through};

/// The binder of a lambda that is its environment, where the type expected
/// has one: the first binder whose type is an unknown of a `tracked` sort.
// tidy(as_it_stands): the sort the callee declares the type of a lambda's environment at (`Kept:
// tracked Type = _`), as written: a sort not known is no such declaration, and the binder is walked
// as any other
pub(super) fn binder(
    check: &mut Walking<'_>,
    telescope: &luminus_rules::Telescope,
) -> Stopping<Option<(usize, Unknown)>> {
    let Some((position, unknown)) = check.typing().open_binder(telescope)? else {
        return Ok(None);
    };
    let position = position - telescope.given() as usize;
    let Some(sort) = check.checker.rules.converting().entry_type(unknown) else {
        return Ok(None);
    };
    // The sort the callee declares the type at (`Kept: tracked Type =
    // _`), as written: a sort not known is no such declaration.
    Ok(
        match check
            .checker
            .rules
            .converting()
            .weak_head(sort)?
            .as_it_stands()
            .sort_parts()
        {
            Some((Some(Class::Tracked), _)) => Some((position, unknown)),
            Some(_) | None => None,
        },
    )
}

/// Walks the body of a lambda with its environment open, and closes it
/// once the body ends, where its type is not solved yet, on every path.
pub(super) fn within<'s, T>(
    check: &mut Walking<'s>,
    (node, binder, kept): (luminus_reduced::Node, Local, Unknown),
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Stopping<T> {
    let first = check.tokens.environments().len();
    let lambdas = check.checker.rules.count_kept().lambdas_open();
    let environment = EnvironmentInWork {
        node,
        binder,
        kept,
        lambdas,
        first,
        closed: false,
    };
    let (_, (walked, closed)) =
        luminus_checker_tokens::view::framed(check, environment, |check| {
            let walked = walk(check);
            (walked, closes(check))
        })?;
    let walked = walked?;
    closed?;
    Ok(walked)
}

/// A name of the scope around the innermost lambda, read where it is
/// written: through the environment where it is a token.
pub(crate) fn named(check: &mut Walking<'_>, local: Local) -> Stopping<Option<Typed>> {
    if in_force(&check.tokens()).is_none()
        || !check.checker.rules.count_kept().made_outside_lambda(local)
    {
        return Ok(None);
    }
    let type_ = check.checker.rules.local_type(local);
    match check
        .checker
        .rules
        .converting()
        .held(None, type_, Holding::Linear)?
    {
        Holding::Tracked => through(&mut check.tokens(), local, &[], type_),
        Holding::Free | Holding::Linear | Holding::Ghost => Ok(None),
    }
}

/// The unknown of the environment in force, where a type holds it: an
/// end of that type gives the environment back, whole or as a field, and
/// waits for it to close. O(the type), where an environment is in force.
pub(crate) fn awaited(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    type_: Value,
) -> Stopping<Option<Unknown>> {
    let Some(at) = in_force(&check.tokens()) else {
        return Ok(None);
    };
    let kept = check
        .tokens
        .token_frames()
        .get::<EnvironmentInWork>(at)
        .kept;
    let held = check.checker.rules.converting().unknowns_left(type_)?;
    Ok(held.contains(&kept).then_some(kept))
}

/// Closes the environment in force once the walk of the body of its
/// lambda is done, its result whole: its type is solved to the tuple of
/// the tokens reached, in the order of their first use, each field found
/// where it is left out. Nothing where it is closed already.
fn closes(check: &mut Walking<'_>) -> Stopping<()> {
    let Some(at) = in_force(&check.tokens()) else {
        return Ok(());
    };
    let (kept, first) = {
        check
            .tokens
            .change_frame::<EnvironmentInWork, _>(at, |in_work| {
                let before = std::mem::replace(&mut in_work.closed, true);
                (
                    (in_work.kept, in_work.first),
                    Box::new(move |in_work| in_work.closed = before),
                )
            })
    };
    let mut fields: Vec<(Option<String>, Value)> = Vec::new();
    let mut seen: Vec<(Local, Vec<u32>)> = Vec::new();
    for at in first..check.tokens.environments().len() {
        let reached = check.tokens.environments()[at].clone();
        if reached.kept != kept
            || seen
                .iter()
                .any(|(local, path)| *local == reached.local && *path == reached.path)
        {
            continue;
        }
        // A field is named as its token is, where that name is free.
        let name = match reached.path.is_empty() {
            true => {
                Some(check.checker.scope.named_local(reached.local).to_owned()).filter(|name| {
                    name != "_" && !fields.iter().any(|(other, _)| other.as_ref() == Some(name))
                })
            }
            false => None,
        };
        fields.push((name, reached.type_));
        seen.push((reached.local, reached.path));
    }
    let tuple = luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        fields.len(),
        |check, position, _| {
            let (name, type_) = fields[position].clone();
            let type_ = check.checker.rules.writing().written_typed(type_)?;
            let name = name.map(|name| check.checker.rules.name(&name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark: None,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Found),
        |check, _, local| check.checker.scope.enter(None, local),
    );
    let tuple = tuple?;
    let value = check.typing().value(&tuple)?;
    check.typing().given_up(tuple);
    match check.checker.rules.writer().solution(kept) {
        // What the body gave solved it first: the two are one.
        Some(solution) => {
            let environment = check
                .checker
                .rules
                .entry_environment(kept)
                .ok_or(luminus_rules::Wrong::malformed())?;
            let solved = check.checker.rules.evaluate(solution, environment)?;
            luminus_checker_asking::unify::fits_or_waits(&mut check.asking(), value, solved)
                .map_err(Stop::from)
        }
        None => {
            check
                .checker
                .rules
                .writing()
                .solve_to(kept, value, None)?
                .map_err(luminus_checker_state::checker::escaped)?;
            crate::walk::steps::drain(check)
        }
    }
}
