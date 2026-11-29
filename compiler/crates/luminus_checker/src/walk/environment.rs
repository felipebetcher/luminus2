//! The environment of a lambda (`language/syntax.md`, A lambda's
//! environment).
//!
//! A callee may take, beside a function binder, an environment for the
//! lambda it is given: a binder `Kept: tracked Type = _`, a value
//! `kept: Kept = _`, and a function binder whose type takes a `Kept`.
//! No name is read: a lambda is walked with an environment where a
//! binder of the type expected of it is of a type that is an unknown of a
//! `tracked` sort, left open once every other stage of its statement ran
//! (`walk/functions.rs`, the lambda waits on it until then). That binder is
//! the environment.
//!
//! Inside the lambda, a token of the scope around is no capture: the
//! first use of one on a path, by its name or by the search, reserves a
//! name in front of the statement in work (`in_front::reserved`), and the
//! part of that name is the field of the environment binder that holds
//! the token, a step that waits on the type of the environment
//! (`walk/steps.rs`, `Step::Kept`). Where the body ends, before its end meets
//! the result, the type is solved to the tuple of those tokens, in the
//! order of their first use, each field found where it is left out
//! (`= _`); that wakes each reserved part, walked where it stood. The
//! callee's `kept = _` waits on the same type and is found by the search,
//! field by field. So the lambda reads the tokens through its binder and
//! captures none, and the rules judge the term as any other: the count
//! of the environment binder by its fields.
//!
//! A binding by a pattern opens its value as the last thing its statement
//! does: where the value's type waits, what the statement left open is
//! filled first, the lambda and its environment among it
//! (`walk/statements.rs`), so `(t = a, o = b) = once(step = ...)` opens the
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

use luminus_rules::terms::{Class, Read as _, Unknown};
use luminus_rules::{BinderPart, DefaultPart, Held as Holding, Local, Typed, Value};

use crate::state::checker::{Stop, Stopping};
use crate::tokens::in_front::{in_force, through};
use crate::walk::layer::Walking;

/// A lambda whose environment is in work: its node, the binder its body
/// reads the tokens of the scope around through, the unknown that binder
/// is of, how many lambdas were open in its body, where its reaches
/// begin in the log, and whether its type is solved.
pub(crate) struct EnvironmentInWork {
    pub(crate) node: luminus_syntax::Node,
    pub(crate) binder: Local,
    pub(crate) kept: Unknown,
    pub(crate) lambdas: usize,
    pub(crate) first: usize,
    pub(crate) closed: bool,
}

/// A token of the scope around read through an environment: the
/// unknown of the environment, the token, its type, and the name
/// reserved for it with the place of that name in the scope.
#[derive(Clone)]
pub(crate) struct Reached {
    pub(crate) kept: Unknown,
    pub(crate) local: Local,
    pub(crate) path: Vec<u32>,
    pub(crate) type_: Value,
    pub(crate) reserved: Option<(Local, usize)>,
}

/// The binder of a lambda that is its environment, where the type expected
/// has one: the first binder whose type is an unknown of a `tracked` sort.
pub(crate) fn binder(
    check: &mut Walking<'_>,
    telescope: &luminus_rules::Telescope,
) -> Stopping<Option<(usize, Unknown)>> {
    let Some((position, unknown)) = check.open_binder(telescope)? else {
        return Ok(None);
    };
    let position = position - telescope.given() as usize;
    let Some(sort) = check.entry_type(unknown) else {
        return Ok(None);
    };
    Ok(match check.weak_head(sort)? {
        Value::Sort(Some(Class::Tracked), _) => Some((position, unknown)),
        _ => None,
    })
}

/// Opens the environment of a lambda whose body is walked next.
pub(crate) fn begins(
    check: &mut Walking<'_>,
    node: luminus_syntax::Node,
    binder: Local,
    kept: Unknown,
) {
    let first = check.below.logs.environments.len();
    let lambdas = check.lambdas_open();
    check.state.context_mut().push(EnvironmentInWork {
        node,
        binder,
        kept,
        lambdas,
        first,
        closed: false,
    });
}

/// Closes the environment of the lambda whose body ended, where its type
/// is not solved yet.
pub(crate) fn ends(check: &mut Walking<'_>) -> Stopping<()> {
    let closed = closes(check);
    check.state.context_mut().pop::<EnvironmentInWork>()?;
    closed
}

/// A name of the scope around the innermost lambda, read where it is
/// written: through the environment where it is a token.
pub(crate) fn named(check: &mut Walking<'_>, local: Local) -> Stopping<Option<Typed>> {
    if in_force(check).is_none() || !check.made_outside_lambda(local) {
        return Ok(None);
    }
    let type_ = check.local_type(local);
    match check.held(None, type_, Holding::Linear)? {
        Holding::Tracked => through(check, local, &[], type_),
        _ => Ok(None),
    }
}

/// Closes the environment in force where the body of its lambda ends,
/// before the end meets the result: its type is solved to the tuple of
/// the tokens reached, in the order of their first use, each field found
/// where it is left out. Nothing where it is closed already.
pub(crate) fn closes(check: &mut Walking<'_>) -> Stopping<()> {
    let Some(at) = in_force(check) else {
        return Ok(());
    };
    let (kept, first) = {
        check
            .state
            .context_mut()
            .change::<EnvironmentInWork, _>(at, |in_work| {
                let before = std::mem::replace(&mut in_work.closed, true);
                (
                    (in_work.kept, in_work.first),
                    Box::new(move |in_work| in_work.closed = before),
                )
            })
    };
    let mut fields: Vec<(Option<String>, Value)> = Vec::new();
    let mut seen: Vec<(Local, Vec<u32>)> = Vec::new();
    for at in first..check.below.logs.environments.len() {
        let reached = check.below.logs.environments[at].clone();
        if reached.kept != kept
            || seen
                .iter()
                .any(|(local, path)| *local == reached.local && *path == reached.path)
        {
            continue;
        }
        // A field is named as its token is, where that name is free.
        let name = match reached.path.is_empty() {
            true => Some(check.state.named_local(reached.local).to_owned()).filter(|name| {
                name != "_" && !fields.iter().any(|(other, _)| other.as_ref() == Some(name))
            }),
            false => None,
        };
        fields.push((name, reached.type_));
        seen.push((reached.local, reached.path));
    }
    let tuple = crate::asking::function_drivers::tuple_type_driven(
        check,
        fields.len(),
        |check, position, _| {
            let (name, type_) = fields[position].clone();
            let type_ = check.written_typed(type_)?;
            let name = name.map(|name| check.rules.name(&name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark: None,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Found),
        |check, _, local| check.state.enter(None, local),
    );
    let tuple = tuple?;
    let value = check.value(&tuple)?;
    check.given_up(tuple);
    match check.writer().solution(kept) {
        // What the body gave solved it first: the two are one.
        Some(solution) => {
            let environment = check
                .entry_environment(kept)
                .ok_or(luminus_rules::Wrong::Malformed)?;
            let solved = check.evaluate(solution, environment)?;
            crate::asking::unify::fits_or_waits(check, value, solved).map_err(Stop::from)
        }
        None => match check.solve_to(kept, value, None)? {
            Ok(()) => crate::walk::steps::drain(check),
            Err(_) => Err(luminus_rules::Wrong::Malformed.into()),
        },
    }
}
