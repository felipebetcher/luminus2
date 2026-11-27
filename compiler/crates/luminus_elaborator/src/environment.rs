//! The environment of a lambda (`language/syntax.md`, A lambda's
//! environment).
//!
//! A callee may take, beside a function binder, an environment for the
//! lambda it is given: a binder `Kept: tracked Type = _`, a value
//! `kept: Kept = _`, and a function binder whose type takes a `Kept`.
//! No name is read: a lambda is walked with an environment where a
//! binder of the type expected of it is of a type that is an unknown of a
//! `tracked` sort, left open once every other stage of its statement ran
//! (`functions.rs`, the lambda waits on it until then). That binder is
//! the environment.
//!
//! Inside the lambda, a token of the scope around is no capture: the
//! first use of one on a path, by its name or by the search, reserves a
//! name in front of the statement in work (`front::reserved`), and the
//! part of that name is the field of the environment binder that holds
//! the token, a step that waits on the type of the environment
//! (`walk.rs`, `Step::Kept`). Where the body ends, before its end meets
//! the result, the type is solved to the tuple of those tokens, in the
//! order of their first use, each field found where it is left out
//! (`= _`); that wakes each reserved part, walked where it stood. The
//! callee's `kept = _` waits on the same type and is found by the search,
//! field by field. So the lambda reads the tokens through its binder and
//! captures none, and the kernel judges the term as any other: the count
//! of the environment binder by its fields.
//!
//! A binding by a pattern opens its value as the last thing its statement
//! does: where the value's type waits, what the statement left open is
//! filled first, the lambda and its environment among it
//! (`statements.rs`), so `(t = a, o = b) = once(step = ...)` opens the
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

use luminus_kernel::{BinderPart, DefaultPart, Held as Holding, Local, Typed, Value};
use luminus_terms::{Class, Read as _, Unknown};

use crate::elaboration::{Elab, Elaborator, Stop};
use crate::walk::Step;

/// A lambda whose environment is in work: its node, the binder its body
/// reads the tokens of the scope around through, the unknown that binder
/// is of, how many lambdas were open in its body, where its reaches
/// begin in the log, and whether its type is solved.
pub(crate) struct EnvironmentInWork {
    node: luminus_syntax::Node,
    binder: Local,
    kept: Unknown,
    lambdas: usize,
    first: usize,
    closed: bool,
}

/// A token of the scope around read through an environment: the
/// unknown of the environment, the token, its type, and the name
/// reserved for it with the place of that name in the scope.
#[derive(Clone)]
pub(crate) struct Reached {
    kept: Unknown,
    local: Local,
    path: Vec<u32>,
    type_: Value,
    reserved: Option<(Local, usize)>,
}

/// The binder of a lambda that is its environment, where the type expected
/// has one: the first binder whose type is an unknown of a `tracked` sort.
pub(crate) fn binder(
    check: &mut Elaborator<'_>,
    telescope: &luminus_kernel::Telescope,
) -> Elab<Option<(usize, Unknown)>> {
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
    check: &mut Elaborator<'_>,
    node: luminus_syntax::Node,
    binder: Local,
    kept: Unknown,
) {
    let first = check.elaboration.logs.environments.len();
    let lambdas = check.lambdas_open();
    check.elaboration.context.push(EnvironmentInWork {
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
pub(crate) fn ends(check: &mut Elaborator<'_>) -> Elab<()> {
    let closed = closes(check);
    check.elaboration.context.pop::<EnvironmentInWork>();
    closed
}

/// The environment the walk reads the scope around through: the
/// innermost, where the innermost lambda open is its own and it is not
/// closed.
fn in_force(check: &Elaborator<'_>) -> Option<usize> {
    let (at, in_work) = check.elaboration.context.innermost::<EnvironmentInWork>()?;
    (in_work.lambdas == check.lambdas_open() && !in_work.closed).then_some(at)
}

/// Whether the search offers a token of the scope around the innermost
/// lambda: only through an environment, and not where a name reserved
/// for it stands in the scope, which the search finds as it is.
pub(crate) fn offers(check: &Elaborator<'_>, local: Local, path: &[u32]) -> bool {
    in_force(check).is_some() && reserved_here(check, local, path).is_none()
}

/// The name reserved for a token of the scope around that stands where
/// the walk is.
fn reserved_here(check: &Elaborator<'_>, local: Local, path: &[u32]) -> Option<Local> {
    let at = in_force(check)?;
    let first = check.elaboration.context.get::<EnvironmentInWork>(at).first;
    let scope = &check.elaboration.scope;
    check.elaboration.logs.environments[first..]
        .iter()
        .rev()
        .filter(|reached| reached.local == local && reached.path == path)
        .filter_map(|reached| reached.reserved)
        .find(|&(name, place)| {
            scope
                .get(place)
                .is_some_and(|entry| entry.local == Value::Local(name))
        })
        .map(|(name, _)| name)
}

/// A token of the scope around the innermost lambda as a part, where an
/// environment reads it: the name reserved for it where one stands, or a
/// new one. None where no environment is in force, or the local is no
/// token of the scope around.
pub(crate) fn through(
    check: &mut Elaborator<'_>,
    local: Local,
    path: &[u32],
    type_: Value,
) -> Elab<Option<Typed>> {
    if !check.made_outside_lambda(local) {
        return Ok(None);
    }
    let Some(at) = in_force(check) else {
        return Ok(None);
    };
    if let Some(name) = reserved_here(check, local, path) {
        return Ok(Some(check.variable(luminus_kernel::Fresh::NEW, name)?));
    }
    let (node, binder, kept, first) = {
        let in_work = check.elaboration.context.get::<EnvironmentInWork>(at);
        (in_work.node, in_work.binder, in_work.kept, in_work.first)
    };
    // The field of the token: its place among the tokens reached so far,
    // in the order of their first use.
    let mut fields: Vec<(Local, &[u32])> = Vec::new();
    for reached in &check.elaboration.logs.environments[first..] {
        if !fields
            .iter()
            .any(|&(other, other_path)| other == reached.local && other_path == reached.path)
        {
            fields.push((reached.local, &reached.path));
        }
    }
    let field = fields
        .iter()
        .position(|&(other, other_path)| other == local && other_path == path)
        .unwrap_or(fields.len()) as u32;
    let text = written_name(check, local, path);
    let depth = check.elaboration.scope.len();
    let step = Step::Kept {
        binder,
        field,
        text,
    };
    let expected = check.as_type(type_)?;
    let typed = crate::walk::postpone(
        check,
        step,
        Some(expected),
        kept,
        crate::elaboration::node(node),
    )?;
    // The name reserved stands at the end of the scope, where the walk
    // stands in a sequence.
    let reserved = (check.elaboration.scope.len() == depth + 1)
        .then(|| match check.elaboration.scope[depth].local {
            Value::Local(name) => Some((name, depth)),
            _ => None,
        })
        .flatten();
    check.elaboration.logs.environments.push(Reached {
        kept,
        local,
        path: path.to_vec(),
        type_,
        reserved,
    });
    Ok(Some(typed))
}

/// A name of the scope around the innermost lambda, read where it is
/// written: through the environment where it is a token.
pub(crate) fn named(check: &mut Elaborator<'_>, local: Local) -> Elab<Option<Typed>> {
    if in_force(check).is_none() || !check.made_outside_lambda(local) {
        return Ok(None);
    }
    let type_ = check.local_type(local);
    match check.held(None, type_, Holding::Linear)? {
        Holding::Tracked => through(check, local, &[], type_),
        _ => Ok(None),
    }
}

/// How a message names a token read through the environment: its name and
/// the fields read of it.
fn written_name(check: &Elaborator<'_>, local: Local, path: &[u32]) -> String {
    let mut text = check.elaboration.named_local(local).to_owned();
    for field in path {
        text.push('.');
        text.push_str(&field.to_string());
    }
    text
}

/// Closes the environment in force where the body of its lambda ends,
/// before the end meets the result: its type is solved to the tuple of
/// the tokens reached, in the order of their first use, each field found
/// where it is left out. Nothing where it is closed already.
pub(crate) fn closes(check: &mut Elaborator<'_>) -> Elab<()> {
    let Some(at) = in_force(check) else {
        return Ok(());
    };
    let (kept, first) = {
        let in_work = check.elaboration.context.get_mut::<EnvironmentInWork>(at);
        in_work.closed = true;
        (in_work.kept, in_work.first)
    };
    let mut fields: Vec<(Option<String>, Value)> = Vec::new();
    let mut seen: Vec<(Local, Vec<u32>)> = Vec::new();
    for at in first..check.elaboration.logs.environments.len() {
        let reached = check.elaboration.logs.environments[at].clone();
        if reached.kept != kept
            || seen
                .iter()
                .any(|(local, path)| *local == reached.local && *path == reached.path)
        {
            continue;
        }
        // A field is named as its token is, where that name is free.
        let name = match reached.path.is_empty() {
            true => Some(check.elaboration.named_local(reached.local).to_owned()).filter(|name| {
                name != "_" && !fields.iter().any(|(other, _)| other.as_ref() == Some(name))
            }),
            false => None,
        };
        fields.push((name, reached.type_));
        seen.push((reached.local, reached.path));
    }
    let depth = check.elaboration.scope.len();
    let tuple = crate::signatures::tuple_type_driven(
        check,
        fields.len(),
        |check, position, _| {
            let (name, type_) = fields[position].clone();
            let type_ = check.written_typed(type_)?;
            let name = name.map(|name| check.writer_mut().name(&name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark: None,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Found),
        |check, _, local| check.elaboration.enter(None, local),
    );
    check.elaboration.leave(depth);
    let tuple = tuple?;
    let value = check.value(&tuple)?;
    check.given_up(tuple);
    match check.writer().solution(kept) {
        // What the body gave solved it first: the two are one.
        Some(solution) => {
            let environment = check
                .entry_environment(kept)
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            let solved = check.evaluate(solution, environment)?;
            crate::unify::fits_or_waits(check, value, solved).map_err(Stop::from)
        }
        None => match check.solve_to(kept, value, None)? {
            Ok(()) => crate::unify::drain(check),
            Err(_) => Err(luminus_kernel::Wrong::Malformed.into()),
        },
    }
}
