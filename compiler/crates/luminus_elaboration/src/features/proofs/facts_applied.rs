//! A fact of function type at the parts its result matches
//! (`language/proofs.md`, Depth, `Objective`, No size; `language/theory.md`,
//! What a type is made of): a hypothesis `function (x1: X1, .., xk: Xk)
//! -> J(P)`, with `J` a judgment read off a type, holds `J` at each part of
//! the type a goal judges that `P` matches, its binders as unknowns.
//!
//! - **Whoever searches leaves the instance.** The search finds the value
//!   of each binder; the goal is given the fact applied to them, a
//!   hypothesis `J(P[v])` written with its proof (`decided.rs`,
//!   `Hypothesis::Given`). The checker checks the application, and its walk
//!   reads the hypothesis as any fact at the part: it matches nothing.
//! - **The parts** are those of the judged type as it is written, nothing
//!   opened: the type, the arguments of an application, of a former or of
//!   a constructor, and the types of the binders of a tuple type or a
//!   function type that name no binder of it, each once. A part only an
//!   unfolding shows is not met.
//! - **The match** is first-order and reads the pattern as it is written:
//!   a binder matches the part it meets first and converts with it after;
//!   a value that names no binder converts with the part; two applications
//!   of one head, or of one former or constructor, match argument by
//!   argument. Anything else does not match. A fact some binder of which
//!   the match does not reach, as a premise, is not applied.
//!
//! Time: for each fact of function type in scope, the opening of its
//! binders, and for each part, a match of O(the nodes of the pattern)
//! steps, each a comparison where a binder is met again or a value names
//! none. Space: the parts and the hypotheses found.

use luminus_checker::{Comparison, Elimination, Head, Node, Reader, Value, Wrong, judgment_goal};
use luminus_rules::{Array, Hole, Refusal, indices, region, waits};
use luminus_structures::Identity;
use luminus_terms::Term;

use crate::Elaborating;
use crate::features::proofs::decided::Hypothesis;
use crate::features::proofs::hypothesis::{Met, met_in_scope};
use crate::holes::HoleDescription;

/// The facts of function type in scope where `hole` stands, applied at
/// each part of the type `goal` judges that their result matches, each a
/// hypothesis written with its proof; none where `goal` is no judgment.
/// `refined` says which places of the scope are written through.
#[waits]
pub(crate) fn applied<'w, 'b>(
    world: &'w Elaborating<'b>,
    (cell, hole): (Hole, HoleDescription),
    (goal, refined): (Value, Array<bool>),
) -> Result<Array<Hypothesis>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let reader = Reader::of(checker, under).in_run(region().await);
    let store = reader.store();
    let depth = reader.depth;
    let mut found: Array<Hypothesis> = Array::new();
    let Some((judgment, judged)) = judgment_goal(reader, goal).await.map_err(fault)? else {
        return Ok(found);
    };
    let met = met_in_scope(world, (hole, Met::Everything)).await?;
    let parts = parts(world, reader, judged).await.map_err(fault)?;
    let Some((writing, inversion)) =
        crate::features::proofs::closure::writer_at(world, reader, (cell, refined))
    else {
        return Ok(found);
    };
    for at in indices(0..met.len()) {
        let (fact, type_, _) = met.read(world)[at];
        let head = reader.weak_head(type_).await.map_err(fault)?;
        let Node::FunctionType { closure, .. } = store.node(head) else {
            continue;
        };
        // The binders opened, each a new variable after the scope.
        let count = reader.binders(closure) as u32;
        let mut inner = reader;
        let mut variables: Array<Value> = Array::new();
        for _ in 0..count {
            let before = reader.region.freeze(variables.read(world));
            let type_ = inner.binder_type(closure, before).await.map_err(fault)?;
            variables = variables.with(store.variable(inner.depth), world);
            inner = Reader {
                context: checker.bind(inner.context, type_, None),
                depth: inner.depth + 1,
                ..inner
            };
        }
        let all = reader.region.freeze(variables.read(world));
        let result = inner.result(closure, all).await.map_err(fault)?;
        let Some((stated, pattern)) = judgment_goal(inner, result).await.map_err(fault)? else {
            continue;
        };
        if !judgment.answered_by(stated) {
            continue;
        }
        for part in indices(0..parts.len()) {
            let part = parts.read(world)[part];
            let Some(values) = matched(world, inner, (pattern, part), (depth, count))
                .await
                .map_err(fault)?
            else {
                continue;
            };
            let values = reader.region.freeze(values.read(world));
            let instance = reader.result(closure, values).await.map_err(fault)?;
            let mut arguments: Array<Term> = Array::new();
            for at in indices(0..values.len()) {
                match writing
                    .rename(values[at], inversion.under(depth))
                    .await
                    .map_err(fault)?
                {
                    Ok(term) => arguments = arguments.with(term, world),
                    Err(_) => break,
                }
            }
            if arguments.len() != values.len() {
                continue;
            }
            let proof = checker.growing().application(fact, arguments.read(world));
            found = found.with(Hypothesis::Given(proof, instance), world);
        }
    }
    Ok(found)
}

/// The parts of `type_` as it is written, read where `reader` reads, each
/// once, the type first: the arguments of an application, of a former or
/// of a constructor, and the types of the binders of a tuple type or a
/// function type that name no binder of it. O(the nodes met).
#[waits]
fn parts<'w, 'b>(
    world: &'w Elaborating<'b>,
    reader: Reader<'w, 'b>,
    type_: Value,
) -> Result<Array<Value>, Wrong> {
    let store = reader.store();
    let depth = reader.depth;
    let mut found: Array<Value> = Array::new();
    let mut pending: Array<Value> = Array::of([type_], world);
    while let Some(&value) = pending.read(world).last() {
        pending = pending.prefix(pending.len() - 1);
        let read = reader.holes_read(value).await?;
        if found
            .read(world)
            .iter()
            .any(|met| met.identical(&read.value()))
        {
            continue;
        }
        found = found.with(read.value(), world);
        match store.node(read) {
            Node::Rigid { arguments, .. } => {
                pending = pending.extended(store.list(arguments).iter().copied(), world);
            }
            Node::Waits { spine, .. } => {
                for elimination in store.eliminations(spine) {
                    if let Elimination::Apply(arguments) = elimination {
                        pending = pending.extended(store.list(arguments).iter().copied(), world);
                    }
                }
            }
            Node::TupleType(closure) | Node::FunctionType { closure, .. } => {
                let count = reader.binders(closure) as u32;
                let variables = reader.region.freeze(
                    &(depth..depth + count)
                        .map(|level| store.variable(level))
                        .collect::<Vec<Value>>(),
                );
                for at in 0..count as usize {
                    let binder = reader.binder_type(closure, &variables[..at]).await?;
                    let outside = reader
                        .world
                        .named(binder)
                        .await?
                        .iter()
                        .all(|&level| level < depth);
                    if outside {
                        pending = pending.with(binder, world);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(found)
}

/// The values of the `count` binders after the first `depth` variables
/// that make `pattern`, read where `reader` reads them, match `part`, read
/// at `depth`; none where it does not match, or leaves a binder unmet.
#[waits]
fn matched<'w, 'b>(
    world: &'w Elaborating<'b>,
    reader: Reader<'w, 'b>,
    (pattern, part): (Value, Value),
    (depth, count): (u32, u32),
) -> Result<Option<Array<Value>>, Wrong> {
    let store = reader.store();
    let inner = reader.depth;
    let mut met: Array<Option<Value>> = Array::of((0..count).map(|_| None), world);
    let mut pending: Array<(Value, Value)> = Array::of([(pattern, part)], world);
    while let Some(&(pattern, part)) = pending.read(world).last() {
        pending = pending.prefix(pending.len() - 1);
        let pattern = reader.holes_read(pattern).await?;
        if let Some(level) = store.variable_level(pattern)
            && level >= depth
        {
            let binder = (level - depth) as usize;
            match met.read(world)[binder] {
                Some(before) => {
                    if !reader
                        .compare(inner, before, part, Comparison::Same)
                        .await?
                    {
                        return Ok(None);
                    }
                }
                None => {
                    met = Array::of(
                        met.read(world)
                            .iter()
                            .enumerate()
                            .map(|(at, &value)| if at == binder { Some(part) } else { value }),
                        world,
                    );
                }
            }
            continue;
        }
        let outside = reader
            .world
            .named(pattern.value())
            .await?
            .iter()
            .all(|&level| level < depth);
        if outside {
            if !reader
                .compare(inner, pattern.value(), part, Comparison::Same)
                .await?
            {
                return Ok(None);
            }
            continue;
        }
        let part = reader.holes_read(part).await?;
        let pairs = match (store.node(pattern), store.node(part)) {
            (
                Node::Rigid {
                    global,
                    instance,
                    arguments,
                },
                Node::Rigid {
                    global: other,
                    instance: other_instance,
                    arguments: others,
                },
            ) if global.identical(&other) && instance.identical(&other_instance) => {
                zipped(store.list(arguments), store.list(others))
            }
            (
                Node::Waits { head, spine },
                Node::Waits {
                    head: other,
                    spine: others,
                },
            ) if same_head(head, other) => {
                let (eliminations, others) =
                    (store.eliminations(spine), store.eliminations(others));
                if eliminations.len() != others.len() {
                    return Ok(None);
                }
                let mut pairs = Vec::new();
                for (elimination, other) in eliminations.iter().zip(&others) {
                    let (Elimination::Apply(arguments), Elimination::Apply(others)) =
                        (elimination, other)
                    else {
                        return Ok(None);
                    };
                    match zipped(store.list(*arguments), store.list(*others)) {
                        Some(zipped) => pairs.extend(zipped),
                        None => return Ok(None),
                    }
                }
                Some(pairs)
            }
            _ => None,
        };
        let Some(pairs) = pairs else {
            return Ok(None);
        };
        pending = pending.extended(pairs, world);
    }
    let values: Option<Vec<Value>> = met.read(world).iter().copied().collect();
    Ok(values.map(|values| Array::of(values, world)))
}

/// The pairs of the arguments of two applications, where they are as
/// many.
fn zipped(arguments: &[Value], others: &[Value]) -> Option<Vec<(Value, Value)>> {
    (arguments.len() == others.len()).then(|| {
        arguments
            .iter()
            .copied()
            .zip(others.iter().copied())
            .collect()
    })
}

/// Whether two heads are one: one variable, or one member under one
/// instance.
fn same_head(head: Head, other: Head) -> bool {
    match (head, other) {
        (Head::Variable(level), Head::Variable(other)) => level == other,
        (Head::Global(global, instance), Head::Global(other, other_instance)) => {
            global.identical(&other) && instance.identical(&other_instance)
        }
        _ => false,
    }
}
