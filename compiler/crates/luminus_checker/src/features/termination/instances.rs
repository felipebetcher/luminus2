//! Instances (`language/compilation.md`, Instances; `language/values.md`,
//! Constants and keys): a definition that runs has one body for each
//! value of its instance binders, its keys and its binders of a sort or a
//! family of types (`compile_time::chosen_type`), so the instances a cycle makes
//! have to be finitely many.
//!
//! **What a call hands on** (`Handed`): at a call of a function that
//! runs, the argument of each instance binder is read for the variables
//! it names. One that is a variable, or a piece of one (what
//! `mod.rs` reads as `Passed`), hands that variable on as it is:
//! a piece is smaller, and makes as many copies as the value has levels.
//! Any other variable it names, it grows from. A call of the cycle in
//! work carries what it hands on up in its answer, beside its arguments.
//!
//! **The block** (`grows`) joins what each definition that runs hands on
//! at the calls of its cycle into a graph whose nodes are the instance
//! binders, each by its definition and its position, and refuses an edge
//! that grows inside a strongly connected part: the binder would reach
//! itself again grown, and the copies would never end
//! (`InstanceGrows`). This is the finite closure of ECMA-335 II.9.2, the
//! check .NET makes of generic recursion; the kernel's `copies.rs` reads
//! it the same way.
//!
//! Time: for a call of the cycle, the weak head of each binder's type and
//! one walk of each instance argument's value, beside what `Passed`
//! costs; for the block, O(the calls of its cycles and what they hand on)
//! (Tarjan's walk, `luminus_structures::strongly_connected`). Space: one
//! entry for each variable an instance argument names.

use luminus_rules::Refusal;
use luminus_rules::{InRun, waits};
use luminus_structures::{Map, strongly_connected};
use luminus_terms::{Form, Kind, Kinded, Member, Term};

use crate::World;
use crate::compile_time::chosen_type;
use crate::features::Here;
use crate::features::termination::{Callee, Passed};
use crate::values::{Closure, Node, Value};
use crate::world::{Typed, Wrong};

/// A variable the argument of an instance binder names, by its level;
/// the binder, by its position; and whether the argument grows from the
/// variable, or is it or a piece of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Handed {
    from: u32,
    to: u32,
    grows: bool,
}

/// What a call of a function of the type `function_type` hands on to its
/// instance binders: `arguments`, each of which is `passed`. None where
/// the function does not run.
#[waits]
pub(crate) fn handed<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    function_type: Value,
    arguments: &'a [Value],
    passed: &'w [&'w Passed],
) -> Result<Box<[Handed]>, Refusal> {
    let world = here.world;
    let refuse = move |wrong| here.refuse(wrong);
    let function_type = here.weak_head(function_type).await.map_err(refuse)?;
    let Node::FunctionType { kind, closure } = world.store.node(function_type) else {
        return Ok(Box::default());
    };
    if here.reader().kind(kind).await.map_err(refuse)? != Kind::Runs {
        return Ok(Box::default());
    }
    let reader = here.reader();
    let mut handed: &[Handed] = &[];
    for index in 0..arguments.len() {
        let argument = arguments[index];
        let instance = key(world, closure, index) || {
            let type_ = reader
                .binder_type(closure, &arguments[..index])
                .await
                .map_err(refuse)?;
            chosen_type(here.reader(), type_)
                .await
                .map_err(|wrong| here.refuse(wrong))?
        };
        if !instance {
            continue;
        }
        let to = index as u32;
        let itself = here.freeze_each(
            passed
                .get(index)
                .into_iter()
                .flat_map(|passed| passed.levels()),
        );
        for &from in itself {
            handed = here.with(
                handed,
                Handed {
                    from,
                    to,
                    grows: false,
                },
            );
        }
        for from in world.named(argument).await.map_err(refuse)? {
            if !itself.contains(&from) {
                handed = here.with(
                    handed,
                    Handed {
                        from,
                        to,
                        grows: true,
                    },
                );
            }
        }
    }
    Ok(handed.into())
}

/// Whether the binder `index` of the function type of `closure` is
/// written a key.
fn key(world: &World<'_>, closure: Closure, index: usize) -> bool {
    match world.source(closure.source).form(closure.term) {
        Form::FunctionType { binders, .. } if index < binders.len() => binders.get(index).constant,
        _ => false,
    }
}

/// Refuses an instance binder of a definition that runs that grows
/// around a cycle of the block: `bodies` are the definitions, each with
/// its body, in the source its terms are in, and the body's answer, in
/// the order of the block.
pub(crate) fn grows(
    world: &World<'_>,
    bodies: &[(Member, (crate::values::Source, Term), Typed)],
) -> Result<(), Refusal> {
    let mut binders: Map<(Member, u32), usize> = Map::default();
    let mut node = |binder: (Member, u32)| {
        let count = binders.len();
        *binders.entry(binder).or_insert(count)
    };
    // Each edge, with whether it grows and the definition whose call
    // makes it.
    let mut edges: Vec<(usize, usize, bool, Member)> = Vec::new();
    for &(caller, (source, body), typed) in bodies {
        let Form::Function {
            kind: Kinded::Is(Kind::Runs),
            binders: parameters,
            ..
        } = world.source(source).form(body)
        else {
            continue;
        };
        let parameters = parameters.len() as u32;
        world
            .each_call(
                world.answer(typed).ends.reached,
                false,
                |callee, _, handed, _| {
                    let Callee::Member(callee) = callee else {
                        return Ok(());
                    };
                    for handed in handed.iter().filter(|handed| handed.from < parameters) {
                        let from = node((caller, handed.from));
                        let to = node((callee, handed.to));
                        edges.push((from, to, handed.grows, caller));
                    }
                    Ok(())
                },
            )
            .map_err(|wrong| world.member_fault(caller, wrong))?;
    }
    let mut out = vec![Vec::new(); binders.len()];
    for &(from, to, _, _) in &edges {
        out[from].push(to);
    }
    let mut part = vec![0; binders.len()];
    for (number, members) in strongly_connected(&out).into_iter().enumerate() {
        for binder in members {
            part[binder] = number;
        }
    }
    match edges
        .iter()
        .find(|(from, to, grows, _)| *grows && part[*from] == part[*to])
    {
        Some(&(_, _, _, caller)) => Err(world.member_fault(caller, Wrong::InstanceGrows)),
        None => Ok(()),
    }
}
