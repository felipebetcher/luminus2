//! Instances (`language/compilation.md`, Instances; `language/values.md`,
//! Constants and keys): a definition that runs has one body for each
//! value of its instance binders, its keys and its binders of a sort or a
//! family of types (`constants::chosen`), so the instances a cycle makes
//! have to be finitely many.
//!
//! **What a call hands on** (`Handed`): at a call of a function that
//! runs, the argument of each instance binder is read for the variables
//! it names. One that is a variable, or a piece of one (what
//! `termination.rs` reads as `Passed`), hands that variable on as it is:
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
use luminus_structures::{Map, Set, strongly_connected};
use luminus_terms::{Form, Kind, Kinded, Member, Read, Term};

use crate::World;
use crate::evaluate::{Budget, Work};
use crate::features::Here;
use crate::features::constants;
use crate::features::termination::{Callee, Passed};
use crate::values::{Closure, Elimination, Head, Node, Value};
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
pub(crate) fn handed(
    here: Here<'_, '_>,
    budget: &mut Budget,
    function_type: Value,
    arguments: &[Value],
    passed: &[Passed],
) -> Result<Box<[Handed]>, Refusal> {
    let world = here.world;
    let Node::FunctionType {
        kind: Kind::Runs,
        closure,
    } = world.store.node(function_type)
    else {
        return Ok(Box::default());
    };
    let refuse = |wrong| here.refuse(wrong);
    let reader = here.reader();
    let mut handed = Vec::new();
    for (index, &argument) in arguments.iter().enumerate() {
        let instance = key(world, closure, index) || {
            let type_ = reader
                .binder_type(&mut budget.work(), closure, &arguments[..index])
                .map_err(refuse)?;
            constants::chosen(here, budget, here.asked.context, type_)?
        };
        if !instance {
            continue;
        }
        let to = index as u32;
        let itself: Vec<u32> = passed
            .get(index)
            .map(|passed| passed.levels().collect())
            .unwrap_or_default();
        for &from in &itself {
            handed.push(Handed {
                from,
                to,
                grows: false,
            });
        }
        for from in named(world, &mut budget.work(), argument).map_err(refuse)? {
            if !itself.contains(&from) {
                handed.push(Handed {
                    from,
                    to,
                    grows: true,
                });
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

/// The variables `value` names, by level, read as it stands: nothing is
/// computed, so what a value names is what was written into it. A loop
/// over a stack of the values still to read, each read once.
fn named(world: &World<'_>, work: &mut Work<'_>, value: Value) -> Result<Vec<u32>, Wrong> {
    let store = &world.store;
    let mut levels = Vec::new();
    let mut seen: Set<Value> = Set::default();
    let mut stack = vec![value];
    let in_closure = |closure: Closure, before: u32, stack: &mut Vec<Value>| -> Result<(), Wrong> {
        let range = world.source(closure.source).free_range(closure.term) + before;
        for index in 0..range {
            stack.push(
                store
                    .lookup(closure.environment, index)
                    .ok_or(Wrong::Malformed)?,
            );
        }
        Ok(())
    };
    while let Some(value) = stack.pop() {
        if !seen.insert(value) {
            continue;
        }
        work.step()?;
        match store.node(value) {
            Node::FunctionType { closure, .. }
            | Node::Function { closure, .. }
            | Node::TupleType(closure) => in_closure(closure, 0, &mut stack)?,
            Node::Tuple(values)
            | Node::Rigid {
                arguments: values, ..
            } => stack.extend_from_slice(store.list(values)),
            Node::Offset { rest, .. } => stack.push(rest),
            Node::Waits { head, spine } => {
                match head {
                    Head::Variable(level) => levels.push(level),
                    Head::Global(..) => {}
                    Head::Join(statement) => {
                        let statement = store.statement_closure(statement);
                        in_closure(statement.closure, statement.before, &mut stack)?;
                    }
                    Head::Cast(cast) => stack.extend([cast.from, cast.to, cast.value]),
                    Head::Repeated(closure) => in_closure(closure, 0, &mut stack)?,
                }
                for elimination in store.eliminations(spine) {
                    match elimination {
                        Elimination::Apply(values) => stack.extend_from_slice(store.list(values)),
                        Elimination::Project(_) | Elimination::Field { .. } => {}
                        Elimination::Match(closure) => in_closure(closure, 0, &mut stack)?,
                        Elimination::Take(statement) => {
                            let statement = store.statement_closure(statement);
                            in_closure(statement.closure, statement.before, &mut stack)?;
                        }
                    }
                }
            }
            // A sort, a proof, a number and a function no term writes
            // name nothing that is chosen.
            Node::Sort { .. }
            | Node::Proof { .. }
            | Node::Ap { .. }
            | Node::Family(_)
            | Node::Natural { .. }
            | Node::Word { .. } => {}
        }
    }
    Ok(levels)
}

/// Refuses an instance binder of a definition that runs that grows
/// around a cycle of the block: `bodies` are the definitions, each with
/// its body and the body's answer, in the order of the block.
pub(crate) fn grows(world: &World<'_>, bodies: &[(Member, Term, Typed)]) -> Result<(), Refusal> {
    let mut binders: Map<(Member, u32), usize> = Map::default();
    let mut node = |binder: (Member, u32)| {
        let count = binders.len();
        *binders.entry(binder).or_insert(count)
    };
    // Each edge, with whether it grows and the definition whose call
    // makes it.
    let mut edges: Vec<(usize, usize, bool, Member)> = Vec::new();
    for &(caller, body, typed) in bodies {
        let Form::Function {
            kind: Kinded::Is(Kind::Runs),
            binders: parameters,
            ..
        } = world.block.form(body)
        else {
            continue;
        };
        let parameters = parameters.len() as u32;
        world
            .each_call(world.answer(typed).reached, false, |callee, _, handed| {
                let Callee::Member(callee) = callee else {
                    return Ok(());
                };
                for handed in handed.iter().filter(|handed| handed.from < parameters) {
                    let from = node((caller, handed.from));
                    let to = node((callee, handed.to));
                    edges.push((from, to, handed.grows, caller));
                }
                Ok(())
            })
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
