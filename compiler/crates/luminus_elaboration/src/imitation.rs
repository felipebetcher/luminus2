//! The imitation of a told hole (`scratchpad/kernel-on-machine/design.md`,
//! C.13, A hole read as told): where a step of the rule for `Unify` goes
//! on through a hole that is told, it reads the hole by its weak head
//! alone, the one thing every value of its class shares, and tells the
//! hole that head over new holes, one for each part (Huet's imitation,
//! entailed here, as the hole is told: every later filling keeps it). The
//! engine's equation of the imitation with each value the class holds
//! takes each apart into the new holes (`Equate`), and the step reads the
//! hole as the run told it, so another hole is solved by a mention of a
//! part, never by a copy of a value told first.
//!
//! - **One imitation, whoever makes it.** Part `i` of the hole `h` at the
//!   head `H` is described by `(h, H, i)` and nothing of the run
//!   (`Stands::Imitated`), so every run that imitates `h` makes the same
//!   parts and tells `h` one value (the search's I1).
//! - **The head, by content** (`Head`): a member applied, by its member,
//!   its instance and how many arguments; a call stuck, and a variable
//!   applied or projected, by what is applied and the shape of what is
//!   taken of it; a tuple, by how many fields. A head with no part is the
//!   whole value, and is told as it is.
//! - **What is not imitated** is a head under binders (a function type, a
//!   function, a tuple type), and a head the store writes no term of: the
//!   step reads such a hole through its lead, as it read every told hole.
//!
//! Time: O(the parts of the head), each a hole made and a mention
//! written; the head written once.

use luminus_checker::{
    Elimination, Global, Head as ValueHead, Instance, Node, Reader, Solution, Solved, Spine, Value,
};
use luminus_rules::{Acting, Array, Cell, Refusal, fill, indices, region, waits};

use crate::Elaborating;
use crate::holes::{Hole, Stands, TypeOfHole, made};
use crate::rename::Unifying;

/// The head a hole was imitated at, by content: what tells two
/// imitations of one hole apart (`Stands::Imitated`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Head {
    /// A member applied to `arity` arguments, a constructor or a type
    /// former: rigid.
    Rigid {
        global: Global,
        instance: Instance,
        arity: u32,
    },
    /// A definition called, stuck, with what is taken of it.
    Call {
        global: Global,
        instance: Instance,
        taken: Box<[Taken]>,
    },
    /// A variable of the hole's scope, at `level`, with what is taken of
    /// it.
    Variable { level: u32, taken: Box<[Taken]> },
    /// A tuple of `arity` fields.
    Tuple { arity: u32 },
}

/// One elimination of a head, by its shape: what its parts are is not
/// read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Taken {
    /// Applied to this many arguments, each a part.
    Apply(u32),
    /// The field at this place.
    Project(u32),
}

/// `hole`, described `entry`, told, imitated: told its head over new
/// holes of its scope, one for each part, as the run reads it from now
/// on. What it was told; none where its head is under binders or written
/// by no term, and the step reads it through as it is.
#[waits]
pub(crate) fn imitated<'w, 'b>(
    acting: Acting,
    (hole, entry): (Cell, Hole),
    world: &'w Elaborating<'b>,
) -> Result<Option<Solved>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(entry.scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let store = reader.store();
    let scope = checker.scope_environment(entry.scope);
    let told = reader
        .hole_opened(hole, scope, Spine::NONE)
        .await
        .map_err(fault)?;
    let head = reader.weak_head(told).await.map_err(fault)?;
    let Some((key, parts)) = shape(&reader, store.node(head)) else {
        return Ok(None);
    };
    let key = world.imitated.intern(key);
    // Each part a hole of the scope, mentioned where it stands.
    let mut mentions: Array<Value> = Array::new();
    for index in indices(0..parts as usize) {
        let index = index as u32;
        let part = made(
            acting,
            Stands::Imitated {
                of: hole,
                head: key,
                index,
            },
            (entry.scope, TypeOfHole::Made),
            world,
        )
        .await?;
        let mention = store.value(Node::Waits {
            head: ValueHead::Hole { cell: part, scope },
            spine: Spine::NONE,
        });
        mentions = mentions.with(mention, world);
    }
    let imitation = rebuilt(&reader, store.node(head), mentions.read(world));
    // Written at the hole's own scope: each variable of it as itself, the
    // parts as their mentions.
    let depth = checker.scope_depth(entry.scope);
    let variables = reader.region.freeze(
        &(0..depth)
            .map(|place| store.variable(place))
            .collect::<Vec<Value>>(),
    );
    let writing = Unifying::imitating(reader, world);
    let Some(inversion) = writing.invert((variables, &[]), depth, hole) else {
        return Ok(None);
    };
    let Ok(term) = writing.rename(imitation, inversion).await.map_err(fault)? else {
        return Ok(None);
    };
    let solved = checker.solved(Solution::Scoped(term, entry.scope));
    fill(acting, hole, solved).await;
    Ok(Some(solved))
}

/// The head of `node`, a value read at its weak head, by content, and how
/// many parts it has; none where it is under binders or has no part to
/// imitate but by itself is no head this module writes.
fn shape(reader: &Reader<'_, '_>, node: Node) -> Option<(Head, u32)> {
    let store = reader.store();
    match node {
        Node::Rigid {
            global,
            instance,
            arguments,
        } => {
            let arity = store.list(arguments).len() as u32;
            Some((
                Head::Rigid {
                    global,
                    instance,
                    arity,
                },
                arity,
            ))
        }
        Node::Tuple(fields) => {
            let arity = store.list(fields).len() as u32;
            Some((Head::Tuple { arity }, arity))
        }
        _ => None,
    }
}

/// `node`, its parts in order given as `parts`, as a value: the
/// imitation, before it is written.
fn rebuilt(reader: &Reader<'_, '_>, node: Node, parts: &[Value]) -> Value {
    let store = reader.store();
    match node {
        Node::Rigid {
            global, instance, ..
        } => store.value(Node::Rigid {
            global,
            instance,
            arguments: store.values(parts),
        }),
        Node::Tuple(_) => store.value(Node::Tuple(store.values(parts))),
        Node::Waits { head, spine } => {
            let mut next = 0;
            let mut rebuilt = Spine::NONE;
            for elimination in store.eliminations(spine) {
                let elimination = match elimination {
                    Elimination::Apply(arguments) => {
                        let count = store.list(arguments).len();
                        let given = &parts[next..next + count];
                        next += count;
                        Elimination::Apply(store.values(given))
                    }
                    other => other,
                };
                rebuilt = store.extend(rebuilt, elimination);
            }
            store.value(Node::Waits {
                head,
                spine: rebuilt,
            })
        }
        _ => unreachable!("only a head `shape` reads is rebuilt"),
    }
}
