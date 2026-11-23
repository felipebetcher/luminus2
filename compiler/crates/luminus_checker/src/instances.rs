//! What a field of an instance of the table holds (`language/tokens.md`,
//! Operators): the member an operator, a comparison and the function of a
//! trait are written as at a type, which the elaborator reads here and
//! writes, and the checker then checks as any call.
//!
//! The instance is read at its binders as variables, opened to its record,
//! and its field taken by name. The field holds the member it calls: the
//! head of the value, past the binders of a function and through each
//! definition of the instance's own block, a function the instance wrote
//! as a member of its own, to the first member outside it (`natural_sum`
//! for the `sum` of `addition_of_natural`). A field that calls no member
//! of its own, as a default the trait writes, or whose value a `match`
//! gives, is read as the field.
//!
//! Time: one weak head of the instance, the fields of its trait for the
//! name, and one opening for each step to the member.

use luminus_rules::{Array, Refusal, region, waits};

use crate::features::Here;
use crate::features::tuples::{Fielded, fielded};
use crate::values::{Elimination, Global, Head, Instance, Node};
use crate::world::{Asked, World};

/// What a field of an instance holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Holds {
    /// The member its value calls.
    Member(Global),
    /// None: the field is read as it is, the instance applied with each of
    /// its `binders` left out, then projected to field `index`.
    Field { binders: u32, index: u32 },
}

/// What the field named `field` of `instance`, a member of a block
/// admitted, holds, read where `at` stands; none where the trait of its
/// type has no field of that name.
#[waits]
pub fn field_held<'w, 'b>(
    at: Asked,
    (instance, field): (Global, &'w str),
    world: &'w World<'b>,
) -> Result<Option<Holds>, Refusal> {
    let here = Here::new(world, at).in_run(region().await);
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let store = &world.store;
    let mut depth = world.depth_of(at.context);
    // The instance at each binder of its function types, a variable.
    let mut value = reader
        .mention(instance, Instance::OWN)
        .await
        .map_err(refuse)?;
    let mut type_ = reader
        .declared_type(instance, Instance::OWN)
        .await
        .map_err(refuse)?;
    let mut binders = 0;
    loop {
        let read = reader.weak_head(type_).await.map_err(refuse)?;
        let Node::FunctionType { closure, .. } = store.node(read) else {
            break;
        };
        let count = reader.binders(closure) as u32;
        let variables = Array::of(
            (depth..depth + count).map(|level| store.variable(level)),
            world,
        );
        value = reader
            .apply(value, variables.read(world))
            .await
            .map_err(refuse)?;
        type_ = reader
            .result(closure, variables.read(world))
            .await
            .map_err(refuse)?;
        depth += count;
        binders += count;
    }
    let Fielded::Fields(fields) = fielded(at, (value, type_), world).await? else {
        return Ok(None);
    };
    let Some(index) = fields.names(world).position(|name| name == Some(field)) else {
        return Ok(None);
    };
    let index = index as u32;
    let as_field = Holds::Field { binders, index };
    let mut held = reader.project(value, index).await.map_err(refuse)?;
    loop {
        held = match store.node(held) {
            Node::Rigid { global, .. } => return Ok(Some(Holds::Member(global))),
            Node::Waits {
                head: Head::Global(global, _),
                spine,
            } => {
                let applied_only = store
                    .eliminations(spine)
                    .iter()
                    .all(|elimination| matches!(elimination, Elimination::Apply(_)));
                if !applied_only {
                    return Ok(Some(as_field));
                }
                if global.source != instance.source {
                    return Ok(Some(Holds::Member(global)));
                }
                match reader.open(held).await.map_err(refuse)? {
                    Some(opened) => opened,
                    None => return Ok(Some(as_field)),
                }
            }
            Node::Function { closure, .. } => {
                let count = reader.binders(closure) as u32;
                let variables = Array::of(
                    (depth..depth + count).map(|level| store.variable(level)),
                    world,
                );
                depth += count;
                reader
                    .apply(held, variables.read(world))
                    .await
                    .map_err(refuse)?
            }
            _ => return Ok(Some(as_field)),
        };
    }
}
