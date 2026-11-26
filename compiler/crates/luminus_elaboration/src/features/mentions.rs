//! A name, `self` and `Type`.
//!
//! - **A name** is the term of what it stands for (`names.rs`); where a
//!   type is written, a former not applied is its type at every parameter
//!   left out. A path, the name of a root or a module and its fields, is
//!   read by the operand it heads (`calls.rs`).
//! - **`self`** is what `names.rs` finds it names.
//! - **`Type`** is a sort at a site of its own.
//!
//! A site is keyed by the place of its node (`At::place`), so a node
//! written again stands at the same levels.
//!
//! Time: O(the variables of the scope) for a name, and a lookup.

use luminus_rules::{Acting, Feature, Refusal, Rules, Within, waits};

use crate::Elaborating;
use crate::features::{at, node_kinds, sort_written, written};
use crate::holes::Elaborate;

pub struct Mentions;
impl Feature for Mentions {}

node_kinds!(Mentions: NameForm, SelfValueForm, SortForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Mentions, R>,
) -> Within<'w, Elaborating<'b>, Mentions, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<NameForm, _, _, _>(name)
        .perform_for::<SelfValueForm, _, _, _>(self_value)
        .perform_for::<SortForm, _, _, _>(sort)
}

#[waits]
pub(crate) fn name<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let text = at.statement.node_text(at.node);
    let term = world.name_written(at, text)?;
    // Where a type is written, which a node with no type hole stands, a
    // former not applied is its type at every parameter left out.
    let term = match at.type_ {
        None => {
            let packed = (term, crate::features::entries::Leaving::Packed);
            crate::features::entries::former_applied((at, acting), packed, world)
                .await?
                .unwrap_or(term)
        }
        Some(_) => term,
    };
    written(at, term, acting, world).await
}

#[waits]
pub(crate) fn self_value<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = world.self_written(at)?;
    written(at, term, acting, world).await
}

#[waits]
pub(crate) fn sort<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = sort_written(at, None, false, world);
    written(at, term, acting, world).await
}
