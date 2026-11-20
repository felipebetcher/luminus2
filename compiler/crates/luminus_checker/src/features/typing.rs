//! The rules every form has: a form no feature answers is refused with
//! what it is, and a form with no rule of its own for `Check` is checked
//! by inferring its type and fitting it where the type asked is. A type
//! given for a marked sort belongs to it by its class (`properties`).

use luminus_rules::{Refusal, ask, rule};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::properties::Fit;
use crate::features::termination::Reaching;
use crate::questions::{Check, Infer};
use crate::values::Node;
use crate::world::{Asked, Typed, Wrong};

/// A form no feature answers yet.
#[rule]
pub(crate) fn unread<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    Err(world.fault(asked, Wrong::Unread(question.1)))
}

/// A term checked by its type: what it infers fits where the type asked
/// is.
#[rule]
pub(crate) fn check_by_type<'b>(question: Check, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let expected = asked.expected.expect("a question to check names a type");
    let found = ask(world.infer(Asked {
        expected: None,
        ..asked
    }))
    .await?;
    let mut budget = Budget::new();
    let needed = here.fits(
        &mut budget,
        asked.context,
        world.answer(found).type_,
        expected,
    )?;
    if let Some(holds) = needed.question() {
        ask(holds).await?;
    }
    // A type given for a marked sort belongs to it by its class.
    if let Node::Sort {
        class: Some(sort), ..
    } = world.store.node(here.weak_head(&mut budget, expected)?)
    {
        let type_ = here.evaluate(&mut budget, asked.context, asked.term)?;
        ask(world.fits_class(asked, type_, asked.context, Fit::Sort(sort))).await?;
    }
    let mut reaching = Reaching::default();
    let held = reaching.add_passing(world, found);
    let uses = world.answer(found).uses;
    Ok(here.typed_counted(expected, reaching, held, uses))
}
