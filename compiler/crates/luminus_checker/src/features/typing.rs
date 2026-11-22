//! The rules every form has: a form no feature answers is refused with
//! what it is, and a form with no rule of its own for `Check` is checked
//! by inferring its type and fitting it where the type asked is. A type
//! given for a marked sort belongs to it by its class (`properties`).

use luminus_rules::{Refusal, ask, require, rule};

use crate::World;
use crate::features::answers::{Parts, Stands, answer, place};
use crate::features::properties::Fit;
use crate::features::{evaluated, weak_head};
use crate::questions::{Check, Infer};
use crate::values::Node;
use crate::waiting::Budget;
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
    let expected = asked.expected.expect("a question to check names a type");
    let mut parts = Parts::default();
    let found = {
        let answered = ask(world.infer(Asked {
            expected: None,
            ..asked
        }))
        .await?;
        parts.part(answered)
    };
    let found_type = found.type_(world);
    require(
        world.fits_where(asked, (asked.context, found_type, expected)),
        &[],
        (),
    )
    .await;
    // A type given for a marked sort belongs to it by its class.
    let (budget, head) = weak_head(asked, Budget::new(), expected, world).await?;
    if let Node::Sort {
        class: Some(sort), ..
    } = world.store.node(head)
    {
        let read = (asked.context, asked.term);
        let (_, type_) = evaluated(asked, budget, read, world).await?;
        require(
            world.fits(asked, type_, asked.context, Fit::Sort(sort)),
            &[],
            (),
        )
        .await;
    }
    let parts = place(asked, (parts, found, Stands::Value), world).await?;
    answer(asked, (parts, expected), world).await
}
