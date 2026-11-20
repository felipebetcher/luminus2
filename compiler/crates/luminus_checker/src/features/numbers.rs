//! Numbers and lists (`language/values.md`, Literals): a number, a
//! number more than a value and a list each state the type they are
//! written at, which is a type, and fit it.
//!
//! - A number is of the `Natural`, and not below zero, or of an integer
//!   type of a closed sign and width whose range holds it: at or above
//!   its lowest value and below one past its highest.
//! - A number more than a value is of the `Natural`: a closed number
//!   above zero, more than a value of it.
//! - A list is of a `List` applied, each item of the type it is applied
//!   to.
//!
//! What a type is, is read off what its block states of it
//! (`number_values.rs`, `number_type`). Their values are `number_values.rs`.
//!
//! Time: O(the words of the number), or one question for each item.

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Form, Known, Read, Term};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::answers::{At, Part, Parts, Stands, answer, place};
use crate::features::uses::Standing;
use crate::number_values::{NumberType, fits};
use crate::questions::Infer;
use crate::values::Value;
use crate::world::{Asked, Typed, Wrong};

pub struct Numbers;
impl Feature for Numbers {}

/// A number, or a number more than a value.
#[rule]
pub(crate) fn infer_number<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let (stated, negative, magnitude, rest) = match world.block.form(asked.term) {
        Form::Number {
            type_,
            negative,
            magnitude,
        } => (type_, negative, magnitude, None),
        Form::Offset { type_, by, rest } if !by.is_empty() => (type_, false, by, Some(rest)),
        _ => return Err(here.refuse(Wrong::Malformed)),
    };
    if magnitude.last() == Some(&0) || (negative && magnitude.is_empty()) {
        return Err(here.refuse(Wrong::Malformed));
    }
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.erased(stated, asked.context))).await?;
        parts.part(answered)
    };
    let (parts, type_) = stated_type(asked, (parts, typed, stated), world).await?;
    let mut parts = parts;
    let mut budget = Budget::new();
    let number_type = here
        .reader()
        .number_type(&mut budget.work(), type_)
        .map_err(|wrong| here.refuse(wrong))?;
    let fits = match (number_type, rest) {
        (NumberType::Natural(_), _) => !negative,
        (NumberType::Fixed { signed, bits }, None) => fits(signed, bits, negative, magnitude),
        (NumberType::Fixed { .. } | NumberType::Open | NumberType::Other, _) => {
            return Err(here.refuse(Wrong::NoNumber));
        }
    };
    if !fits {
        return Err(here.refuse(Wrong::DoesNotFit));
    }
    if let Some(rest) = rest {
        let typed = {
            let answered = ask(world.check(here.part(rest, asked.context, Some(type_)))).await?;
            parts.part(answered)
        };
        let at = item(asked, type_);
        parts = place(asked, (parts, typed, Stands::Binder(at)), world).await?;
    }
    answer(asked, (parts, type_), world).await
}

/// A list.
#[rule]
pub(crate) fn infer_list<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::List {
        type_: stated,
        items,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let items: Vec<Term> = items.iter().collect();
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.erased(stated, asked.context))).await?;
        parts.part(answered)
    };
    let (mut parts, type_) = stated_type(asked, (parts, typed, stated), world).await?;
    let reader = here.reader();
    let item_type = match reader.rigid_parts(type_) {
        Some((former, _, arguments)) if reader.known(former) == Some(Known::List) => {
            match arguments[..] {
                [item_type] => item_type,
                _ => return Err(here.refuse(Wrong::Malformed)),
            }
        }
        _ => {
            return Err(here.refuse(Wrong::Mismatch {
                found: None,
                expected: type_,
            }));
        }
    };
    for term in items {
        let typed = {
            let answered =
                ask(world.check(here.part(term, asked.context, Some(item_type)))).await?;
            parts.part(answered)
        };
        let at = item(asked, item_type);
        parts = place(asked, (parts, typed, Stands::Binder(at)), world).await?;
    }
    answer(asked, (parts, type_), world).await
}

/// Where an item of a literal of `type_` stands: at a binder of the
/// type, with no mark.
pub(crate) fn item(asked: Asked, type_: Value) -> At {
    let standing = match asked.standing {
        Standing::Tracked => Standing::Tracked,
        _ => Standing::Runs,
    };
    At {
        type_,
        mark: None,
        standing,
    }
}

/// The type a literal states, `typed` as `typed` says, checked to be a
/// type, at its weak head.
#[rule]
fn stated_type<'b>(
    asked: Asked,
    (parts, typed, stated): (Parts, Part, Term),
    world: &World<'b>,
) -> Result<(Parts, Value), Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let type_type = typed.type_(world);
    let parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    here.sort_level(&mut budget, type_type)?;
    let type_ = here.evaluate(&mut budget, here.asked.context, stated)?;
    Ok((parts, here.weak_head(&mut budget, type_)?))
}
