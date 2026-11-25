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

use luminus_rules::{Feature, Refusal, ask, indices, region, waits};
use luminus_terms::{Form, Known, Term};

use crate::World;
use crate::features::Here;
use crate::features::answers::{At, Part, Parts, Stands, answer, place};
use crate::number_values::{NumberType, fits};
use crate::questions::Infer;
use crate::values::{Value, WeakHead};
use crate::world::{Asked, Typed, Wrong};

pub struct Numbers;
impl Feature for Numbers {}

/// A number, or a number more than a value.
#[waits]
pub(crate) fn infer_number<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let (stated, negative, magnitude, rest) = match world.source(asked.source).form(asked.term) {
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
        let part_question = world.infer(here.part(stated, asked.context, None));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let (parts, type_) = stated_type(asked, (parts, typed, stated), world).await?;
    let mut parts = parts;
    let reader = here.reader();
    let number_type = reader
        .number_type(type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let fits = match (number_type, rest) {
        (NumberType::Natural(_), _) => !negative,
        (NumberType::Fixed { signed, bits }, None) => fits(signed, bits, negative, magnitude),
        (
            NumberType::Fixed { .. }
            | NumberType::Open
            | NumberType::Integer { .. }
            | NumberType::Part
            | NumberType::Rational
            | NumberType::Float { .. }
            | NumberType::Other,
            _,
        ) => {
            return Err(here.refuse(Wrong::NoNumber));
        }
    };
    if !fits {
        return Err(here.refuse(Wrong::DoesNotFit));
    }
    if let Some(rest) = rest {
        let typed = {
            let part_question = world.check(here.part(rest, asked.context, Some(type_.value())));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let at = At::item(type_.value());
        parts = place(asked, (parts, typed, Stands::Binder(at)), world).await?;
    }
    answer(asked, (parts, type_.value()), world).await
}

/// A list.
#[waits]
pub(crate) fn infer_list<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::List {
        type_: stated,
        items,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut parts = Parts::default();
    let typed = {
        let part_question = world.infer(here.part(stated, asked.context, None));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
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
                expected: type_.value(),
            }));
        }
    };
    for item in indices(0..items.len()) {
        let term = items.get(item);
        let typed = {
            let part_question = world.check(here.part(term, asked.context, Some(item_type)));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let at = At::item(item_type);
        parts = place(asked, (parts, typed, Stands::Binder(at)), world).await?;
    }
    answer(asked, (parts, type_.value()), world).await
}

/// The type a literal states, `typed` as `typed` says, checked to be a
/// type, at its weak head.
#[waits]
fn stated_type<'w, 'b>(
    asked: Asked,
    (parts, typed, stated): (Parts, Part, Term),
    world: &'w World<'b>,
) -> Result<(Parts, WeakHead), Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let type_type = typed.type_(world);
    let parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let type_ = type_stated(here, type_type, stated)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    Ok((parts, type_))
}

/// The type `stated`, of type `type_type`, checked to be a type, at its
/// weak head.
#[waits]
fn type_stated<'w, 'b>(
    here: Here<'w, 'b>,
    type_type: Value,
    stated: Term,
) -> Result<WeakHead, Wrong> {
    here.sort_level(type_type).await?;
    let type_ = here.evaluate(here.asked.context, stated).await?;
    here.weak_head(type_).await
}
