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
use crate::features::held::Held;
use crate::features::termination::Reaching;
use crate::features::uses::{Counting, placed};
use crate::number_values::{NumberType, fits};
use crate::questions::Infer;
use crate::values::Value;
use crate::world::{Typed, Wrong};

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
    let typed = ask(world.infer(here.erased(stated, asked.context))).await?;
    let type_ = stated_type(here, typed, stated)?;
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
    let mut reaching = Reaching::default();
    reaching.add(world, typed);
    let mut counting = Counting::default();
    if let Some(rest) = rest {
        let typed = ask(world.check(here.part(rest, asked.context, Some(type_)))).await?;
        reaching.add(world, typed);
        counting = placed(here.asked, (counting, typed, type_), world).await?;
    }
    Ok(here.typed_counted(type_, reaching, Held::default(), counting.uses(world)))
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
    let typed = ask(world.infer(here.erased(stated, asked.context))).await?;
    let type_ = stated_type(here, typed, stated)?;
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
    let mut reaching = Reaching::default();
    reaching.add(world, typed);
    let mut counting = Counting::default();
    for item in items {
        let typed = ask(world.check(here.part(item, asked.context, Some(item_type)))).await?;
        reaching.add(world, typed);
        counting = placed(here.asked, (counting, typed, item_type), world).await?;
    }
    Ok(here.typed_counted(type_, reaching, Held::default(), counting.uses(world)))
}

/// The type a literal states, `typed` as `typed` says, checked to be a
/// type, at its weak head.
fn stated_type(here: Here<'_, '_>, typed: Typed, stated: Term) -> Result<Value, Refusal> {
    let mut budget = Budget::new();
    here.type_level(&mut budget, typed)?;
    let type_ = here.evaluate(&mut budget, here.asked.context, stated)?;
    here.weak_head(&mut budget, type_)
}
