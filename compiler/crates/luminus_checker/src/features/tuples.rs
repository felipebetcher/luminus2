//! Tuples (`language/syntax.md`, Tuple types): a tuple type is a type
//! where each field's type is one, under the fields before it; a tuple is
//! checked against one field by field; a projection has the type of its
//! field at the fields before it.

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Form, Read};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::questions::{Check, Infer};
use crate::values::{Level, Node, Value};
use crate::world::{Typed, Wrong};

pub struct Tuples;
impl Feature for Tuples {}

#[rule]
pub(crate) fn infer_tuple_type<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::TupleType { binders } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut budget = Budget::new();
    let mut levels: Vec<Level> = Vec::new();
    let mut context = asked.context;
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let typed = ask(world.infer(here.part(binder.type_, context, None))).await?;
        levels.push(here.sort_level(&mut budget, world.answer(typed).type_)?);
        let type_ = here.evaluate(&mut budget, context, binder.type_)?;
        context = world.bind(context, type_, None);
    }
    let store = &world.store;
    Ok(here.typed(store.value(Node::Sort {
        class: None,
        level: store.max(&levels),
    })))
}

#[rule]
pub(crate) fn check_tuple<'b>(question: Check, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let expected = asked.expected.expect("a question to check names a type");
    let Form::Tuple { fields } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut budget = Budget::new();
    let expected_head = here.weak_head(&mut budget, expected)?;
    let Node::TupleType(closure) = world.store.node(expected_head) else {
        return Err(here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        }));
    };
    let reader = here.reader();
    if reader.binders(closure) != fields.len() {
        return Err(here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        }));
    }
    let mut values: Vec<Value> = Vec::new();
    for index in 0..fields.len() {
        let field = fields.get(index);
        let type_ = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?;
        ask(world.check(here.part(field, asked.context, Some(type_)))).await?;
        values.push(here.evaluate(&mut budget, asked.context, field)?);
    }
    Ok(here.typed(expected))
}

#[rule]
pub(crate) fn infer_projection<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Projection { value, field } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let typed = ask(world.infer(here.part(value, asked.context, None))).await?;
    let mut budget = Budget::new();
    let type_ = here.weak_head(&mut budget, world.answer(typed).type_)?;
    let Node::TupleType(closure) = world.store.node(type_) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let reader = here.reader();
    if field as usize >= reader.binders(closure) {
        return Err(here.refuse(Wrong::Malformed));
    }
    let whole = here.evaluate(&mut budget, asked.context, value)?;
    let mut before: Vec<Value> = Vec::new();
    for index in 0..field {
        before.push(
            reader
                .project(&mut budget.work(), whole, index)
                .map_err(|wrong| here.refuse(wrong))?,
        );
    }
    let field_type = reader
        .binder_type(&mut budget.work(), closure, &before)
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(here.typed(field_type))
}
