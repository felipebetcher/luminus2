//! Functions (`language/syntax.md`, Functions): function types, functions
//! and calls.
//!
//! A function type is a type where each binder is one and so is its
//! result, under the binders, and a binder's mark fits the class of its
//! type (`properties`); it stands at the `max` of their levels. A
//! function is checked against a function type of its kind, binder for
//! binder, and its body against the result. A call gives each binder an
//! argument of its type, read under the arguments before it, and has the
//! result's type at the arguments.

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Default, Form, Read};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::properties::{Fit, binders_of};
use crate::features::sequences::join_point;
use crate::questions::{Check, Infer};
use crate::values::{Level, Node, Value};
use crate::world::{Missing, Typed, Wrong};

pub struct Functions;
impl Feature for Functions {}

#[rule]
pub(crate) fn infer_function_type<'b>(
    question: Infer,
    world: &World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::FunctionType {
        binders, result, ..
    } = world.block.form(asked.term)
    else {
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
        if let Some(mark) = binder.mark {
            let at = here.part(binder.type_, context, None);
            ask(world.fits_class(at, type_, context, Fit::Mark(mark))).await?;
        }
        if let Default::Given(default) = binder.default {
            ask(world.check(here.part(default, context, Some(type_)))).await?;
        }
        context = world.bind(context, type_, None);
    }
    let typed = ask(world.infer(here.part(result, context, None))).await?;
    levels.push(here.sort_level(&mut budget, world.answer(typed).type_)?);
    let store = &world.store;
    Ok(here.typed(store.value(Node::Sort {
        class: None,
        level: store.max(&levels),
    })))
}

#[rule]
pub(crate) fn check_function<'b>(question: Check, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let expected = asked.expected.expect("a question to check names a type");
    let Form::Function {
        kind,
        binders,
        body,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut budget = Budget::new();
    let expected_head = here.weak_head(&mut budget, expected)?;
    let Node::FunctionType {
        kind: expected_kind,
        closure,
    } = world.store.node(expected_head)
    else {
        return Err(here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        }));
    };
    if luminus_terms::Kinded::Is(expected_kind) != kind {
        return Err(here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        }));
    }
    let reader = here.reader();
    if reader.binders(closure) != binders.len() {
        return Err(here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        }));
    }
    let asked_marks = binders_of(world, closure);
    let mut context = asked.context;
    let mut variables: Vec<Value> = Vec::new();
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let typed = ask(world.infer(here.part(binder.type_, context, None))).await?;
        here.sort_level(&mut budget, world.answer(typed).type_)?;
        let type_ = here.evaluate(&mut budget, context, binder.type_)?;
        if let Some(mark) = binder.mark {
            let at = here.part(binder.type_, context, None);
            ask(world.fits_class(at, type_, context, Fit::Mark(mark))).await?;
        }
        let asked_type = reader
            .binder_type(&mut budget.work(), closure, &variables)
            .map_err(|wrong| here.refuse(wrong))?;
        let depth = world.depth(context);
        let needed = here.same(&mut budget, context, type_, asked_type)?;
        if let Some(holds) = needed.question() {
            ask(holds).await?;
        }
        let asked_mark = asked_marks.get(index).copied().flatten();
        if binder.mark != asked_mark {
            let at = here.part(binder.type_, context, None);
            let alike = Fit::Alike(binder.mark, asked_mark);
            ask(world.fits_class(at, type_, context, alike)).await?;
        }
        variables.push(world.store.variable(depth));
        context = world.bind(context, type_, None);
    }
    let result = reader
        .result(&mut budget.work(), closure, &variables)
        .map_err(|wrong| here.refuse(wrong))?;
    ask(world.check(here.part(body, context, Some(result)))).await?;
    Ok(here.typed(expected))
}

#[rule]
pub(crate) fn infer_application<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Application {
        function,
        arguments,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    // A join point's name is no value: its type is read only here.
    let function_type = match join_point(world, asked.context, function) {
        Some(type_) => type_,
        None => {
            let typed = ask(world.infer(here.part(function, asked.context, None))).await?;
            world.answer(typed).type_
        }
    };
    let mut budget = Budget::new();
    let function_type = here.weak_head(&mut budget, function_type)?;
    let Node::FunctionType { closure, .. } = world.store.node(function_type) else {
        return Err(here.refuse(if here.reader().is_equality(function_type) {
            Wrong::Missing(Missing::Equality)
        } else {
            Wrong::Malformed
        }));
    };
    let reader = here.reader();
    if reader.binders(closure) != arguments.len() {
        return Err(here.refuse(Wrong::Malformed));
    }
    let mut values: Vec<Value> = Vec::new();
    for index in 0..arguments.len() {
        let argument = arguments.get(index);
        let type_ = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?;
        ask(world.check(here.part(argument, asked.context, Some(type_)))).await?;
        values.push(here.evaluate(&mut budget, asked.context, argument)?);
    }
    let result = reader
        .result(&mut budget.work(), closure, &values)
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(here.typed(result))
}
