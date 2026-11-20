//! Functions (`language/syntax.md`, Functions): function types, functions
//! and calls.
//!
//! A function type is a type where each binder is one and so is its
//! result, under the binders; it stands at the `max` of their levels. A
//! function is checked against a function type of its kind, binder for
//! binder, and its body against the result. A call gives each binder an
//! argument of its type, read under the arguments before it, and has the
//! result's type at the arguments. What may not end is given to no
//! erased binder, and stands in no function that is erased or tracked
//! (`termination.rs`).

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Default, Form, Read};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::sequences::join_point;
use crate::features::termination::{self, Reached, Reaching};
use crate::questions::{Check, Infer};
use crate::values::{Level, Node, Value};
use crate::world::{Typed, Wrong};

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
    let mut reaching = Reaching::default();
    let mut levels: Vec<Level> = Vec::new();
    let mut context = asked.context;
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let typed = ask(world.infer(here.part(binder.type_, context, None))).await?;
        reaching.add(world, typed);
        levels.push(here.type_level(&mut budget, typed)?);
        let type_ = here.evaluate(&mut budget, context, binder.type_)?;
        if let Default::Given(default) = binder.default {
            let typed = ask(world.check(here.part(default, context, Some(type_)))).await?;
            reaching.add(world, typed);
        }
        context = world.bind(context, type_, None);
    }
    let typed = ask(world.infer(here.part(result, context, None))).await?;
    reaching.add(world, typed);
    levels.push(here.type_level(&mut budget, typed)?);
    let store = &world.store;
    Ok(here.typed_reaching(
        store.value(Node::Sort {
            class: None,
            level: store.max(&levels),
        }),
        reaching,
    ))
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
    let expected_head = here.read_type(&mut budget, expected)?;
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
    let mut reaching = Reaching::default();
    let mut context = asked.context;
    let mut variables: Vec<Value> = Vec::new();
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let typed = ask(world.infer(here.part(binder.type_, context, None))).await?;
        reaching.add(world, typed);
        here.type_level(&mut budget, typed)?;
        let type_ = here.evaluate(&mut budget, context, binder.type_)?;
        let asked_type = reader
            .binder_type(&mut budget.work(), closure, &variables)
            .map_err(|wrong| here.refuse(wrong))?;
        let depth = world.depth(context);
        let needed = here.same(&mut budget, context, type_, asked_type)?;
        if let Some(holds) = needed.question() {
            ask(holds).await?;
        }
        variables.push(world.store.variable(depth));
        context = world.bind(context, type_, None);
    }
    let result = reader
        .result(&mut budget.work(), closure, &variables)
        .map_err(|wrong| here.refuse(wrong))?;
    let typed = ask(world.check(here.part(body, context, Some(result)))).await?;
    reaching.add(world, typed);
    // The body of a function that is erased or tracked has to end.
    if expected_kind != luminus_terms::Kind::Runs && expected_kind != luminus_terms::Kind::Checked {
        here.ends_here(world.answer(typed).reached)?;
    }
    Ok(here.typed_reaching(expected, reaching))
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
    let (function_type, reached, join) = match join_point(world, asked.context, function) {
        Some(type_) => (type_, Reached::default(), true),
        None => {
            let typed = ask(world.infer(here.part(function, asked.context, None))).await?;
            let answer = world.answer(typed);
            (answer.type_, answer.reached, false)
        }
    };
    let mut budget = Budget::new();
    let function_type = here.read_type(&mut budget, function_type)?;
    let Node::FunctionType { closure, .. } = world.store.node(function_type) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let reader = here.reader();
    if reader.binders(closure) != arguments.len() {
        return Err(here.refuse(Wrong::Malformed));
    }
    let mut values: Vec<Value> = Vec::new();
    let mut given = Reaching::default();
    for index in 0..arguments.len() {
        let argument = arguments.get(index);
        let type_ = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?;
        let typed = ask(world.check(here.part(argument, asked.context, Some(type_)))).await?;
        given.add(world, typed);
        // What may not end is given to no erased binder.
        let reached = world.answer(typed).reached;
        if world.may_not_end(reached)
            && termination::erased_binder(
                here,
                &mut budget,
                binder_mark(world, closure, index),
                type_,
            )?
        {
            here.ends_here(reached)?;
        }
        values.push(here.evaluate(&mut budget, asked.context, argument)?);
    }
    let result = reader
        .result(&mut budget.work(), closure, &values)
        .map_err(|wrong| here.refuse(wrong))?;
    let mut reaching = Reaching::default();
    reaching.add_reached(
        world,
        termination::called(here, &mut budget, (function, reached, join), &values)?,
    );
    reaching.add_reached(world, given.reached());
    Ok(here.typed_reaching(result, reaching))
}

/// The mark of the binder `index` of the function type of `closure`, as
/// written.
fn binder_mark(
    world: &World<'_>,
    closure: crate::values::Closure,
    index: usize,
) -> Option<luminus_terms::Class> {
    match world.source(closure.source).form(closure.term) {
        Form::FunctionType { binders, .. } if index < binders.len() => binders.get(index).mark,
        _ => None,
    }
}
