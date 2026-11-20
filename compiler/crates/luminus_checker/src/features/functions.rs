//! Functions (`language/syntax.md`, Functions): function types, functions
//! and calls.
//!
//! A function type is a type where each binder is one and so is its
//! result, under the binders, and a binder's mark fits the class of its
//! type (`properties`); it stands at the `max` of their levels. A
//! function is checked against a function type of its kind, binder for
//! binder, and its body against the result. A default stands where its
//! binder does not run (`language/syntax.md`, Defaults). A call gives each binder an
//! argument of its type, read under the arguments before it, and has the
//! result's type at the arguments. What may not end is given to no
//! erased binder, and stands in no function that is erased or tracked
//! (`termination.rs`). A function closes its binders and counts its body
//! as its result, and a call counts each argument at its binder
//! (`uses.rs`). What is chosen at compile time stands where a definition
//! is compiled (`constants.rs`), and a call of the cycle in work carries
//! what it hands on to instance binders (`instances.rs`).
//! What a call runs, and whether it is a term, is rule 6 (`actions.rs`).

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Declaration, Default, Form, Kind, Read, SequenceStatement};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::actions;
use crate::features::answers::{
    At, Body, Builds, Call, Event, Parts, Role, Stands, answer, event, place,
};
use crate::features::constants::{self, Running};
use crate::features::conversion::same;
use crate::features::memory;
use crate::features::properties::class::TypeClass;
use crate::features::properties::{Fit, Property, binders_of};
use crate::features::sequences::join_point;
use crate::features::termination;
use crate::features::uses::{Binder, Hold, Standing, hold_of, never_built};
use crate::questions::{Check, Infer};
use crate::values::{Head, Level, Node, Source, Spine, Value};
use crate::world::{Asked, Bound, Context, Typed, Variable, Wrong};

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
        kind,
        binders,
        result,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut budget = Budget::new();
    let mut parts = Parts::default();
    let mut defaulted: Vec<Defaulted> = Vec::new();
    let mut levels: Vec<Level> = Vec::new();
    // The binders a key's type may not name (`constants.rs`).
    let keyed = (0..binders.len()).any(|index| binders.get(index).constant);
    let mut running = Running::default();
    let mut context = asked.context;
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let typed = {
            let answered = ask(world.infer(here.erased(binder.type_, context))).await?;
            parts.part(answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        levels.push(here.sort_level(&mut budget, type_type)?);
        let type_ = here.evaluate(&mut budget, context, binder.type_)?;
        if let Some(mark) = binder.mark {
            let at = here.part(binder.type_, context, None);
            ask(world.fits_class(at, type_, context, Fit::Mark(mark))).await?;
        }
        if keyed && binder.constant {
            running.key(here, (binders, index))?;
            running.note(false);
        } else if keyed {
            let mut runs = !constants::chosen(here, &mut budget, context, type_)?;
            if runs {
                let class = world.property(Property::Class, type_, context, world.whole_clock());
                let class = TypeClass::of_word(ask(class).await?.0);
                runs = constants::runs(class, binder.mark);
            }
            running.note(runs);
        }
        if binder.default != Default::Written && !binder.constant {
            let at = here.part(binder.type_, context, None);
            let given = matches!(binder.default, Default::Given(_));
            defaulted.push((index, at, binder.mark, type_, given));
        }
        if let Default::Given(default) = binder.default {
            let typed = {
                let answered = ask(world.check(Asked {
                    expected: Some(type_),
                    ..here.erased(default, context)
                }))
                .await?;
                parts.part(answered)
            };
            parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        }
        context = world.bind(context, type_, None);
    }
    let typed = {
        let answered = ask(world.infer(here.erased(result, context))).await?;
        parts.part(answered)
    };
    let type_type = typed.type_(world);
    let parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    levels.push(here.sort_level(&mut budget, type_type)?);
    if !defaulted.is_empty() {
        let result = here.evaluate(&mut budget, context, result)?;
        let erased = kind == luminus_terms::Kinded::Is(Kind::Erased);
        defaults_stand(asked, (defaulted, erased, result, context), world).await?;
    }
    let store = &world.store;
    let sort = store.value(Node::Sort {
        class: None,
        level: store.max(&levels),
    });
    answer(asked, (parts, sort), world).await
}

/// A binder that writes a default and is no key: its position, where it
/// stands, its mark, its type, and whether it gives the default.
type Defaulted = (usize, Asked, Option<luminus_terms::Class>, Value, bool);

/// Whether each default of a function type stands (`language/syntax.md`,
/// Defaults): on a binder that does not run, a key or any binder of an
/// erased callee, and on a token only `= _`. The binders of a
/// constructor's type are its former's, whose defaults are those of an
/// erased callee, then its fields, which run where a value of the type
/// it builds does: a default on a field of a type held `ghost` stands.
/// `defaulted` holds, of each binder with a default, where it stands,
/// its mark, its type and whether it gives the default; `result` is the
/// result of the function type, read in `context`.
#[rule]
fn defaults_stand<'b>(
    asked: Asked,
    (defaulted, erased, result, context): (Vec<Defaulted>, bool, Value, Context),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let here = Here::new(world, asked);
    let parameters = match world.block.declaration(asked.member) {
        Some(Declaration::Constructor { type_, former, .. })
            if type_ == asked.term && asked.context == Context::EMPTY =>
        {
            match world.block.declaration(former) {
                Some(Declaration::Former { parameters, .. }) => Some(parameters as usize),
                _ => return Err(here.refuse(Wrong::Malformed)),
            }
        }
        _ => None,
    };
    let fields_run = match parameters {
        Some(_) => {
            hold_of(asked, (result, context, None, Standing::Runs), world).await? != Hold::Ghost
        }
        None => !erased,
    };
    for (index, at, mark, type_, given) in defaulted {
        if !fields_run || parameters.is_some_and(|parameters| index < parameters) {
            continue;
        }
        let refused = match hold_of(at, (type_, at.context, mark, Standing::Runs), world).await? {
            Hold::Free | Hold::Linear => true,
            Hold::Tracked => given,
            Hold::Ghost => false,
        };
        if refused {
            return Err(world.fault(at, Wrong::DefaultWhereItRuns));
        }
    }
    Ok(())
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
    let asked_marks = binders_of(world, closure);
    let bounds = actions::parameters(world, closure);
    let of_member = asked.context == crate::world::Context::EMPTY
        && matches!(
            world.block.declaration(asked.member),
            Some(luminus_terms::Declaration::Definition { body: whole, .. }) if whole == asked.term
        );
    constants::function_kind(here, expected_kind, of_member)?;
    // A join point is code of the definition around it, compiled in its
    // copies: its keys are that definition's (`constants.rs`).
    let joins = of_join(world, asked);
    // Where the body stands: an erased function counts nothing, and the
    // body of a tracked one is tracked (`uses.rs`).
    let standing = match (asked.standing, expected_kind) {
        (Standing::Erased, _) | (_, Kind::Erased | Kind::Checked) => Standing::Erased,
        (_, Kind::Tracked) => Standing::Tracked,
        (_, Kind::Runs) => Standing::Runs,
    };
    let mut parts = Parts::default();
    let mut context = asked.context;
    let mut variables: Vec<Value> = Vec::new();
    let mut bound = Vec::new();
    let mut ended = false;
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let typed = {
            let answered = ask(world.infer(here.erased(binder.type_, context))).await?;
            parts.part(answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        here.sort_level(&mut budget, type_type)?;
        let type_ = here.evaluate(&mut budget, context, binder.type_)?;
        let asked_key = type_binder(world, closure, index).is_some_and(|asked| asked.constant);
        let closed = constants::function_binder(
            here,
            &mut budget,
            (binder.constant, asked_key),
            (expected_kind, of_member || joins),
            context,
            type_,
        )?;
        if let Some(mark) = binder.mark {
            let at = here.part(binder.type_, context, None);
            ask(world.fits_class(at, type_, context, Fit::Mark(mark))).await?;
        }
        let asked_type = reader
            .binder_type(&mut budget.work(), closure, &variables)
            .map_err(|wrong| here.refuse(wrong))?;
        let depth = world.depth(context);
        same(asked, (context, type_, asked_type), world).await?;
        let asked_mark = asked_marks.get(index).copied().flatten();
        if binder.mark != asked_mark {
            let at = here.part(binder.type_, context, None);
            let alike = Fit::Alike(binder.mark, asked_mark);
            ask(world.fits_class(at, type_, context, alike)).await?;
        }
        let hold = match standing {
            Standing::Erased => Hold::Ghost,
            _ => hold_of(here.asked, (type_, context, binder.mark, standing), world).await?,
        };
        // A binder in the program holds nothing chosen at compile time
        // (`properties/chooses.rs`).
        if standing == Standing::Runs && hold != Hold::Ghost && !closed {
            in_program(
                here.part(binder.type_, context, None),
                (type_, context),
                world,
            )
            .await?;
        }
        // A binder of a type no value of which can be built ends every
        // path of the body.
        let ends = !ended
            && standing != Standing::Erased
            && never_built(here.asked, (type_, context), world).await?;
        ended |= ends;
        variables.push(world.store.variable(depth));
        let variable = Variable {
            bound: match (closed, bounds.get(index).copied().unwrap_or(false)) {
                (true, _) => Bound::Constant,
                (false, true) => Bound::Program,
                (false, false) => Bound::Closed,
            },
            ..Variable::CLOSED
        };
        context = world.with_mark(
            world.bind_variable(context, (type_, None), variable),
            binder.mark,
        );
        bound.push(Binder {
            level: depth,
            hold,
            type_,
            context,
            site: binder.type_,
            ends,
        });
    }
    let result = reader
        .result(&mut budget.work(), closure, &variables)
        .map_err(|wrong| here.refuse(wrong))?;
    if standing == Standing::Runs && expected_kind == Kind::Runs {
        in_program(here.asked, (result, context), world).await?;
    }
    let mut parts = event(asked, (parts, Event::Binds(bound)), world).await?;
    let typed = {
        let answered = ask(world.check(Asked {
            standing,
            ..here.part(body, context, Some(result))
        }))
        .await?;
        parts.part(answered)
    };
    let body = Body {
        kind: expected_kind,
        result,
        context,
        standing,
        outer: world.depth(asked.context),
        of_member,
        join: joins,
    };
    let parts = place(asked, (parts, typed, Stands::Body(body)), world).await?;
    let parts = event(asked, (parts, Event::Close), world).await?;
    answer(asked, (parts, expected), world).await
}

/// Whether the function `asked` checks is that of the join point its
/// context binds last.
fn of_join(world: &World<'_>, asked: Asked) -> bool {
    let store = &world.store;
    let Some(value) = store.lookup(world.environment(asked.context), 0) else {
        return false;
    };
    let Node::Waits {
        head: Head::Join(statement),
        spine: Spine::NONE,
    } = store.node(value)
    else {
        return false;
    };
    let closure = store.statement_closure(statement).closure;
    if closure.source != Source::Work {
        return false;
    }
    let Form::Sequence { statements, .. } = world.block.form(closure.term) else {
        return false;
    };
    let cursor = store.statement_closure(statement).cursor;
    matches!(
        statements.read(statements.at(cursor)),
        Some((SequenceStatement::Join { value, .. }, _)) if value == asked.term
    )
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
    let mut parts = Parts::default();
    let (function_type, join) = match join_point(world, asked.context, function) {
        Some(type_) => (type_, true),
        None => {
            let typed = {
                let answered = ask(world.infer(here.part(function, asked.context, None))).await?;
                parts.part(answered)
            };
            let type_ = typed.type_(world);
            parts = place(asked, (parts, typed, Stands::Callee), world).await?;
            (type_, false)
        }
    };
    let builds = builds(here, function);
    // The level of the name of the join point called.
    let join_level = match (join, world.block.form(function)) {
        (true, Form::Variable(index)) => Some(world.depth(asked.context) - 1 - index),
        _ => None,
    };
    let mut budget = Budget::new();
    let function_type = here.read_type(&mut budget, function_type)?;
    let Node::FunctionType { kind, closure } = world.store.node(function_type) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let reader = here.reader();
    if reader.binders(closure) != arguments.len() {
        return Err(here.refuse(Wrong::Malformed));
    }
    let marks = binders_of(world, closure);
    // How the binders of a tracked function hold what they are given.
    let held_where = match (kind, asked.standing) {
        (Kind::Tracked, _) | (_, Standing::Tracked) => Standing::Tracked,
        _ => Standing::Runs,
    };
    let mut values: Vec<Value> = Vec::new();
    for index in 0..arguments.len() {
        let argument = arguments.get(index);
        let type_ = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?;
        // An argument of a type former, of a constructor's parameter, of
        // an erased function or for an erased binder is erased.
        let mark = marks.get(index).copied().flatten();
        let key = binder_key(world, closure, index);
        // The checker computes the argument of a key at a call that is
        // compiled, and each argument of a call of a function it runs
        // (`constants.rs`).
        let computed = asked.standing == Standing::Runs
            && match kind {
                Kind::Runs => key,
                Kind::Checked => !termination::erased_binder(here, &mut budget, mark, type_)?,
                Kind::Erased | Kind::Tracked => false,
            };
        if computed {
            let part = here.part(argument, asked.context, Some(type_));
            constants::computed(part, world).await?;
            if key && let Some(level) = join_level {
                constants::decided_since(here, level)?;
            }
        }
        let role = builds.role(index as u32);
        let erased = here.uncounted()
            || key
            || matches!(kind, Kind::Erased | Kind::Checked)
            || matches!(role, Role::Former | Role::Parameter)
            || termination::erased_binder(here, &mut budget, mark, type_)?
            // A binder that holds its value `ghost` by its class, as one
            // of a `ghost type` (`language/theory.md`, Counting).
            || (asked.standing != Standing::Erased
                && hold_of(here.asked, (type_, asked.context, mark, held_where), world).await?
                    == Hold::Ghost);
        let standing = match erased {
            true => Standing::Erased,
            false => asked.standing,
        };
        let typed = {
            let answered = ask(world.check(Asked {
                standing,
                ..here.part(argument, asked.context, Some(type_))
            }))
            .await?;
            parts.part(answered)
        };
        let at = At {
            type_,
            mark,
            standing: held_where,
        };
        let stands = Stands::Argument {
            term: argument,
            at,
            role,
        };
        parts = place(asked, (parts, typed, stands), world).await?;
        values.push(here.evaluate(&mut budget, asked.context, argument)?);
    }
    let value = match join {
        true => world.store.variable(0),
        false => here.evaluate(&mut budget, asked.context, function)?,
    };
    let result = match memory::outer_result(here, &mut budget, value, &values)? {
        Some(record) => record,
        None => reader
            .result(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?,
    };
    let call = Call {
        function,
        value,
        type_: function_type,
        kind,
        join: match (join, world.block.form(function)) {
            (true, Form::Variable(index)) => Some(index),
            _ => None,
        },
        builds,
        values,
        result,
    };
    let parts = event(asked, (parts, Event::Call(call)), world).await?;
    // A call of a function the checker runs gives a value form where code
    // runs (`constants.rs`).
    if kind == Kind::Checked && asked.standing == Standing::Runs {
        let value = here.evaluate(&mut budget, asked.context, asked.term)?;
        constants::value_form(here, &mut budget, value, Some(result))?;
    }
    answer(asked, (parts, result), world).await
}

/// Refuses a value in the program, of `type_` read in `context`, whose
/// type holds a function type with something chosen at compile time
/// (`properties/chooses.rs`): a value of it is held `ghost`, or is a key.
#[rule]
pub(crate) fn in_program<'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let chooses = world.property(Property::Chooses, type_, context, world.whole_clock());
    match ask(chooses).await?.0 {
        0 => Ok(()),
        _ => Err(world.fault(asked, Wrong::ChosenInProgram)),
    }
}

/// What a call of `function` builds.
fn builds(here: Here<'_, '_>, function: luminus_terms::Term) -> Builds {
    let world = here.world;
    let Form::Mention(target, site) = world.block.form(function) else {
        return Builds::Nothing;
    };
    let (global, _) = here.reader().global(
        crate::values::Source::Work,
        crate::values::Instance::OWN,
        target,
        site,
    );
    let block = world.source(global.source);
    match block.declaration(global.member) {
        Some(Declaration::Former { .. }) => Builds::Former,
        Some(Declaration::Constructor { former, .. }) => match block.declaration(former) {
            Some(Declaration::Former { parameters, .. }) => Builds::Constructor { parameters },
            _ => Builds::Nothing,
        },
        _ => Builds::Nothing,
    }
}

/// Whether the binder `index` of the function type of `closure` is
/// written a key.
fn binder_key(world: &World<'_>, closure: crate::values::Closure, index: usize) -> bool {
    type_binder(world, closure, index).is_some_and(|binder| binder.constant)
}

/// The binder `index` of the function type of `closure`, as written.
fn type_binder(
    world: &World<'_>,
    closure: crate::values::Closure,
    index: usize,
) -> Option<luminus_terms::Binder> {
    match world.source(closure.source).form(closure.term) {
        Form::FunctionType { binders, .. } if index < binders.len() => Some(binders.get(index)),
        _ => None,
    }
}
