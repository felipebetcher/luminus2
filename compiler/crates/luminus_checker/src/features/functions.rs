//! Functions (`language/syntax.md`, Functions): function types, functions
//! and calls.
//!
//! A function type is a type where each binder is one and so is its
//! result, under the binders, and a binder's mark fits the class of its
//! type (`properties`); it stands at the `max` of their levels. A
//! function is checked against a function type of its kind, binder for
//! binder, and its body against the result. A call gives each binder an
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
use crate::features::actions::{self, Bound};
use crate::features::constants::{self, Running};
use crate::features::held::Held;
use crate::features::properties::class::TypeClass;
use crate::features::properties::{Fit, Property, binders_of};
use crate::features::sequences::join_point;
use crate::features::termination::{self, Reached, Reaching};
use crate::features::uses::{
    self, Binder, Counting, Hold, Place, Standing, captures, close, hold_of, never_built,
};
use crate::questions::{Check, Infer};
use crate::values::{Head, Level, Node, Source, Spine, Value};
use crate::world::{Asked, Context, Typed, Wrong};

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
    // The binders a key's type may not name (`constants.rs`).
    let keyed = (0..binders.len()).any(|index| binders.get(index).constant);
    let mut running = Running::default();
    let mut context = asked.context;
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let typed = ask(world.infer(here.erased(binder.type_, context))).await?;
        reaching.add(world, typed);
        levels.push(here.type_level(&mut budget, typed)?);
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
        if let Default::Given(default) = binder.default {
            let typed = ask(world.check(Asked {
                expected: Some(type_),
                ..here.erased(default, context)
            }))
            .await?;
            reaching.add(world, typed);
        }
        context = world.bind(context, type_, None);
    }
    let typed = ask(world.infer(here.erased(result, context))).await?;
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
    let mut reaching = Reaching::default();
    let mut context = asked.context;
    let mut variables: Vec<Value> = Vec::new();
    let mut bound = Vec::new();
    let mut ended = false;
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let typed = ask(world.infer(here.erased(binder.type_, context))).await?;
        reaching.add(world, typed);
        here.type_level(&mut budget, typed)?;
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
        let rule6 = bounds.get(index).copied().unwrap_or(Bound::CLOSED);
        context = world.with_mark(
            world.bind_bound(context, (type_, None), Held::default(), rule6),
            binder.mark,
        );
        if closed {
            context = world.with_closed(context);
        }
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
    let typed = ask(world.check(Asked {
        standing,
        ..here.part(body, context, Some(result))
    }))
    .await?;
    // Nothing runs in an erased function; what the body of any other
    // runs is bound in it (`actions.rs`).
    if expected_kind == luminus_terms::Kind::Erased {
        here.runs_nothing(world.answer(typed).reached)?;
    }
    // The body's value is the result, which counts once; the binders
    // close here, and what is left of a function written inside another
    // is what it captures.
    let outer = world.depth(asked.context);
    let uses = match standing {
        // An erased function counts nothing, and mentions what its body
        // does.
        Standing::Erased => {
            let mut counting = Counting::default();
            counting.add(world, typed);
            counting.mentioned(outer).uses(world)
        }
        _ => {
            let mut counting = Counting::default();
            if ended {
                counting.diverge();
            }
            let flows = counting.add(world, typed);
            // A result held `ghost` by the class of its type counts
            // nothing of what flows into it.
            if !flows.is_empty() {
                let hold = hold_of(here.asked, (result, context, None, standing), world).await?;
                counting.place(here, flows, Place::Result(hold))?;
            }
            let counting = close(here.asked, (counting, bound), world).await?;
            match (asked.context == crate::world::Context::EMPTY, standing) {
                (true, _) => counting.uses(world),
                // Every outer variable a tracked lambda mentions is erased
                // there.
                (false, Standing::Tracked) => counting.mentioned(outer).uses(world),
                (false, _) => {
                    let join = of_join(world, asked);
                    captures(here.asked, (counting.clone(), join), world).await?;
                    counting.uses(world)
                }
            }
        }
    };
    // What a function written inside another captures is objective
    // (LUS4028), but for that of a join point, which is code of the one
    // around.
    if asked.context != crate::world::Context::EMPTY && !of_join(world, asked) {
        let at = Asked {
            context,
            ..here.asked
        };
        uses::objective_captures(at, (uses, outer, expected_kind, result), world).await?;
    }
    // The body of a function that is erased or tracked has to end, and
    // takes what it holds there. The result of the function a definition
    // that runs is holds what the definition holds; any other function's
    // result is taken.
    let runs = matches!(
        expected_kind,
        luminus_terms::Kind::Runs | luminus_terms::Kind::Checked
    );
    let body_of = |reached| world.body_of(expected_kind, reached);
    let held = match (runs, of_member) {
        (false, _) => {
            let reached = here.standing_where_ends(&mut budget, typed, result)?;
            here.ends_here(reached)?;
            reaching.add_reached(world, body_of(reached));
            Held::default()
        }
        (true, true) => {
            let answer = world.answer(typed);
            reaching.add_reached(world, body_of(answer.reached));
            answer.held
        }
        (true, false) => {
            reaching.add_reached(world, body_of(world.standing(typed)));
            Held::default()
        }
    };
    Ok(here.typed_counted(expected, reaching, held, uses))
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
    let mut counting = Counting::default();
    let (function_type, reached, held, join) = match join_point(world, asked.context, function) {
        Some(type_) => (type_, Reached::default(), Held::default(), true),
        None => {
            let typed = ask(world.infer(here.part(function, asked.context, None))).await?;
            let flows = counting.add(world, typed);
            counting.place(here, flows, Place::Once)?;
            let answer = world.answer(typed);
            (answer.type_, answer.reached, answer.held, false)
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
    let mut given = Vec::with_capacity(arguments.len());
    let mut fields = Vec::new();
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
        let erased = here.uncounted()
            || key
            || matches!(kind, Kind::Erased | Kind::Checked)
            || match builds {
                Builds::Former => true,
                Builds::Constructor { parameters } => (index as u32) < parameters,
                Builds::Nothing => false,
            }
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
        let typed = ask(world.check(Asked {
            standing,
            ..here.part(argument, asked.context, Some(type_))
        }))
        .await?;
        let flows = counting.add(world, typed);
        if !flows.is_empty() {
            let hold = hold_of(here.asked, (type_, asked.context, mark, held_where), world).await?;
            match builds {
                // A constructor's fields flow out of the value built.
                Builds::Constructor { parameters } => {
                    let field = (index as u32).saturating_sub(parameters);
                    counting.flow(Counting::slotted(flows, hold, false, field));
                }
                _ => counting.place(here, flows, Place::Binder(hold))?,
            }
        }
        // An argument of a type former, or of a constructor's parameter,
        // holds nothing where it stands; a constructor's field holds what
        // the argument holds, under it; any other argument is taken.
        let answer = world.answer(typed);
        let reached = match builds {
            Builds::Former => answer.reached,
            Builds::Constructor { parameters } => {
                if let Some(field) = (index as u32).checked_sub(parameters) {
                    fields.push((field, answer.held));
                }
                answer.reached
            }
            Builds::Nothing => world.standing(typed),
        };
        // What may not end is given to no erased binder.
        if world.may_not_end(world.standing(typed))
            && termination::erased_binder(
                here,
                &mut budget,
                binder_mark(world, closure, index),
                type_,
            )?
        {
            let reached = match builds {
                Builds::Nothing => here.standing_where_ends(&mut budget, typed, type_)?,
                Builds::Former | Builds::Constructor { .. } => reached,
            };
            here.ends_here(reached)?;
        }
        let value = here.evaluate(&mut budget, asked.context, argument)?;
        values.push(value);
        given.push(actions::Given {
            term: argument,
            typed,
            reached,
            type_,
            mark: binder_mark(world, closure, index),
            value,
        });
    }
    let result = reader
        .result(&mut budget.work(), closure, &values)
        .map_err(|wrong| here.refuse(wrong))?;
    let callee = actions::Callee {
        value: match join {
            true => world.store.variable(0),
            false => here.evaluate(&mut budget, asked.context, function)?,
        },
        type_: function_type,
        reached,
        join: match (join, world.block.form(function)) {
            (true, Form::Variable(index)) => Some(index),
            _ => None,
        },
        builds: !matches!(builds, Builds::Nothing),
    };
    let calling = actions::called(asked, (callee, given), world).await?;
    let mut reaching = Reaching::default();
    reaching.add_reached(
        world,
        termination::called(
            here,
            &mut budget,
            (function, reached, join),
            function_type,
            &values,
        )?,
    );
    reaching.add_reached(world, calling.own);
    for reached in calling.arguments {
        reaching.add_reached(world, reached);
    }
    let held = match builds {
        Builds::Former => Held::default(),
        Builds::Constructor { .. } => world.built_held(fields),
        Builds::Nothing => {
            let (held, taken) = world.called_held(held);
            reaching.add_reached(world, taken);
            held
        }
    };
    // A call of a function the checker runs gives a value form where code
    // runs (`constants.rs`).
    if kind == Kind::Checked && asked.standing == Standing::Runs {
        let value = here.evaluate(&mut budget, asked.context, asked.term)?;
        constants::value_form(here, &mut budget, value, Some(result))?;
    }
    // A call that gives a value of a type no value of which can be
    // built never returns.
    if !here.uncounted()
        && matches!(builds, Builds::Nothing)
        && never_built(here.asked, (result, asked.context), world).await?
    {
        counting.diverge();
    }
    // A call of an erased function stands only where no value must
    // exist.
    if kind == Kind::Erased && !here.uncounted() {
        let flows = counting.add_uses(world, world.erased_function_uses(asked.term));
        counting.flow(flows);
    }
    Ok(here.typed_counted(result, reaching, held, counting.uses(world)))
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

/// What a call of `function` builds, as what may not end is followed
/// through it (`held.rs`).
#[derive(Clone, Copy)]
enum Builds {
    /// A type: its arguments stand.
    Former,
    /// A value of a `type`, whose fields follow its parameters.
    Constructor {
        parameters: u32,
    },
    Nothing,
}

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

/// The mark of the binder `index` of the function type of `closure`, as
/// written.
fn binder_mark(
    world: &World<'_>,
    closure: crate::values::Closure,
    index: usize,
) -> Option<luminus_terms::Class> {
    type_binder(world, closure, index).and_then(|binder| binder.mark)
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
