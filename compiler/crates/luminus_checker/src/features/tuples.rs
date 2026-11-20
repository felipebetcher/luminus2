//! Tuples (`language/syntax.md`, Tuple types): a tuple type is a type
//! where each field's type is one, under the fields before it; a tuple is
//! checked against one field by field; a projection has the type of its
//! field at the fields before it. A record, a `type` of one constructor,
//! is projected as a tuple is, its fields those of its constructor at
//! the parameters of its type.

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Class, Declaration, Form, Read};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::properties::proofs::Reading;
use crate::features::properties::{Fit, binders_of};
use crate::features::termination::Reaching;
use crate::features::uses::{Counting, Standing, hold_of};
use crate::questions::{Check, Infer};
use crate::values::{Closure, Environment, Global, Instance, Level, Node, Value};
use crate::world::{Asked, Typed, Wrong};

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
    let mut reaching = Reaching::default();
    let mut levels: Vec<Level> = Vec::new();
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
        context = world.bind(context, type_, None);
    }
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
pub(crate) fn check_tuple<'b>(question: Check, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let expected = asked.expected.expect("a question to check names a type");
    let Form::Tuple { fields } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut budget = Budget::new();
    let expected_head = here.read_type(&mut budget, expected)?;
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
    let mut reaching = Reaching::default();
    let mut held = Vec::with_capacity(fields.len());
    let mut values: Vec<Value> = Vec::new();
    let marks = binders_of(world, closure);
    // What flows out of each field flows out of the tuple, with how its
    // field holds it (`uses.rs`).
    let mut counting = Counting::default();
    let standing = match asked.standing {
        Standing::Tracked => Standing::Tracked,
        _ => Standing::Runs,
    };
    for index in 0..fields.len() {
        let field = fields.get(index);
        let type_ = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?;
        let mark = marks.get(index).copied().flatten();
        let erased = here.uncounted() || mark == Some(Class::Ghost);
        let typed = ask(world.check(Asked {
            standing: if erased {
                Standing::Erased
            } else {
                asked.standing
            },
            ..here.part(field, asked.context, Some(type_))
        }))
        .await?;
        held.push((index as u32, reaching.add_passing(world, typed)));
        let flows = counting.add(world, typed);
        if !flows.is_empty() {
            let hold = hold_of(here.asked, (type_, asked.context, mark, standing), world).await?;
            counting.flow(Counting::slotted(flows, hold, true));
        }
        values.push(here.evaluate(&mut budget, asked.context, field)?);
    }
    let held = world.built_held(held);
    Ok(here.typed_counted(expected, reaching, held, counting.uses(world)))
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
    let type_ = here.read_type(&mut budget, world.answer(typed).type_)?;
    let reader = here.reader();
    // The binders the fields are read from, and the values they are
    // read under before the first field: none for a tuple type, the
    // parameters of a record's type for its constructor.
    let (closure, mut before) = match world.store.node(type_) {
        Node::TupleType(closure) => (closure, Vec::new()),
        Node::Rigid {
            global,
            instance,
            arguments,
        } => record_binders(here, &mut budget, global, instance, arguments)?,
        _ => return Err(here.refuse(Wrong::Malformed)),
    };
    if before.len() + field as usize >= reader.binders(closure) {
        return Err(here.refuse(Wrong::Malformed));
    }
    let whole = here.evaluate(&mut budget, asked.context, value)?;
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
    // A field of a proof is read only where it is a proposition.
    let reading = Reading {
        whole: type_,
        context: asked.context,
        read: field_type,
        read_context: asked.context,
        taken_apart: false,
    };
    ask(world.reads_proof(asked, reading)).await?;
    let mut reaching = Reaching::default();
    let (held, taken) = world.field_held(reaching.add_passing(world, typed), field);
    reaching.add_reached(world, taken);
    // What flows out is the field of what the value is.
    let mut counting = Counting::default();
    let flows = counting.add(world, typed);
    counting.flow(Counting::projected(world, flows, field));
    Ok(here.typed_counted(field_type, reaching, held, counting.uses(world)))
}

/// The binders of the constructor of a record's type, a `type` of one
/// constructor and no index applied, and the parameters it is read at.
pub(crate) fn record_binders(
    here: Here<'_, '_>,
    budget: &mut Budget,
    former: Global,
    instance: Instance,
    arguments: crate::values::Values,
) -> Result<(Closure, Vec<Value>), Refusal> {
    let world = here.world;
    let reader = here.reader();
    let refuse = |wrong| here.refuse(wrong);
    let Some(Declaration::Former { parameters, .. }) = reader.declaration(former) else {
        return Err(refuse(Wrong::Malformed));
    };
    let block = world.source(former.source);
    let arguments = world.store.list(arguments).to_vec();
    let [constructor] = *block.constructors(former.member) else {
        return Err(refuse(Wrong::Malformed));
    };
    if arguments.len() < parameters as usize {
        return Err(refuse(Wrong::Malformed));
    }
    let arguments = arguments[..parameters as usize].to_vec();
    let declaration = block
        .declaration(constructor)
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let declared = reader
        .evaluate(
            &mut budget.work(),
            former.source,
            instance,
            Environment::EMPTY,
            declaration.type_(),
        )
        .map_err(refuse)?;
    match world.store.node(declared) {
        Node::FunctionType { closure, .. } => Ok((closure, arguments)),
        _ => Err(refuse(Wrong::Malformed)),
    }
}
