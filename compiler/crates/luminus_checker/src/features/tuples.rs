//! Tuples (`language/syntax.md`, Tuple types): a tuple type is a type
//! where each field's type is one, under the fields before it; a tuple is
//! checked against one field by field; a projection has the type of its
//! field at the fields before it. A record, a `type` of one constructor,
//! is projected as a tuple is, its fields those of its constructor at
//! the parameters of its type; so is a value a branch knows to be of
//! one constructor, its fields those of that constructor
//! (`language/memory.md`, Records).

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Class, Declaration, Default, Form, Read};

use crate::World;
use crate::evaluate::{Budget, Reader};
use crate::features::answers::{At, Parts, Stands, answer, place};
use crate::features::properties::proofs::Reading;
use crate::features::properties::{Fit, binders_of};
use crate::features::uses::Standing;
use crate::features::{Head, Here, head_of};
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
    let mut parts = Parts::default();
    let mut levels: Vec<Level> = Vec::new();
    let mut context = asked.context;
    for index in 0..binders.len() {
        let binder = binders.get(index);
        // A key is a binder of a function (`constants.rs`).
        if binder.constant {
            return Err(here.refuse(Wrong::KeyOutOfPlace));
        }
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
        // A default is checked once, here, against its field's type
        // (`language/syntax.md`, Defaults).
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
    let store = &world.store;
    let sort = store.value(Node::Sort {
        class: None,
        level: store.max(&levels),
    });
    answer(asked, (parts, sort), world).await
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
    let expected_head = head_of(asked, (expected, Head::Type), world).await?;
    let reader = here.reader();
    let mismatch = || {
        here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        })
    };
    // A tuple type, or a proof of an equality that stands for a record:
    // its fields are the record's (`language/theory.md`, Conversion and
    // equality, the rows).
    let record = match world.store.node(expected_head) {
        Node::TupleType(closure) => Some((closure, Vec::new())),
        _ if reader
            .as_equality(here.weak_head(&mut budget, expected)?)
            .is_some() =>
        {
            reader
                .record_closure(&mut budget.work(), expected_head)
                .map_err(|wrong| here.refuse(wrong))?
        }
        _ => return Err(mismatch()),
    };
    let (closure, given) = match record {
        Some(record) => record,
        None if fields.is_empty() && no_field_record(reader, expected_head) => {
            return answer(asked, (Parts::default(), expected), world).await;
        }
        None => return Err(mismatch()),
    };
    let first = given.len();
    if reader.binders(closure) != first + fields.len() {
        return Err(mismatch());
    }
    let mut parts = Parts::default();
    let mut values: Vec<Value> = given;
    let marks = binders_of(world, closure);
    // What flows out of each field flows out of the tuple, with how its
    // field holds it (`uses.rs`).
    let standing = match asked.standing {
        Standing::Tracked => Standing::Tracked,
        _ => Standing::Runs,
    };
    for index in 0..fields.len() {
        let field = fields.get(index);
        let type_ = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?;
        let mark = marks.get(first + index).copied().flatten();
        let erased = here.uncounted() || mark == Some(Class::Ghost);
        let typed = {
            let answered = ask(world.check(Asked {
                standing: if erased {
                    Standing::Erased
                } else {
                    asked.standing
                },
                ..here.part(field, asked.context, Some(type_))
            }))
            .await?;
            parts.part(answered)
        };
        let at = At {
            type_,
            mark,
            standing,
        };
        let stands = Stands::Field {
            field: index as u32,
            at,
        };
        parts = place(asked, (parts, typed, stands), world).await?;
        values.push(here.evaluate(&mut budget, asked.context, field)?);
    }
    answer(asked, (parts, expected), world).await
}

#[rule]
pub(crate) fn infer_projection<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Projection { value, field } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.part(value, asked.context, None))).await?;
        parts.part(answered)
    };
    let mut budget = Budget::new();
    let type_ = head_of(asked, (typed.type_(world), Head::Type), world).await?;
    let reader = here.reader();
    let whole = here.evaluate(&mut budget, asked.context, value)?;
    // The binders the fields are read from, and the values they are
    // read under before the first field: none for a tuple type, the
    // parameters of the type, under the binders of the constructor the
    // value is of, or of a record's one constructor.
    let (closure, mut before) = match world.store.node(type_) {
        Node::TupleType(closure) => (closure, Vec::new()),
        Node::Rigid {
            global,
            instance,
            arguments,
        } => match reader.rigid_parts(head_of(asked, (whole, Head::Weak), world).await?) {
            Some((constructor, _, _)) if constructor_of(here, constructor) == Some(global) => {
                let arguments = world.store.list(arguments).to_vec();
                constructor_binders(here, &mut budget, constructor, instance, arguments)?
            }
            _ => record_binders(here, &mut budget, global, instance, arguments)?,
        },
        _ => return Err(here.refuse(Wrong::Malformed)),
    };
    if before.len() + field as usize >= reader.binders(closure) {
        return Err(here.refuse(Wrong::Malformed));
    }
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
    let parts = place(asked, (parts, typed, Stands::Projected(field)), world).await?;
    answer(asked, (parts, field_type), world).await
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
    let Some(Declaration::Former { .. }) = reader.declaration(former) else {
        return Err(refuse(Wrong::Malformed));
    };
    let block = world.source(former.source);
    let arguments = world.store.list(arguments).to_vec();
    let [constructor] = *block.constructors(former.member) else {
        return Err(refuse(Wrong::Malformed));
    };
    let constructor = Global {
        source: former.source,
        member: constructor,
    };
    constructor_binders(here, budget, constructor, instance, arguments)
}

/// The `type` a constructor builds a value of.
fn constructor_of(here: Here<'_, '_>, constructor: Global) -> Option<Global> {
    match here
        .world
        .source(constructor.source)
        .declaration(constructor.member)
    {
        Some(Declaration::Constructor { former, .. }) => Some(Global {
            source: constructor.source,
            member: former,
        }),
        _ => None,
    }
}

/// The binders of a constructor read under `instance`, and the
/// parameters of its type among `arguments`, which start with them.
fn constructor_binders(
    here: Here<'_, '_>,
    budget: &mut Budget,
    constructor: Global,
    instance: Instance,
    arguments: Vec<Value>,
) -> Result<(Closure, Vec<Value>), Refusal> {
    let world = here.world;
    let reader = here.reader();
    let refuse = |wrong| here.refuse(wrong);
    let parameters = reader
        .parameters_of_constructor(constructor)
        .map_err(refuse)? as usize;
    let parameters = arguments
        .get(..parameters)
        .ok_or_else(|| refuse(Wrong::Malformed))?
        .to_vec();
    let declaration = world
        .source(constructor.source)
        .declaration(constructor.member)
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let declared = reader
        .evaluate(
            &mut budget.work(),
            constructor.source,
            instance,
            Environment::EMPTY,
            declaration.type_(),
        )
        .map_err(refuse)?;
    match world.store.node(declared) {
        Node::FunctionType { closure, .. } => Ok((closure, parameters)),
        _ => Err(refuse(Wrong::Malformed)),
    }
}

/// Whether `type_`, at its weak head, is a `type` of one constructor with
/// no field and no index, whose one value a tuple of no field is.
fn no_field_record(reader: Reader<'_, '_>, type_: Value) -> bool {
    let Node::Rigid { global, .. } = reader.store().node(type_) else {
        return false;
    };
    let block = reader.world.source(global.source);
    let [constructor] = *block.constructors(global.member) else {
        return false;
    };
    let constructor = Global {
        source: global.source,
        member: constructor,
    };
    reader.record_fields(constructor) == Some(0)
}
