//! Tuples (`language/syntax.md`, Tuple types): a tuple type is a type
//! where each field's type is one, under the fields before it; a tuple is
//! checked against one field by field; a projection has the type of its
//! field at the fields before it. A record, a `type` of one constructor,
//! is projected as a tuple is, its fields those of its constructor at
//! the parameters of its type; so is a value a branch knows to be of
//! one constructor, its fields those of that constructor
//! (`language/memory.md`, Records).

use crate::values::Closure;
use crate::values::Instance;
use crate::values::Values as ValueList;
use luminus_rules::InRun;
use luminus_rules::Root;
use luminus_rules::waits;
use luminus_rules::{Array, Feature, Refusal, ask, indices, require, rule};
use luminus_terms::{Class, Declaration, Default, Form};

use crate::World;
use crate::evaluate::Reader;
use crate::features::answers::{At, Parts, Stands, answer, place};
use crate::features::properties::Fit;
use crate::features::properties::proofs::Reading;
use crate::features::taking_apart::{constructor_binders, record_binders};
use crate::features::{Head, Here, computed, evaluated, head_of, stepped};
use crate::questions::{Check, Infer};
use crate::values::{Global, Level, Node, Value};
use crate::waiting::Budget;
use crate::world::{Asked, Standing, Typed, Wrong};

pub struct Tuples;
impl Feature for Tuples {}

#[rule]
pub(crate) fn infer_tuple_type<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::TupleType { binders } = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut budget = Budget::new();
    let mut parts = Parts::default();
    let mut levels: Array<Level> = Array::new();
    let mut context = asked.context;
    for index in indices(0..binders.len()) {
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
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(
                here.in_run(region)
                    .type_written(type_type, (context, binder.type_)),
            )
        };
        let (level, type_);
        (budget, (level, type_)) = computed(asked, budget, step, world).await?;
        levels = levels.with(level, world);
        if let Some(mark) = binder.mark {
            let at = here.part(binder.type_, context, None);
            require(world.fits(at, type_, context, Fit::Mark(mark)), &[], ()).await;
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
        level: world.max(levels.read(world)),
    });
    answer(asked, (parts, sort), world).await
}

#[rule]
pub(crate) fn check_tuple<'w, 'b>(question: Check, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let expected = asked.expected.expect("a question to check names a type");
    let Form::Tuple { fields } = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let expected_head = head_of(asked, (expected, Head::Type), world).await?;
    let reader = here.reader();
    let mismatch = move || {
        here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        })
    };
    // A tuple type, or a proof of an equality that stands for a record:
    // its fields are the record's (`language/theory.md`, Conversion and
    // equality, the rows).
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(fields_expected(
            here.in_run(region),
            reader.in_run(region),
            (expected, expected_head),
        ))
    };
    let (mut budget, record) = {
        let (budget, record) = computed(asked, Budget::new(), step, world).await?;
        let record =
            record.map(|record| record.map(|(closure, given)| (closure, Array::of(given, world))));
        (budget, record)
    };
    let Some(record) = record else {
        return Err(mismatch());
    };
    let (closure, given) = match record {
        Some(record) => record,
        None if fields.is_empty() => {
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(no_field_record(reader.in_run(region), expected_head))
            };
            let (_, no_field) = computed(asked, budget, step, world).await?;
            return match no_field {
                true => answer(asked, (Parts::default(), expected), world).await,
                false => Err(mismatch()),
            };
        }
        None => return Err(mismatch()),
    };
    let first = given.len();
    if reader.binders(closure) != first + fields.len() {
        return Err(mismatch());
    }
    let mut parts = Parts::default();
    let mut values = given;
    // What flows out of each field flows out of the tuple, with how its
    // field holds it (`uses.rs`).
    let standing = match asked.standing {
        Standing::Tracked => Standing::Tracked,
        _ => Standing::Runs,
    };
    for index in indices(0..fields.len()) {
        let field = fields.get(index);
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(
                reader
                    .in_run(region)
                    .binder_type(closure, values.read(world)),
            )
        };
        let type_;
        (budget, type_) = computed(asked, budget, step, world).await?;
        let mark = world.binder_mark(closure, first + index);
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
        let value;
        (budget, value) = evaluated(asked, budget, (asked.context, field), world).await?;
        values = values.with(value, world);
    }
    answer(asked, (parts, expected), world).await
}

#[rule]
pub(crate) fn infer_projection<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Projection { value, field } = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.part(value, asked.context, None))).await?;
        parts.part(answered)
    };
    let type_ = head_of(asked, (typed.type_(world), Head::Type), world).await?;
    let reader = here.reader();
    let (mut budget, whole) =
        evaluated(asked, Budget::new(), (asked.context, value), world).await?;
    // The binders the fields are read from, and the values they are
    // read under before the first field: none for a tuple type, the
    // parameters of the type, under the binders of the constructor the
    // value is of, or of a record's one constructor.
    let (closure, before) = match world.store.node(type_) {
        Node::TupleType(closure) => (closure, Array::new()),
        Node::Rigid {
            global,
            instance,
            arguments,
        } => {
            let head = head_of(asked, (whole, Head::Weak), world).await?;
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(whole_binders(
                    here.in_run(region),
                    reader.in_run(region),
                    head,
                    (global, instance, arguments),
                ))
            };
            let (spent, (closure, before)) = stepped(asked, budget, step, world).await?;
            budget = spent;
            (closure, Array::of(before, world))
        }
        _ => return Err(here.refuse(Wrong::Malformed)),
    };
    if before.len() + field as usize >= reader.binders(closure) {
        return Err(here.refuse(Wrong::Malformed));
    }
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(field_type(
            reader.in_run(region),
            (whole, field),
            closure,
            before,
        ))
    };
    let (_, field_type) = computed(asked, budget, step, world).await?;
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

/// The `type` a constructor builds a value of.
#[waits]
fn constructor_of<'w, 'b>(
    reader: Reader<'w, 'b>,
    constructor: Global,
) -> Result<Option<Global>, Wrong> {
    Ok(match reader.declaration_whole(constructor).await? {
        Some((Declaration::Constructor { former, .. }, _)) => Some(Global {
            source: constructor.source,
            member: former,
        }),
        _ => None,
    })
}

/// Whether `type_`, at its weak head, is a `type` of one constructor with
/// no field and no index, whose one value a tuple of no field is.
#[waits]
fn no_field_record<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<bool, Wrong> {
    let Node::Rigid { global, .. } = reader.store().node(type_) else {
        return Ok(false);
    };
    let block = reader.world.source(global.source);
    let [constructor] = *block.constructors(global.member) else {
        return Ok(false);
    };
    let constructor = Global {
        source: global.source,
        member: constructor,
    };
    Ok(reader.record_fields(constructor).await? == Some(0))
}

/// The binders of the fields of a value of `expected`, at its weak head
/// `expected_head`: of a tuple type, given nothing; of a proof of an
/// equality that stands for a record, that record's, or none; none for
/// any other type.
#[waits]
fn fields_expected<'w, 'b>(
    here: Here<'w, 'b>,
    reader: Reader<'w, 'b>,
    (expected, expected_head): (Value, Value),
) -> Result<Option<Option<(Closure, Vec<Value>)>>, Wrong> {
    if let Node::TupleType(closure) = reader.world.store.node(expected_head) {
        return Ok(Some(Some((closure, Vec::new()))));
    }
    let head = here.weak_head(expected).await?;
    Ok(match reader.as_equality(head) {
        Some(_) => Some(reader.record_closure(expected_head).await?),
        None => None,
    })
}

/// The binders of a value of the `type` `global` at `arguments`, and the
/// parameters they are read at: of the constructor `head` is, where it is
/// one of that `type`, or of the record.
#[waits]
fn whole_binders<'w, 'b>(
    here: Here<'w, 'b>,
    reader: Reader<'w, 'b>,
    head: Value,
    (global, instance, arguments): (Global, Instance, ValueList),
) -> Result<(Closure, Vec<Value>), Refusal> {
    let constructor = reader
        .rigid_parts(head)
        .map(|(constructor, _, _)| constructor);
    let built = match constructor {
        Some(constructor) => constructor_of(reader, constructor)
            .await
            .map_err(|wrong| here.refuse(wrong))?,
        None => None,
    };
    match constructor {
        Some(constructor) if built == Some(global) => {
            constructor_binders(
                here,
                constructor,
                instance,
                here.world.store.list(arguments),
            )
            .await
        }
        _ => record_binders(here, global, instance, arguments).await,
    }
}

/// The type of the field `field` of `whole`, of the binders of `closure`
/// after `before`, the fields before it each a projection of `whole`.
#[waits]
fn field_type<'w, 'b>(
    reader: Reader<'w, 'b>,
    (whole, field): (Value, u32),
    closure: Closure,
    before: Array<Value>,
) -> Result<Value, Wrong> {
    let mut before = before.read(reader.world);
    for index in 0..field {
        before = reader.with(before, reader.project(whole, index).await?);
    }
    reader.binder_type(closure, before).await
}
