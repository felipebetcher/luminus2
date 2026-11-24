//! Tuples (`language/syntax.md`, Tuple types): a tuple type is a type
//! where each field's type is one, under the fields before it; a tuple is
//! checked against one field by field; a projection has the type of its
//! field at the fields before it. A record, a `type` of one constructor,
//! is projected as a tuple is, its fields those of its constructor at
//! the parameters of its type; so is a value a branch knows to be of
//! one constructor, its fields those of that constructor
//! (`language/memory.md`, Records). A quotient has no field: only a
//! `match` reads its class. Which fields a value has is read in one place,
//! `fielded`, which the elaborator reads too, to find a field by its name.

use crate::values::Closure;
use crate::values::Instance;
use crate::values::Values as ValueList;
use luminus_rules::{Array, Feature, InRun, Refusal, ask, indices, region, require, waits};
use luminus_terms::{Declaration, Default, Form, Kind};

use crate::World;
use crate::evaluate::Reader;
use crate::features::answers::{At, Parts, Stands, answer, place};
use crate::features::properties::Fit;
use crate::features::properties::proofs::Reading;
use crate::features::taking_apart::{constructor_binders, record_binders};
use crate::features::typing::CalleeBinders;
use crate::features::{Head, Here, evaluated, head_of};
use crate::questions::{Check, Infer};
use crate::values::{Global, Level, Node, Value};
use crate::world::{Asked, Typed, Wrong};

pub struct Tuples;
impl Feature for Tuples {}

#[waits]
pub(crate) fn infer_tuple_type<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let Form::TupleType { binders } = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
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
            let part_question = world.infer(here.part(binder.type_, context, None));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let (level, type_) = here
            .type_written(type_type, (context, binder.type_))
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        levels = levels.with(level, world);
        if let Some(mark) = binder.mark {
            let at = here.part(binder.type_, context, None);
            require(world.fits(at, type_, context, Fit::Mark(mark)), &[], ()).await;
        }
        // A default is checked once, here, against its field's type
        // (`language/syntax.md`, Defaults).
        if let Default::Given(default) = binder.default {
            let typed = {
                let part_question = world.check(Asked {
                    expected: Some(type_),
                    ..here.part(default, context, None)
                });
                let answered = ask(part_question).await?;
                parts.part(part_question, answered)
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

#[waits]
pub(crate) fn check_tuple<'w, 'b>(question: Check, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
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
    let record = fields_expected(here, reader, (expected, expected_head))
        .await?
        .map(|record| record.map(|(closure, given)| (closure, Array::of(given, world))));
    let Some(record) = record else {
        return Err(mismatch());
    };
    let (closure, given) = match record {
        Some(record) => record,
        None if fields.is_empty() => {
            let no_field = no_field_record(reader, expected_head)
                .await
                .map_err(|wrong| here.refuse(wrong))?;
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
    // field holds it, and a field marked `ghost` counts nothing (`uses.rs`).
    for index in indices(0..fields.len()) {
        let field = fields.get(index);
        let type_ = reader
            .binder_type(closure, values.read(world))
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        let mark = world.binder_mark(closure, first + index);
        let typed = {
            let part_question = world.check(here.part(field, asked.context, Some(type_)));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let at = At {
            type_,
            mark,
            of: Kind::Runs,
        };
        let stands = Stands::Field {
            field: index as u32,
            at,
        };
        parts = place(asked, (parts, typed, stands), world).await?;
        let value = evaluated(asked, (asked.context, field), world).await?;
        values = values.with(value, world);
    }
    answer(asked, (parts, expected), world).await
}

#[waits]
pub(crate) fn infer_projection<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let Form::Projection { value, field } = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut parts = Parts::default();
    let typed = {
        let part_question = world.infer(here.part(value, asked.context, None));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let type_ = head_of(asked, (typed.type_(world), Head::Type), world).await?;
    let reader = here.reader();
    let whole = evaluated(asked, (asked.context, value), world).await?;
    let Fielded::Fields(Fields {
        closure: Some(closure),
        before,
    }) = fielded(asked, (whole, type_), world).await?
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    if before.len() + field as usize >= reader.binders(closure) {
        return Err(here.refuse(Wrong::Malformed));
    }
    let field_type = field_type(reader, (whole, field), closure, before)
        .await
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

/// The fields of a value, as a projection reads them: the binders they
/// are read from, and the values those binders are read under before the
/// first field.
#[derive(Clone, Copy, Debug)]
pub struct Fields {
    /// None where the constructor has no binder: a record of no field.
    closure: Option<Closure>,
    before: Array<Value>,
}

impl Fields {
    /// The name of each field, in order, as its binder writes it.
    pub fn names<'w>(self, world: &'w World<'_>) -> impl Iterator<Item = Option<&'w str>> + 'w {
        let written = self.closure.map(|closure| {
            let block = world.source(closure.source);
            let binders = match block.form(closure.term) {
                Form::FunctionType { binders, .. } | Form::TupleType { binders } => binders,
                _ => unreachable!("the fields of a value are read from binders"),
            };
            (block, binders)
        });
        let count = written.map_or(0, |(_, binders)| binders.len());
        (self.before.len().min(count)..count).map(move |index| {
            let (block, binders) = written.expect("a field is read from a binder");
            binders.get(index).name.map(|name| block.text(name))
        })
    }
}

/// What a value is to a field written after it (`language/memory.md`,
/// Paths, Records): a value with fields, an address, whose fields are
/// those of the cell it points to, or neither.
#[derive(Clone, Copy, Debug)]
pub enum Fielded {
    Fields(Fields),
    Address,
    Neither,
}

/// What `whole`, a value of `type_`, is to a field written after it,
/// where `asked` reads: the fields of a tuple type; of a `type`, those of
/// the constructor `whole` is, where it is one of that `type`, or else of
/// the record, its one constructor; none of a quotient. A head that is a
/// hole waits on it.
#[waits]
pub fn fielded<'w, 'b>(
    asked: Asked,
    (whole, type_): (Value, Value),
    world: &'w World<'b>,
) -> Result<Fielded, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let reader = here.reader();
    let type_ = head_of(asked, (type_, Head::Type), world).await?;
    if reader
        .pointed(type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?
        .is_some()
    {
        return Ok(Fielded::Address);
    }
    let (global, instance, arguments) = match world.store.node_as_it_stands(type_) {
        Node::TupleType(closure) => {
            let before = Array::new();
            let closure = Some(closure);
            return Ok(Fielded::Fields(Fields { closure, before }));
        }
        Node::Rigid {
            global,
            instance,
            arguments,
        } => (global, instance, arguments),
        _ => return Ok(Fielded::Neither),
    };
    // A quotient has no path: only a `match` reads its class.
    if let Some(luminus_terms::Known::Quotient { .. }) = reader.known(global) {
        return Ok(Fielded::Neither);
    }
    let head = head_of(asked, (whole, Head::Weak), world).await?;
    let Some((closure, before)) =
        whole_binders(here, reader, head, (global, instance, arguments)).await?
    else {
        return Ok(Fielded::Neither);
    };
    let before = Array::of(before, world);
    Ok(Fielded::Fields(Fields { closure, before }))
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
    let Node::Rigid { global, .. } = reader.store().node_as_it_stands(type_) else {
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

/// What a tuple written where a value of a type is asked fills
/// (`language/syntax.md`, Tuple types).
#[derive(Clone, Copy, Debug)]
pub enum TupleExpected {
    /// The binders of a tuple type.
    Tuple(CalleeBinders),
    /// The fields of the record a proof of an equality stands for, each
    /// a proof of its row (`language/theory.md`, Conversion and equality).
    Row,
    /// None: the tuple is no value of the type.
    Neither,
}

/// What a tuple written where a value of `expected` is asked fills. A head
/// that is a hole waits on it.
#[waits]
pub fn tuple_expected<'w, 'b>(
    asked: Asked,
    expected: Value,
    world: &'w World<'b>,
) -> Result<TupleExpected, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let head = head_of(asked, (expected, Head::Type), world).await?;
    if let Node::TupleType(_) = world.store.node_as_it_stands(head) {
        return Ok(TupleExpected::Tuple(CalleeBinders::of(head)));
    }
    let weak = here
        .weak_head(expected)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(match here.reader().as_equality(weak.value()) {
        Some(_) => TupleExpected::Row,
        None => TupleExpected::Neither,
    })
}

/// The binders of the fields of a value of `expected`, at its weak head
/// `expected_head`, and the values given the binders before them: of a
/// tuple type, given nothing; of a proof of an equality that stands for a
/// record, that record's, or none; none for any other type.
#[waits]
fn fields_expected<'w, 'b>(
    here: Here<'w, 'b>,
    reader: Reader<'w, 'b>,
    (expected, expected_head): (Value, Value),
) -> Result<Option<Option<(Closure, Vec<Value>)>>, Refusal> {
    Ok(
        match tuple_expected(here.asked, expected, here.world).await? {
            TupleExpected::Tuple(binders) => Some(Some((binders.closure(here.world), Vec::new()))),
            TupleExpected::Row => Some(
                reader
                    .record_closure(expected_head)
                    .await
                    .map_err(|wrong| here.refuse(wrong))?,
            ),
            TupleExpected::Neither => None,
        },
    )
}

/// The binders of a value of the `type` `global` at `arguments`, and the
/// parameters they are read at: of the constructor `head` is, where it is
/// one of that `type`, or of the record; none where `global` is no
/// record.
#[waits]
fn whole_binders<'w, 'b>(
    here: Here<'w, 'b>,
    reader: Reader<'w, 'b>,
    head: Value,
    (global, instance, arguments): (Global, Instance, ValueList),
) -> Result<Option<(Option<Closure>, Vec<Value>)>, Refusal> {
    let constructor = reader
        .rigid_parts(head)
        .map(|(constructor, _, _)| constructor);
    let built = match constructor {
        Some(constructor) => constructor_of(reader, constructor)
            .await
            .map_err(|wrong| here.refuse(wrong))?,
        None => None,
    };
    if let Some(constructor) = constructor.filter(|_| built == Some(global)) {
        let arguments = here.world.store.list(arguments);
        return constructor_binders(here, constructor, instance, arguments)
            .await
            .map(Some);
    }
    let declared = reader
        .declaration(global)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let record = matches!(declared, Some((Declaration::Former { .. }, _)))
        && here
            .world
            .source(global.source)
            .constructors(global.member)
            .len()
            == 1;
    match record {
        true => record_binders(here, global, instance, arguments)
            .await
            .map(Some),
        false => Ok(None),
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
