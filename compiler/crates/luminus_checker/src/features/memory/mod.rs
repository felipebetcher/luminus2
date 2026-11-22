//! Memory (`language/memory.md`): the address of a field, an array where
//! code runs, and a list of cells seen as an array. Their values are
//! `cells.rs`; what a layout is, `layout.rs`; `rep`, `rep.rs`.
//!
//! - The address of a field: `at` is a `Pointer` of a cell type whose
//!   frame has the field, held in the program, and the address is of the
//!   type its term states, a `Pointer` of the cell of the field (A record
//!   in a cell, The cells of the fields).
//! - An array: its type is `Array(T, n)`, `n` the number of its items or,
//!   where one item is repeated, a closed count; the type it states of
//!   its cells is the list of contents the array fits; each item is a
//!   `T` (Arrays).
//! - A list of cells seen as an array: its type is `Array(T, n)`, which
//!   fits the type of the list; its statement is the mention of the
//!   member stated `array_length`, and its proof of what that member
//!   states at `T`, `n` and the list (The length of a content).
//! - `outer` of the address of a field: the call has the type of the
//!   address of the record, and computes to it (The record of a field).
//!
//! The cut and the mend of an access are `cut.rs`.
//!
//! Time: O(the frame up to the field) for an address; one question for
//! each item of an array.

pub(crate) mod cut;

use luminus_rules::Root;
use luminus_rules::waits;
use luminus_rules::{Array, Feature, Question, Refusal, ValueId, ask, indices, rule};
use luminus_structures::Handle;
use luminus_terms::Term;
use luminus_terms::{Class, Form, Known, Read};

use crate::World;
use crate::evaluate::Reader;
use crate::features::answers::{At, Parts, Stands, answer, place};
use crate::features::conversion::fits;
use crate::features::{Here, computed, stepped};
use crate::questions::Infer;
use crate::values::{Head, Node, Spine, Value, Values};
use crate::waiting::Budget;
use crate::world::{Asked, Context, Missing, Typed, Wrong};

pub struct Memory;
impl Feature for Memory {}

/// The address of a field.
#[rule]
pub(crate) fn infer_field<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Field { at, type_, field } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut parts = Parts::default();
    let address = {
        let answered = ask(world.infer(here.part(at, asked.context, None))).await?;
        parts.part(answered)
    };
    let stated = {
        let answered = ask(world.infer(here.erased(type_, asked.context))).await?;
        parts.part(answered)
    };
    let stated_type = stated.type_(world);
    parts = place(asked, (parts, stated, Stands::Erased), world).await?;
    let _reader = here.reader();
    let _refuse = move |wrong| here.refuse(wrong);
    let address_type = address.type_(world);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(field_cell(
            here.in_run(region),
            (stated_type, type_),
            (address_type, field),
        ))
    };
    let (pointer, needed) = {
        let (_, (pointer, needed)) = stepped(asked, Budget::new(), step, world).await?;
        (pointer, Array::of(needed, world))
    };
    for at in indices(0..needed.len()) {
        let (context, found, expected) = needed.read(world)[at];
        fits(asked, (context, found, expected), world).await?;
    }
    let at = At::item(asked, address_type);
    let parts = place(asked, (parts, address, Stands::Binder(at)), world).await?;
    answer(asked, (parts, pointer), world).await
}

/// The pointer type stated, `type_` of type `stated_type` checked to be a
/// type, and the types its cell compares with the cell of `field` of the
/// frame `address_type` points to (`cell_stands`).
#[waits]
fn field_cell<'w, 'b>(
    here: Here<'w, 'b>,
    (stated_type, type_): (Value, Term),
    (address_type, field): (Value, u32),
) -> Result<(Value, Vec<(Context, Value, Value)>), Refusal> {
    let asked = here.asked;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    here.sort_level(stated_type).await.map_err(refuse)?;
    let of = reader
        .pointed(address_type)
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let pointer = here.evaluate(asked.context, type_).await.map_err(refuse)?;
    let cell = reader
        .pointed(pointer)
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    Ok((pointer, cell_stands(here, of, field, cell).await?))
}

/// That `cell` is the cell of the field `field` of the frame of `of`
/// but for the types it compares: each a type found, where one is
/// asked, in a context.
#[waits]
pub(crate) fn cell_stands<'w, 'b>(
    here: Here<'w, 'b>,
    of: Value,
    field: u32,
    cell: Value,
) -> Result<Vec<(Context, Value, Value)>, Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let (reader, parameters, binders) = match here.reader().frame(of).await.map_err(refuse)? {
        Some(frame) => (
            frame.reader,
            frame.parameters,
            luminus_rules::Values::of(run, &frame.binders),
        ),
        None => return Err(refuse(Wrong::Malformed)),
    };
    let position = parameters + field as usize;
    if position >= binders.len(run) {
        return Err(refuse(Wrong::Malformed));
    }
    let binder = binders.get(run, position);
    match reader.has_cell(binder).await.map_err(refuse)? {
        Some(true) => {}
        Some(false) => return Err(refuse(Wrong::Malformed)),
        None => return Err(refuse(Wrong::Missing(Missing::Judgment))),
    }
    let context = reader.context;
    let mentioned = luminus_rules::Values::of(
        run,
        &crate::cells::mentioned_before(
            reader,
            luminus_rules::Values::of(run, binders.read(&run)),
            position,
        )
        .await
        .map_err(refuse)?,
    );
    if mentioned.is_empty(run) {
        return Ok(vec![(context, binder.type_, cell)]);
    }
    // A some-type of what the field mentions, each held at `ghost`, then
    // the field.
    let mismatch = move || {
        refuse(Wrong::Mismatch {
            found: Some(cell),
            expected: binder.type_,
        })
    };
    let head = here
        .reader()
        .read_type(cell)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::TupleType(closure) = world_node(here, head) else {
        return Err(mismatch());
    };
    let Form::TupleType { binders: written } = here.world.source(closure.source).form(closure.term)
    else {
        return Err(mismatch());
    };
    if written.len() != mentioned.len(run) + 1 {
        return Err(mismatch());
    }
    let needed = luminus_rules::Values::new(run);
    let values = luminus_rules::Values::new(run);
    for index in 0..mentioned.len(run) {
        let named = binders.get(run, mentioned.get(run, index));
        if written.get(index).mark != Some(Class::Ghost) {
            return Err(mismatch());
        }
        let stated = reader
            .binder_type_values(closure, values)
            .await
            .map_err(refuse)?;
        needed.push(run, (context, named.type_, stated));
        values.push(run, named.variable);
    }
    if written.get(mentioned.len(run)).mark != binder.mark {
        return Err(mismatch());
    }
    let stated = reader
        .binder_type_values(closure, values)
        .await
        .map_err(refuse)?;
    needed.push(run, (context, binder.type_, stated));
    Ok(needed.read(&run).to_vec())
}

fn world_node<R: Copy>(here: Here<'_, '_, R>, value: Value) -> Node {
    here.world.store.node(value)
}

/// An array where code runs.
#[rule]
pub(crate) fn infer_array<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Array {
        type_,
        cells,
        items,
        repeated,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let items_count = items.len();
    let refuse = move |wrong| here.refuse(wrong);
    let mut budget = Budget::new();
    let mut parts = Parts::default();
    let mut stated = Array::new();
    for at in indices(0..2) {
        let term = [type_, cells][at];
        let typed = {
            let answered = ask(world.infer(here.erased(term, asked.context))).await?;
            parts.part(answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(
                here.in_run(region)
                    .type_written(type_type, (asked.context, term)),
            )
        };
        let value;
        (budget, (_, value)) = computed(asked, budget, step, world).await?;
        stated = stated.with(value, world);
    }
    let stated = [stated.read(world)[0], stated.read(world)[1]];
    let _reader = here.reader();
    let type_stated = stated[0];
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(array_stated(
            here.in_run(region),
            type_stated,
            (repeated, items_count),
        ))
    };
    let (_, (array, held, length)) = stepped(asked, budget, step, world).await?;
    match world.store.node(length) {
        Node::Natural { magnitude, .. } => {
            let count = luminus_structures::natural::from_word(items.len() as u64);
            if !repeated && world.store.words(magnitude) != count.as_slice() {
                return Err(refuse(Wrong::Mismatch {
                    found: None,
                    expected: array,
                }));
            }
        }
        // A repeated item is taken as many times as the count says.
        _ if repeated => {}
        _ => {
            return Err(refuse(Wrong::Mismatch {
                found: None,
                expected: array,
            }));
        }
    }
    fits(asked, (asked.context, array, stated[1]), world).await?;
    for item in indices(0..items_count) {
        let term = items.get(item);
        let typed = {
            let answered = ask(world.check(here.part(term, asked.context, Some(held)))).await?;
            parts.part(answered)
        };
        let at = At::item(asked, held);
        parts = place(asked, (parts, typed, Stands::Binder(at)), world).await?;
    }
    answer(asked, (parts, array), world).await
}

/// The array type stated, `type_stated` at its weak head, the type it
/// holds and its length at its weak head.
#[waits]
fn array_stated<'w, 'b>(
    here: Here<'w, 'b>,
    type_stated: Value,
    (repeated, items_count): (bool, usize),
) -> Result<(Value, Value, Value), Refusal> {
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let array = here.weak_head(type_stated).await.map_err(refuse)?;
    let (_, _, [held, length]) = reader
        .array_parts(array)
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    if repeated && items_count != 1 {
        return Err(refuse(Wrong::Malformed));
    }
    let length = here.weak_head(length).await.map_err(refuse)?;
    Ok((array, held, length))
}

/// A list of cells seen as an array.
#[rule]
pub(crate) fn infer_sized<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Sized {
        type_,
        cells,
        length,
        statement,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let refuse = move |wrong| here.refuse(wrong);
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.erased(type_, asked.context))).await?;
        parts.part(answered)
    };
    let type_type = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let reader = here.reader();
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(sized_stated(here.in_run(region), (type_type, type_)))
    };
    let (budget, (array, held, count)) = stepped(asked, Budget::new(), step, world).await?;
    let stated = {
        let answered = ask(world.infer(here.erased(statement, asked.context))).await?;
        parts.part(answered)
    };
    let statement_type = stated.type_(world);
    parts = place(asked, (parts, stated, Stands::Erased), world).await?;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(statement_known(here.in_run(region), statement))
    };
    let (budget, known) = computed(asked, budget, step, world).await?;
    let Node::Waits {
        head: Head::Global(global, _),
        spine: Spine::NONE,
    } = world.store.node(known)
    else {
        return Err(refuse(Wrong::Malformed));
    };
    if reader.known(global) != Some(Known::ArrayLength) {
        return Err(refuse(Wrong::Malformed));
    }
    let list_typed = {
        let answered = ask(world.infer(here.erased(cells, asked.context))).await?;
        parts.part(answered)
    };
    let list_type = list_typed.type_(world);
    parts = place(asked, (parts, list_typed, Stands::Erased), world).await?;
    fits(asked, (asked.context, array, list_type), world).await?;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(cells_proved(
            here.in_run(region),
            (cells, statement_type),
            (held, count),
        ))
    };
    let (_, proved) = stepped(asked, budget, step, world).await?;
    let length = {
        let answered = ask(world.check(Asked {
            expected: Some(proved),
            ..here.erased(length, asked.context)
        }))
        .await?;
        parts.part(answered)
    };
    let parts = place(asked, (parts, length, Stands::Erased), world).await?;
    answer(asked, (parts, array), world).await
}

/// What the statement of type `statement_type` proves of the list
/// `cells`, of `count` cells of `held`.
#[waits]
fn cells_proved<'w, 'b>(
    here: Here<'w, 'b>,
    (cells, statement_type): (Term, Value),
    (held, count): (Value, Value),
) -> Result<Value, Refusal> {
    let world = here.world;
    let asked = here.asked;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let list = here.evaluate(asked.context, cells).await.map_err(refuse)?;
    let statement_type = here
        .reader()
        .read_type(statement_type)
        .await
        .map_err(refuse)?;
    let Node::FunctionType { closure, .. } = world.store.node(statement_type) else {
        return Err(refuse(Wrong::Malformed));
    };
    if reader.binders(closure) != 3 {
        return Err(refuse(Wrong::Malformed));
    }
    reader
        .result_values(
            closure,
            luminus_rules::Values::of(run, &[held, count, list]),
        )
        .await
        .map_err(refuse)
}

/// The value of `statement`, at its weak head.
#[waits]
fn statement_known<'w, 'b>(here: Here<'w, 'b>, statement: Term) -> Result<Value, Wrong> {
    let asked = here.asked;
    let known = here.evaluate(asked.context, statement).await?;
    here.weak_head(known).await
}

/// The array type `type_`, of type `type_type` checked to be a type, at
/// its weak head, the type it holds and its length.
#[waits]
fn sized_stated<'w, 'b>(
    here: Here<'w, 'b>,
    (type_type, type_): (Value, Term),
) -> Result<(Value, Value, Value), Refusal> {
    let asked = here.asked;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    here.sort_level(type_type).await.map_err(refuse)?;
    let array = here.evaluate(asked.context, type_).await.map_err(refuse)?;
    let array = here.weak_head(array).await.map_err(refuse)?;
    let (_, _, [held, count]) = reader
        .array_parts(array)
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    Ok((array, held, count))
}

/// The type of a call of the member stated `outer` (`language/memory.md`,
/// The record of a field), its arguments `values`, which the question of
/// the call asks: the type of the address whose field its `field` is, in
/// normal form, a `Pointer` of the record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct OuterResult(Handle<Asked>, Values);

/// The type of a value, as a question answers it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TypeAnswer(pub(crate) Value);

impl luminus_rules::Value for OuterResult {
    fn id(self) -> ValueId {
        (self.0, self.1.0).id()
    }
    fn of(id: ValueId) -> OuterResult {
        let (asked, values) = <(Handle<Asked>, Option<Handle<_>>)>::of(id);
        OuterResult(asked, Values(values))
    }
}

impl luminus_rules::Value for TypeAnswer {
    fn id(self) -> ValueId {
        self.0.0.id()
    }
    fn of(id: ValueId) -> TypeAnswer {
        TypeAnswer(Value(Handle::of(id)))
    }
}

impl Question for OuterResult {
    type Answer = TypeAnswer;
    type Owner = Memory;
    fn join(self, first: TypeAnswer, second: TypeAnswer) -> Option<TypeAnswer> {
        (first == second).then_some(first)
    }
}

impl World<'_> {
    /// The question of the type of a call of `function`, given `values`,
    /// asked by `asked`, where `function` is the member stated `outer`;
    /// none for a call of any other function.
    #[waits]
    pub(crate) fn outer_result<'w, 'b, 'a>(
        &'w self,
        reader: Reader<'w, 'b>,
        asked: Asked,
        (function, values): (Value, &'a [Value]),
    ) -> Result<Option<OuterResult>, Wrong> {
        let function = reader.weak_head(function).await?;
        let Node::Waits {
            head: Head::Global(global, _),
            spine: Spine::NONE,
        } = self.store.node(function)
        else {
            return Ok(None);
        };
        if reader.known(global) != Some(Known::Outer) {
            return Ok(None);
        }
        Ok(Some(OuterResult(
            self.asked.intern(asked),
            self.store.values(values),
        )))
    }
}

/// The type of a call of the member stated `outer`: LUS2011 where its
/// `field` is no address of a field.
#[rule]
pub(crate) fn outer_type<'w, 'b>(
    question: OuterResult,
    world: &'w World<'b>,
) -> Result<TypeAnswer, Refusal> {
    let here = Here::new(world, world.asked(question.0));
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let [_, _, field, _] = *world.store.list(question.1) else {
        return Err(refuse(Wrong::Malformed));
    };
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(record_type(reader.in_run(region), field))
    };
    let (_, type_) = computed(here.asked, Budget::new(), step, world).await?;
    type_
        .map(TypeAnswer)
        .ok_or_else(|| refuse(Wrong::NotAFieldAddress))
}

/// The type of the record whose field `field` is the address of; none
/// where it is no address of a field.
#[waits]
fn record_type<'w, 'b>(reader: Reader<'w, 'b>, field: Value) -> Result<Option<Value>, Wrong> {
    match reader.field_of(field).await? {
        Some((record, _)) => reader.type_of(record).await,
        None => Ok(None),
    }
}
