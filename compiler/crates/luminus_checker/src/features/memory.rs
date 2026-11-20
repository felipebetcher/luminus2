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
//!
//! The cut and the mend move tokens whose classes and parts the
//! properties of types read: they wait on that feature.
//!
//! Time: O(the frame up to the field) for an address; one question for
//! each item of an array.

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Class, Form, Known, Read};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::held::Held;
use crate::features::levels::Holds;
use crate::features::termination::Reaching;
use crate::features::uses::{Counting, placed};
use crate::questions::Infer;
use crate::values::{Head, Node, Spine, Value};
use crate::world::{Asked, Missing, Typed, Wrong};

pub struct Memory;
impl Feature for Memory {}

/// The address of a field.
#[rule]
pub(crate) fn infer_field<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Field { at, type_, field } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let address = ask(world.infer(here.part(at, asked.context, None))).await?;
    let stated = ask(world.infer(here.erased(type_, asked.context))).await?;
    let mut budget = Budget::new();
    here.sort_level(&mut budget, world.answer(stated).type_)?;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let of = reader
        .pointed(&mut budget.work(), world.answer(address).type_)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let pointer = here.evaluate(&mut budget, asked.context, type_)?;
    let cell = reader
        .pointed(&mut budget.work(), pointer)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    for holds in cell_stands(here, &mut budget, of, field, cell)? {
        ask(holds).await?;
    }
    let address_type = world.answer(address).type_;
    let counting = placed(asked, (Counting::default(), address, address_type), world).await?;
    Ok(here.typed_counted(
        pointer,
        Reaching::default(),
        Held::default(),
        counting.uses(world),
    ))
}

/// That `cell` is the cell of the field `field` of the frame of `of`,
/// and the questions that the facts about levels it needs hold.
fn cell_stands(
    here: Here<'_, '_>,
    budget: &mut Budget,
    of: Value,
    field: u32,
    cell: Value,
) -> Result<Vec<Holds>, Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let frame = here
        .reader()
        .frame(&mut budget.work(), of)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let position = frame.parameters + field as usize;
    let binder = *frame
        .binders
        .get(position)
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    match frame
        .reader
        .has_cell(&mut budget.work(), binder)
        .map_err(refuse)?
    {
        Some(true) => {}
        Some(false) => return Err(refuse(Wrong::Malformed)),
        None => return Err(refuse(Wrong::Missing(Missing::Judgment))),
    }
    let context = frame.reader.context;
    let mentioned = frame
        .mentioned_before(&mut budget.work(), position)
        .map_err(refuse)?;
    if mentioned.is_empty() {
        return Ok(here
            .fits(budget, context, binder.type_, cell)?
            .question()
            .into_iter()
            .collect());
    }
    // A some-type of what the field mentions, each held at `ghost`, then
    // the field.
    let mismatch = || {
        refuse(Wrong::Mismatch {
            found: Some(cell),
            expected: binder.type_,
        })
    };
    let reader = frame.reader;
    let head = here.read_type(budget, cell)?;
    let Node::TupleType(closure) = world_node(here, head) else {
        return Err(mismatch());
    };
    let Form::TupleType { binders } = here.world.source(closure.source).form(closure.term) else {
        return Err(mismatch());
    };
    if binders.len() != mentioned.len() + 1 {
        return Err(mismatch());
    }
    let mut needed = Vec::with_capacity(binders.len());
    let mut values = Vec::with_capacity(binders.len());
    for (index, &before) in mentioned.iter().enumerate() {
        let named = frame.binders[before];
        if binders.get(index).mark != Some(Class::Ghost) {
            return Err(mismatch());
        }
        let stated = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(refuse)?;
        needed.extend(here.fits(budget, context, named.type_, stated)?.question());
        values.push(named.variable);
    }
    if binders.get(mentioned.len()).mark != binder.mark {
        return Err(mismatch());
    }
    let stated = reader
        .binder_type(&mut budget.work(), closure, &values)
        .map_err(refuse)?;
    needed.extend(here.fits(budget, context, binder.type_, stated)?.question());
    Ok(needed)
}

fn world_node(here: Here<'_, '_>, value: Value) -> Node {
    here.world.store.node(value)
}

/// An array where code runs.
#[rule]
pub(crate) fn infer_array<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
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
    let items: Vec<_> = items.iter().collect();
    let refuse = move |wrong| here.refuse(wrong);
    let mut budget = Budget::new();
    let mut stated = Vec::with_capacity(2);
    for term in [type_, cells] {
        let typed = ask(world.infer(here.erased(term, asked.context))).await?;
        here.sort_level(&mut budget, world.answer(typed).type_)?;
        stated.push(here.evaluate(&mut budget, asked.context, term)?);
    }
    let array = here.weak_head(&mut budget, stated[0])?;
    let reader = here.reader();
    let (_, _, [held, length]) = reader
        .array_parts(&mut budget.work(), array)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    if repeated && items.len() != 1 {
        return Err(refuse(Wrong::Malformed));
    }
    let length = here.weak_head(&mut budget, length)?;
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
    let needed = here.fits(&mut budget, asked.context, array, stated[1])?;
    if let Some(holds) = needed.question() {
        ask(holds).await?;
    }
    let mut counting = Counting::default();
    for item in items {
        let typed = ask(world.check(here.part(item, asked.context, Some(held)))).await?;
        counting = placed(asked, (counting, typed, held), world).await?;
    }
    Ok(here.typed_counted(
        array,
        Reaching::default(),
        Held::default(),
        counting.uses(world),
    ))
}

/// A list of cells seen as an array.
#[rule]
pub(crate) fn infer_sized<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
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
    let mut budget = Budget::new();
    let typed = ask(world.infer(here.erased(type_, asked.context))).await?;
    here.sort_level(&mut budget, world.answer(typed).type_)?;
    let array = here.evaluate(&mut budget, asked.context, type_)?;
    let array = here.weak_head(&mut budget, array)?;
    let reader = here.reader();
    let (_, _, [held, count]) = reader
        .array_parts(&mut budget.work(), array)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let stated = ask(world.infer(here.erased(statement, asked.context))).await?;
    let known = here.evaluate(&mut budget, asked.context, statement)?;
    let known = here.weak_head(&mut budget, known)?;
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
    let list_typed = ask(world.infer(here.erased(cells, asked.context))).await?;
    let needed = here.fits(
        &mut budget,
        asked.context,
        array,
        world.answer(list_typed).type_,
    )?;
    if let Some(holds) = needed.question() {
        ask(holds).await?;
    }
    let list = here.evaluate(&mut budget, asked.context, cells)?;
    let statement_type = here.read_type(&mut budget, world.answer(stated).type_)?;
    let Node::FunctionType { closure, .. } = world.store.node(statement_type) else {
        return Err(refuse(Wrong::Malformed));
    };
    if reader.binders(closure) != 3 {
        return Err(refuse(Wrong::Malformed));
    }
    let proved = reader
        .result(&mut budget.work(), closure, &[held, count, list])
        .map_err(refuse)?;
    ask(world.check(Asked {
        expected: Some(proved),
        ..here.erased(length, asked.context)
    }))
    .await?;
    Ok(here.typed(array))
}

/// The cut and the mend of an access: the classes of the fields and the
/// parts of the tokens they move are the properties of types.
#[rule]
pub(crate) fn infer_moved<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    Err(world.fault(asked, Wrong::Missing(Missing::Judgment)))
}
