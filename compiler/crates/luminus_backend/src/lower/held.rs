//! Held values (`scratchpad/backend/code_form.md`, 1, Held values): a
//! value past `MOST_LEAVES` is one leaf, the address of a block of its
//! layout's bytes (`laid.rs`).
//!
//! - A held value is made in the block it goes into, or in a block of
//!   its own place: each field stored at its offset as a write to a cell
//!   stores it (`memory.rs`), a held field made in its place
//!   (`constructions.rs`) or copied there. `[e; n]` is a loop of `n`
//!   stores of `e` (`language/compilation.md`, Values).
//! - What a row gives at a held shape is made the same way, in the
//!   block it goes into: a record field by field, a constructor with its
//!   tag, and one of two constructors in the arm of a branch that
//!   chooses it.
//! - A field of a held value is a view, the address stepped by its
//!   offset, where the field is held; else its leaves loaded. A `match`
//!   loads the tag, or the scalar of the niche.
//! - A written variable of a loop that is held has two blocks of the
//!   loop's, and a turn copies its new value into the one its current
//!   value is not in. The copies of a turn are a parallel move: a value
//!   of the turn is in no block of a variable but its current one, so no
//!   copy writes a block another copy of the turn reads.
//!
//! - A parameter given back in place (`in_place`) is in its field of
//!   the result's block: its caller makes it or copies it there before
//!   the call, the copy reads it there, and the end that gives it back
//!   finds it in its place and writes nothing.
//!
//! Nothing else copies a block: it is never written once made, so it is
//! shared by its address.
//!
//! Time: O(the fields of a value made, and the leaves of each field not
//! held), O(the leaves of a field read), O(1) for each held variable at a
//! turn. Space: one slot for each place that makes a value, two for each
//! held variable of a loop.

use crate::code::function::Value;
use crate::code::{Binary, BlockWriter, HeldParameter, Passed};
use crate::code::{Comparison, FunctionBuilder, MachineType, NoWrap, Paused, Width};
use crate::lower::built::{Built, Given, field_leaves, number_bits};
use crate::lower::laid::{FieldLeaves, Held, Inside, Laid, Laids, Parts, align_word};
use crate::lower::memory::{self, Place, aligned};
use crate::lower::not_lowered::NotLowered;
use luminus_copies::{Copies, Copy, Slot};
use luminus_structures::Id;

/// Where the scalar that says a variant's constructor is, its type and
/// the number it holds.
type Tag = (u64, MachineType, u128);

/// The offset and shape of each field of a held value made of the
/// record of `constructor`, or of a held record or array, and the tag
/// it holds where it has one.
pub(super) fn fields_of(
    laids: &Laids,
    laid: Id<Laid>,
    constructor: Option<usize>,
) -> Result<(Parts, Option<Tag>), NotLowered> {
    let held = laids
        .held(laid)
        .ok_or(NotLowered::Fault("a held value made of no held shape"))?;
    match (&held.inside, constructor) {
        (Inside::Record(parts), None) => Ok((parts.clone(), None)),
        (
            &Inside::Array {
                element,
                count,
                size,
            },
            None,
        ) => Ok((
            (0..count)
                .map(|index| Some((index * size, element)))
                .collect(),
            None,
        )),
        (
            Inside::Variant {
                records,
                start,
                says,
            },
            Some(constructor),
        ) => {
            let record = *records
                .get(constructor)
                .ok_or(NotLowered::Fault("a constructor its type does not have"))?;
            let parts = laids
                .parts(record)?
                .into_iter()
                .map(|part| part.map(|(offset, laid)| (start + offset, laid)))
                .collect();
            Ok((parts, says.of(constructor)))
        }
        (Inside::Record(_) | Inside::Array { .. } | Inside::Variant { .. }, _) => Err(
            NotLowered::Fault("a held value made of other fields than its shape"),
        ),
    }
}

/// A held value of the shape `laid` made in `block`: its tag, then each
/// field not held at its offset. A held field is in its place already
/// (`constructions.rs`), and a field of no byte has no leaf.
pub(super) fn build(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (laid, constructor): (Id<Laid>, Option<usize>),
    fields: &[Vec<Id<Value>>],
    block: Id<Value>,
) -> Result<Paused, NotLowered> {
    let held = laids
        .held(laid)
        .ok_or(NotLowered::Fault("a held value made of no held shape"))?;
    let (parts, tag) = fields_of(laids, laid, constructor)?;
    if parts.len() != fields.len() {
        return Err(NotLowered::Fault(
            "a held value made of other fields than its shape",
        ));
    }
    let mut writer = builder.resume(paused);
    if let Some((offset, machine_type, number)) = tag {
        let bits = number_bits(number, machine_type)?;
        let tag = writer.constant(machine_type, bits);
        let at = writer.offset(block, offset);
        writer.store(at, tag, align_word(aligned(held.align, offset))?);
    }
    let mut paused = writer.pause();
    for (part, leaves) in parts.iter().zip(fields) {
        if let &Some((offset, part)) = part
            && laids.held(part).is_none()
        {
            paused = put(
                builder,
                paused,
                laids,
                (block, held),
                (offset, part),
                leaves,
            )?;
        }
    }
    Ok(paused)
}

/// A held value of the shape `laid` put in the block at `at`: nothing
/// where it was made there, else a copy of its block.
pub(super) fn put_in(
    writer: &mut BlockWriter<'_, '_>,
    laids: &Laids,
    laid: Id<Laid>,
    leaves: &[Id<Value>],
    at: Id<Value>,
) -> Result<(), NotLowered> {
    let held = laids
        .held(laid)
        .ok_or(NotLowered::Fault("a value put in a block of no held shape"))?;
    let [value] = leaves[..] else {
        return Err(NotLowered::Fault("a held value of other than one leaf"));
    };
    if writer.place_of(value) != writer.place_of(at) {
        writer.copy_block(at, value, held.size, align_word(held.align)?);
    }
    Ok(())
}

/// What a row gives at a held shape, made in `into` or in a slot of its
/// own: each field of a record at its offset, or a field alone as
/// `field_given` makes it.
pub(super) fn given(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (laid, value): (Id<Laid>, Given),
    into: Option<Id<Value>>,
) -> Result<(Paused, Id<Value>), NotLowered> {
    let held = laids
        .held(laid)
        .ok_or(NotLowered::Fault("a value given at no held shape"))?;
    let mut writer = builder.resume(paused);
    let block = match into {
        Some(block) => block,
        None => writer.slot(held.size, align_word(held.align)?),
    };
    let Given::Fields(fields) = value else {
        let paused = writer.pause();
        return Ok((
            field_given(builder, paused, laids, (laid, value), block)?,
            block,
        ));
    };
    // A row gives every field, or those of a byte, in order.
    let (parts, _) = fields_of(laids, laid, None)?;
    let present: Vec<_> = parts.iter().flatten().copied().collect();
    let pairs: Vec<_> = if parts.len() == fields.len() {
        parts.into_iter().zip(fields).collect()
    } else if present.len() == fields.len() {
        present.into_iter().map(Some).zip(fields).collect()
    } else {
        return Err(NotLowered::Fault(
            "a record given of other fields than its shape",
        ));
    };
    let mut paused = writer.pause();
    for (part, field) in pairs {
        let Some((offset, part)) = part else {
            continue;
        };
        let mut writer = builder.resume(paused);
        paused = if laids.held(part).is_some() {
            let at = writer.offset(block, offset);
            let paused = writer.pause();
            field_given(builder, paused, laids, (part, field), at)?
        } else {
            let leaves = field_leaves(&mut writer, Some(laids.get(part)), field)
                .map_err(NotLowered::Fault)?;
            let paused = writer.pause();
            put(
                builder,
                paused,
                laids,
                (block, held),
                (offset, part),
                &leaves,
            )?
        };
    }
    Ok((paused, block))
}

/// A held value a row gives that is no record, made in `block`: a copy
/// of its block, the record of a constructor and its tag, or one of two
/// constructors, which a branch on the condition chooses.
fn field_given(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (laid, value): (Id<Laid>, Given),
    block: Id<Value>,
) -> Result<Paused, NotLowered> {
    match value {
        Given::Leaves(leaves) => {
            let mut writer = builder.resume(paused);
            put_in(&mut writer, laids, laid, &leaves, block)?;
            Ok(writer.pause())
        }
        Given::Built(built) => constructed(builder, paused, laids, (laid, built), block),
        Given::Chosen {
            condition,
            chosen,
            other,
        } => {
            let mut writer = builder.resume(paused);
            let (first, second) = (writer.reserve(&[]), writer.reserve(&[]));
            let joined = writer.reserve(&[]);
            writer.branch(condition, (first.block(), &[]), (second.block(), &[]));
            for (start, built) in [(first, chosen), (second, other)] {
                let paused = builder.open(start).pause();
                let paused = constructed(builder, paused, laids, (laid, built), block)?;
                builder.resume(paused).jump(joined.block(), &[]);
            }
            Ok(builder.open(joined).pause())
        }
        Given::Fields(_) => Err(NotLowered::Fault("a record inside a record a row gives")),
    }
}

/// The record of a constructor and its tag, made in `block`: each field
/// as `build` makes it, then each held field copied into its place.
fn constructed(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (laid, built): (Id<Laid>, Built),
    block: Id<Value>,
) -> Result<Paused, NotLowered> {
    let short = || NotLowered::Fault("a record of other leaves than its constructor's");
    let (parts, _) = fields_of(laids, laid, Some(built.constructor))?;
    let mut rest = &built.leaves[..];
    let mut fields = Vec::with_capacity(parts.len());
    for part in &parts {
        let count = part.map_or(0, |(_, part)| laids.get(part).leaves.len());
        let (field, after) = rest.split_at_checked(count).ok_or_else(short)?;
        fields.push(field.to_vec());
        rest = after;
    }
    if !rest.is_empty() {
        return Err(short());
    }
    let made = (laid, Some(built.constructor));
    let mut paused = build(builder, paused, laids, made, &fields, block)?;
    for (part, field) in parts.iter().zip(&fields) {
        if let &Some((offset, part)) = part
            && laids.held(part).is_some()
        {
            let mut writer = builder.resume(paused);
            let at = writer.offset(block, offset);
            put_in(&mut writer, laids, part, field, at)?;
            paused = writer.pause();
        }
    }
    Ok(paused)
}

/// `[item; count]` as a held array: a loop on the index of a store of
/// the item into each cell, which a count of 0 does not enter.
pub(super) fn fill(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    laid: Id<Laid>,
    item: &[Id<Value>],
    into: Option<Id<Value>>,
) -> Result<(Paused, Id<Value>), NotLowered> {
    let held = laids
        .held(laid)
        .ok_or(NotLowered::Fault("an array filled of no held shape"))?;
    let &Inside::Array {
        element,
        count,
        size,
    } = &held.inside
    else {
        return Err(NotLowered::Fault("a list filled of no array"));
    };
    let word = MachineType::Integer(Width::Bits64);
    let mut writer = builder.resume(paused);
    let block = into.unwrap_or_else(|| writer.slot(held.size, held.align as u32));
    let zero = writer.constant(word, 0);
    let header = writer.reserve(&[word]);
    let head = header.block();
    writer.jump(head, &[zero]);
    let mut writer = builder.open(header);
    let index = writer
        .parameters()
        .get(0)
        .ok_or(NotLowered::Fault("a loop of no index"))?;
    let total = writer.constant(word, count);
    let more = writer.compare(Comparison::Less { signed: false }, index, total);
    let body = writer.reserve(&[]);
    let exit = writer.reserve(&[]);
    writer.branch(more, (body.block(), &[]), (exit.block(), &[]));
    let mut writer = builder.open(body);
    let cell = writer.element(block, index, size);
    let place = Place {
        address: cell,
        align: aligned(held.align, size),
        volatile: false,
    };
    let paused = writer.pause();
    let paused = memory::store(
        builder,
        paused,
        laids,
        (element, &mut [].iter()),
        place,
        item,
    )?;
    let mut writer = builder.resume(paused);
    let one = writer.constant(word, 1);
    // The index is below the count, so the next one is below 2^64.
    let fits = NoWrap {
        unsigned: true,
        signed: false,
    };
    let next = writer.binary(Binary::Sum(fits), index, one);
    writer.jump(head, &[next]);
    Ok((builder.open(exit).pause(), block))
}

/// Stores the leaves of a field at its offset in a held block, or
/// copies its block where it is held.
fn put(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (block, held): (Id<Value>, &Held),
    (offset, part): (u64, Id<Laid>),
    leaves: &[Id<Value>],
) -> Result<Paused, NotLowered> {
    let mut writer = builder.resume(paused);
    let place = Place {
        address: writer.offset(block, offset),
        align: aligned(held.align, offset),
        volatile: false,
    };
    let paused = writer.pause();
    memory::store(
        builder,
        paused,
        laids,
        (part, &mut [].iter()),
        place,
        leaves,
    )
}

/// The field `field` of the constructor `constructor` in the held value
/// at `address` of the shape `laid`: a view where the field is held,
/// else its leaves; none for a field of no byte.
pub(super) fn field(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (address, laid): (&[Id<Value>], Id<Laid>),
    (constructor, field): (usize, usize),
) -> Result<(Paused, FieldLeaves), NotLowered> {
    let [address] = address[..] else {
        return Err(NotLowered::Fault("a held value of other than one leaf"));
    };
    let Some((offset, part)) = laids.part(laid, constructor, field)? else {
        return Ok((paused, (Vec::new(), None)));
    };
    let align = laids
        .held(laid)
        .ok_or(NotLowered::Fault("a field read of no held value"))?
        .align;
    let mut writer = builder.resume(paused);
    let at = writer.offset(address, offset);
    if laids.held(part).is_some() {
        return Ok((writer.pause(), (vec![at], Some(part))));
    }
    let place = Place {
        address: at,
        align: aligned(align, offset),
        volatile: false,
    };
    let paused = writer.pause();
    let (paused, leaves) = memory::load(builder, paused, laids.get(part), place)?;
    Ok((paused, (leaves, Some(part))))
}

/// The scalar that says the constructor of a held variant at `address`:
/// its tag, or its niche.
pub(super) fn tag(
    writer: &mut BlockWriter<'_, '_>,
    laids: &Laids,
    (address, laid): (Id<Value>, Id<Laid>),
) -> Result<Id<Value>, NotLowered> {
    let held = laids
        .held(laid)
        .ok_or(NotLowered::Fault("a tag read of no held value"))?;
    let Inside::Variant { says, .. } = held.inside else {
        return Err(NotLowered::Fault("a held value taken apart of no variant"));
    };
    let (offset, scalar) = says
        .read()
        .ok_or(NotLowered::Fault("a held value of no tag read by its tag"))?;
    let at = writer.offset(address, offset);
    Ok(writer.load(at, scalar, align_word(aligned(held.align, offset))?))
}

/// The two blocks of a held written variable of a loop, the leaf it is
/// among the loop's parameters, and its value at the head.
#[derive(Clone, Copy)]
pub(super) struct Turned {
    leaf: usize,
    current: Id<Value>,
    blocks: [Id<Value>; 2],
    size: u64,
    align: u32,
}

/// The blocks of each held written variable of a loop, whose head's
/// parameters are `values` and whose variables are of the shapes
/// `laids_of`, each with its count of leaves.
pub(super) fn turned(
    writer: &mut BlockWriter<'_, '_>,
    laids: &Laids,
    values: &[Id<Value>],
    variables: &[Id<Laid>],
) -> Result<Vec<Turned>, NotLowered> {
    let mut turned = Vec::new();
    let mut leaf = 0;
    for &laid in variables {
        if let Some(held) = laids.held(laid) {
            let align = align_word(held.align)?;
            let current = *values
                .get(leaf)
                .ok_or(NotLowered::Fault("a written variable past the loop's head"))?;
            turned.push(Turned {
                leaf,
                current,
                blocks: [writer.slot(held.size, align), writer.slot(held.size, align)],
                size: held.size,
                align,
            });
        }
        leaf += laids.get(laid).leaves.len();
    }
    Ok(turned)
}

/// The values a turn gives the head: each held variable's new value
/// copied into its block its current value is not in.
pub(super) fn turn(writer: &mut BlockWriter<'_, '_>, turned: &[Turned], given: &mut [Id<Value>]) {
    for one in turned {
        let [first, second] = one.blocks;
        let in_first = writer.compare(Comparison::Equal, one.current, first);
        let free = writer.choose(in_first, second, first);
        if let Some(value) = given.get_mut(one.leaf) {
            writer.copy_block(free, *value, one.size, one.align);
            *value = free;
        }
    }
}

/// The block the function gives its result back in, where it has one.
pub(super) struct Own {
    returned: Option<(Id<Value>, u64, u32)>,
}

impl Own {
    pub(super) fn of(held: &[HeldParameter], parameters: &[Id<Value>]) -> Self {
        let returned = held
            .iter()
            .filter(|one| one.passed == Passed::Result)
            .find_map(|one| {
                let &value = parameters.get(one.parameter)?;
                Some((value, one.bytes, one.align))
            });
        Self { returned }
    }

    /// The parameters before the binders: the result's block.
    pub(super) fn first_binder(&self) -> usize {
        usize::from(self.returned.is_some())
    }

    /// The block a value given back is made in.
    pub(super) fn returned(&self) -> Option<Id<Value>> {
        self.returned.map(|(block, ..)| block)
    }

    /// What a return gives: nothing where the result is a block, the
    /// value copied into it unless it was made there.
    pub(super) fn give(
        &self,
        writer: &mut BlockWriter<'_, '_>,
        leaves: Vec<Id<Value>>,
    ) -> Vec<Id<Value>> {
        let Some((block, bytes, align)) = self.returned else {
            return leaves;
        };
        if let [value] = leaves[..]
            && writer.place_of(value) != writer.place_of(block)
        {
            writer.copy_block(block, value, bytes, align);
        }
        Vec::new()
    }
}

/// The binders of a copy given back in place (`language/compilation.md`,
/// Values), each with the offset of its field in the block of the
/// result: a held binder the copies say the body gives back as it was
/// given, in a field of a held result of the binder's shape. The binder
/// passes no leaf: the caller puts its value there, and the copy reads it
/// there and gives it back with no write.
pub(super) fn in_place(
    copies: &Copies,
    laids: &mut Laids,
    copy: Id<Copy>,
) -> Result<Vec<(Slot, u64)>, NotLowered> {
    let given = copies.given_back(copy);
    let Some(layout) = copies.copy(copy).result().filter(|_| !given.is_empty()) else {
        return Ok(Vec::new());
    };
    let result = laids.of_layout(copies.layouts(), layout)?;
    if laids.held(result).is_none() {
        return Ok(Vec::new());
    }
    let parts = laids.parts(result)?;
    let frame = copies.frame(copy);
    let mut in_place = Vec::with_capacity(given.len());
    for given in given {
        let part = parts.get(given.field as usize).copied().flatten();
        let binder = frame.get(given.parameter as usize).copied().flatten();
        let (Some((offset, part)), Some(binder)) = (part, binder) else {
            continue;
        };
        let binder = laids.of_layout(copies.layouts(), binder)?;
        if binder == part && laids.held(binder).is_some() {
            in_place.push((Slot(given.parameter), offset));
        }
    }
    Ok(in_place)
}

/// The arguments of a call, and the block its held result is given back
/// in, first among them.
pub(super) type Called = (Vec<Id<Value>>, Option<Id<Value>>);

/// The arguments of a call whose result is a block of `result` bytes and
/// alignment, where it is one, given in the block the value goes into,
/// else in a slot of the call's place: C's `sret`.
pub(super) fn with_result(
    writer: &mut BlockWriter<'_, '_>,
    mut given: Vec<Id<Value>>,
    result: Option<(u64, u32)>,
    into: Option<Id<Value>>,
) -> Called {
    let block = result.map(|(bytes, align)| into.unwrap_or_else(|| writer.slot(bytes, align)));
    if let Some(block) = block {
        given.insert(0, block);
    }
    (given, block)
}
