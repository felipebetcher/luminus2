//! The cut of a token of an array by range and by cell, through its
//! former's instance of `Sliceable` (`language/tokens.md`, Cutting and
//! mending; `language/memory.md`, At an index).
//!
//! A range from `f` of `c` cells is `cut` at `f`, where `f` does not
//! convert to 0, and the right piece `cut` at `c`, where `c` does not
//! convert to the cells left; a cell at `i` is the range of one cell
//! there, taken as that cell by `as_cell`. The pieces left stay in
//! scope with no name, and their contents are the table of `memory.md`:
//! `take`, `drop` and `content_at` of the content cut. An array that is
//! `.Uninitialized`, held whole, is first `spread` into its cells. Each
//! move is a call through the instance (`moves.rs`, `moved_through`), as
//! VeriFast splits a `chars` chunk by its lemma `chars_split` and Iris
//! takes a cell of a list by `big_sepL_insert_acc`.
//!
//! Time: at most three moves a step, each one call bound in front of the
//! statement, and two conversions. Space: the pieces.

use super::*;
use crate::addresses::Step;

/// An access to an array read off its type: the element, the count, the
/// address, the content (none where it is `.Uninitialized`) and the part.
struct Array {
    element: Value,
    count: Value,
    at: Value,
    cells: Option<Value>,
    part: Value,
}

fn array(check: &mut Elaborator<'_>, held: &Held) -> Elab<Option<Array>> {
    let Some([of, at, content, part]) = check.access_parts(held.type_)? else {
        return Ok(None);
    };
    let Some(shape) = crate::arrays::array_type(check, of)? else {
        return Ok(None);
    };
    let cells = match check.content_value(content)? {
        Some(cells) => cells,
        None => return Ok(None),
    };
    Ok(Some(Array {
        element: shape.held,
        count: shape.length,
        at,
        cells,
        part,
    }))
}

/// A token of an array cut down by one step of a range or a cell: the
/// piece at the step. None where the token is no array or its former has
/// no instance of `Sliceable`.
pub(super) fn cut_by(
    check: &mut Elaborator<'_>,
    node: Node,
    held: Held,
    step: Step,
) -> Elab<Option<Held>> {
    let Some(asked) = read(check, held.type_)? else {
        return Ok(None);
    };
    let Some(instance) = instance_of(check, Role::Sliceable, &asked, Applied::Nothing)? else {
        return Ok(None);
    };
    // A cell is the range of one cell at its index, then that cell.
    let (from, count) = match step {
        Step::Range { from, count } => (from, count),
        Step::Cell(index) => (index, crate::arrays::natural_value(check, node, &[1])?),
        Step::Field(_) | Step::View(_) => return Ok(None),
    };
    let mut held = held;
    if array(check, &held)?.is_some_and(|array| array.cells.is_none()) {
        held = spread(check, node, &instance, &held)?;
    }
    if !is_zero(check, node, from)? {
        let [_, right] = cut(check, node, &instance, &held, from)?;
        held = right;
    }
    let Some(rest) = array(check, &held)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    if !check.converts_as_it_stands(count, rest.count)? {
        let [left, _] = cut(check, node, &instance, &held, count)?;
        held = left;
    }
    Ok(Some(match step {
        Step::Cell(_) => as_cell(check, node, &instance, &held)?,
        _ => held,
    }))
}

fn is_zero(check: &mut Elaborator<'_>, node: Node, number: Value) -> Elab<bool> {
    let zero = crate::arrays::natural_value(check, node, &[])?;
    Ok(check.converts_as_it_stands(number, zero)?)
}

/// The operands every move of an array takes: the element, the count,
/// the address, the content and the part.
fn operands(
    check: &mut Elaborator<'_>,
    node: Node,
    array: &Array,
) -> Elab<Vec<(&'static str, Operand)>> {
    let Some(cells) = array.cells else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok(vec![
        ("T", value_operand(check, node, array.element)?),
        ("n", value_operand(check, node, array.count)?),
        ("at", value_operand(check, node, array.at)?),
        ("cells", value_operand(check, node, cells)?),
        ("part", value_operand(check, node, array.part)?),
    ])
}

/// `instance.cut(T, n, at, cells, part, k, access)`: the first `k` cells
/// and the rest.
fn cut<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
    k: Value,
) -> Elab<[Held; 2]> {
    let array = array(check, held)?.ok_or(luminus_kernel::Wrong::Malformed)?;
    let mut given = operands(check, node, &array)?;
    given.push(("k", value_operand(check, node, k)?));
    given.push(("access", token_operand(check, node, held)?));
    let made = moved_through(check, node, instance, "cut", given, 2)?;
    Ok([held_local(check, made[0])?, held_local(check, made[1])?])
}

/// `instance.as_cell(T, at, cells, part, access)`: an array of one cell
/// as that cell.
fn as_cell<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
) -> Elab<Held> {
    let array = array(check, held)?.ok_or(luminus_kernel::Wrong::Malformed)?;
    let Some(cells) = array.cells else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let given = vec![
        ("T", value_operand(check, node, array.element)?),
        ("at", value_operand(check, node, array.at)?),
        ("cells", value_operand(check, node, cells)?),
        ("part", value_operand(check, node, array.part)?),
        ("access", token_operand(check, node, held)?),
    ];
    let made = moved_through(check, node, instance, "as_cell", given, 1)?;
    held_local(check, made[0])
}

/// `instance.spread(T, n, at, access)`: an array that is
/// `.Uninitialized` as its cells, each `.Uninitialized`.
fn spread<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
) -> Elab<Held> {
    let array = array(check, held)?.ok_or(luminus_kernel::Wrong::Malformed)?;
    let given = vec![
        ("T", value_operand(check, node, array.element)?),
        ("n", value_operand(check, node, array.count)?),
        ("at", value_operand(check, node, array.at)?),
        ("access", token_operand(check, node, held)?),
    ];
    let made = moved_through(check, node, instance, "spread", given, 1)?;
    held_local(check, made[0])
}
