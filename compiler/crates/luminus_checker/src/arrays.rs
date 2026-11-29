//! An array where one is expected, and a list of cells seen as one
//! (`language/memory.md`, Arrays; The length of a content).
//!
//! A value of `Array(T, n)` is the list of its cells: an array fits a
//! `List(Content(T))` with nothing asked (`luminus_rules`, `convert.rs`,
//! `array_as_cells`). The other way asks a proof: a list of cells where
//! an array is expected is the rules' `Sized` of it, the length a hole
//! of `length(cells) == n` that the end of the statement decides,
//! `.Reflexivity` where it computes and decided arithmetic otherwise.
//! There is no other way from a list to an array.
//!
//! A list written where an array is expected is, where code runs, the
//! array of its items, each a `T` (`Check::array`), and where nothing
//! runs the list of their cells seen as the array: the two have one
//! value, the list of `.Initialized` of each item. A count other than
//! the length expected is walked at its own count and cast (`Equal
//! types`). `[e; n]` is the same, with `n` a closed number or a key
//! where code runs: at a key, one item at the count the key is, a list in
//! each copy.
//!
//! A list of cells found where an array is expected reaches here from
//! `expression.rs`, `checked`, as `cells_where_array`,
//! before any cast is tried.
//!
//! Time: O(the items) for a literal, O(1) beside its parts for a list
//! seen as an array.

use luminus_diagnostics::{Code, Message};
use luminus_rules::terms::{Known, Table};
use luminus_rules::{Expected, Fresh, SizedPart, Standing, Typed, Value};
use luminus_structures::natural;
use luminus_syntax::{Children, Node};

use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::expression::{check_against, unknown_at};
use crate::role_table::Role;
use crate::unknowns::Purpose;

/// The array a type is, read at its weak head: its element, its length
/// and its former applied to other arguments.
#[derive(Clone, Copy)]
pub(crate) struct ArrayType {
    pub(crate) type_: Value,
    pub(crate) held: Value,
    pub(crate) length: Value,
}

/// The array a type is, or none.
pub(crate) fn array_type(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<ArrayType>> {
    let Some((
        Known::Former {
            table: Some(Table::Array),
            ..
        },
        arguments,
    )) = check.known_applied(type_)?
    else {
        return Ok(None);
    };
    let [held, length] = arguments[..] else {
        return Ok(None);
    };
    Ok(Some(ArrayType {
        type_: check.weak_head(type_)?,
        held,
        length,
    }))
}

/// The count of an `Array(Byte, n)`, raw memory (`language/memory.md`,
/// Bytes); none for any other type. `Array` and `Byte` are read by the
/// former each is to the backend's table, which their roles state.
pub(crate) fn bytes_count(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<Value>> {
    let Some(array) = array_type(check, type_)? else {
        return Ok(None);
    };
    Ok(match check.known_applied(array.held)? {
        Some((
            Known::Former {
                table: Some(Table::Byte),
                ..
            },
            _,
        )) => Some(array.length),
        _ => None,
    })
}

/// `Array(Byte, count)`.
pub(crate) fn bytes_type(check: &mut Elaborator<'_>, count: Value) -> Elab<Value> {
    let byte = crate::contents::library_value(check, Role::Byte, &[])?
        .ok_or(luminus_rules::Wrong::Malformed)?;
    crate::contents::library_value(check, Role::Array, &[byte, count])?
        .ok_or_else(|| luminus_rules::Wrong::Malformed.into())
}

/// `[.Uninitialized; count]`, the cells of an empty array of `element`.
pub(crate) fn empty_cells(check: &mut Elaborator<'_>, element: Value, count: Value) -> Elab<Value> {
    let content = crate::contents::library_value(check, Role::Content, &[element])?
        .ok_or(luminus_rules::Wrong::Malformed)?;
    let Some(empty) =
        crate::unify::constructor_fields(check, content, 0, &[])?.and_then(|at| at.value)
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    crate::contents::library_value(check, Role::Replicate, &[content, count, empty])?
        .ok_or_else(|| luminus_rules::Wrong::Malformed.into())
}

/// Whether nothing runs where the part in work stands.
fn erased_here(check: &Elaborator<'_>) -> bool {
    matches!(
        check.standing(),
        Standing::Erased
            | Standing::Held {
                mark: Some(luminus_rules::terms::Class::Ghost),
                ..
            }
    )
}

/// `List(Content(held))`, the type of the cells of an array of `held`.
fn cells_type(check: &mut Elaborator<'_>, node: Node, held: Value) -> Elab<Value> {
    let mut member = |name: Role| {
        let (run, writer) = (&mut check.elaboration, &mut check.check);
        let (block, member) = run.role(name)?;
        Some(writer.import(block, member))
    };
    let (Some(content), Some(list)) = (member(Role::Content), member(Role::List)) else {
        return Err(crate::literals::missing(
            check,
            node,
            Role::Content,
            "an array",
        ));
    };
    let content = crate::unify::applied(check, luminus_rules::Callee::Member(content), &[held])?.0;
    Ok(crate::unify::applied(check, luminus_rules::Callee::Member(list), &[content])?.0)
}

/// The array type of `held` and a closed length, at the former of
/// `like`.
fn array_at(
    check: &mut Elaborator<'_>,
    node: Node,
    like: ArrayType,
    length: &[u32],
) -> Elab<Value> {
    let count = natural_value(check, node, length)?;
    array_of_length(check, like, count)
}

/// The array of the element of `like` at a length that is a value.
fn array_of_length(check: &mut Elaborator<'_>, like: ArrayType, length: Value) -> Elab<Value> {
    let Some((former, _)) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, like.type_)?
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let Some(block) = former.block else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let array = check.check.import(block, former.member);
    Ok(crate::unify::applied(
        check,
        luminus_rules::Callee::Member(array),
        &[like.held, length],
    )?
    .0)
}

/// A type a rule may ask a part at, from its value.
fn expected_of(check: &mut Elaborator<'_>, type_: Value) -> Elab<Expected> {
    let typed = check.written_typed(type_)?;
    Ok(check.as_expected(&typed)?)
}

/// The `Natural` asked of a length.
fn natural_expected(check: &mut Elaborator<'_>, node: Node) -> Elab<Expected> {
    let natural = crate::literals::library(check, node, Role::Natural, "an array")?;
    Ok(check.as_expected(&natural)?)
}

/// A closed `Natural` as a value.
pub(crate) fn natural_value(check: &mut Elaborator<'_>, node: Node, words: &[u32]) -> Elab<Value> {
    let expected = natural_expected(check, node)?;
    let words = words.to_vec();
    let number = luminus_rules::Typing::part_apart(check, move |check| {
        Ok::<_, Stop>(check.number(Fresh::NEW, expected, false, &words)?)
    })?;
    Ok(check.value(&number)?)
}

/// A list written where an array is expected; none where none is.
pub(crate) fn list(
    check: &mut Elaborator<'_>,
    node: Node,
    items: Children<'_>,
    expected: Expected,
) -> Elab<Option<Typed>> {
    let Some(array) = array_type(check, expected.type_())? else {
        return Ok(None);
    };
    let items: Vec<Node> = items.collect();
    let count = natural::from_word(items.len() as u64);
    let walk = move |check: &mut Elaborator<'_>, position: usize, asked: Expected| {
        let began = check.began();
        let typed = check_against(check, items[position], asked)?;
        crate::front::named(check, items[position], began, typed)
    };
    literal(check, node, array, expected, &count, false, walk).map(Some)
}

/// `[e; n]` where an array is expected; none where none is.
pub(crate) fn repeated(
    check: &mut Elaborator<'_>,
    node: Node,
    item: Node,
    count: Node,
    expected: Expected,
) -> Elab<Option<Typed>> {
    let Some(array) = array_type(check, expected.type_())? else {
        return Ok(None);
    };
    // Where nothing runs, `[e; n]` is the list `replicate(n, e)` of the
    // cells, seen as the array.
    if erased_here(check) {
        let cells = cells_type(check, node, array.held)?;
        let asked = expected_of(check, cells)?;
        let walked = luminus_rules::Typing::part_apart(check, |check| {
            let typed = crate::literals::repeated(check, node, item, count)?;
            crate::expression::checked(check, node, typed, asked)
        })?;
        return sized(check, node, walked, array).map(Some);
    }
    let natural = natural_expected(check, node)?;
    // The count is read for its value, which the type of the array
    // holds: its walk stands in no term that runs.
    let length = luminus_rules::Typing::aside(check, |check| {
        let length = check_against(check, count, natural)?;
        Ok::<_, Stop>(check.value(&length)?)
    })?;
    let Some(words) = check.closed_natural(length)? else {
        // A count a key gives is closed in each copy, where the array is
        // its list; here it is the array at that count, which the rules
        // hold as a value nothing opens (`luminus_rules`, `evaluate.rs`).
        let named = check.locals_named(length)?;
        if !named.is_empty() && named.iter().all(|local| check.is_constant(*local)) {
            let at_count = array_of_length(check, array, length)?;
            let asked = expected_of(check, at_count)?;
            let cells = cells_type(check, node, array.held)?;
            let walk = move |check: &mut Elaborator<'_>, _: usize, asked: Expected| {
                let began = check.began();
                let typed = check_against(check, item, asked)?;
                crate::front::named(check, item, began, typed)
            };
            let step = check.array(Fresh::NEW, asked, cells, 1, true)?;
            let typed = crate::parts::driven(check, step, |check, position, expected| {
                walk(check, position, crate::parts::asked(expected)?)
            })?;
            return crate::expression::checked(check, node, typed, expected).map(Some);
        }
        return Err(check.elaboration.error_found_by(
            Code::NoLayout,
            "memory.md#arrays",
            at_node(count),
            Message::new(
                "where code runs, the length of an array is a closed number or a key: this one is neither, so the array has no layout",
            ),
        ));
    };
    let walk = move |check: &mut Elaborator<'_>, _: usize, asked: Expected| {
        let began = check.began();
        let typed = check_against(check, item, asked)?;
        crate::front::named(check, item, began, typed)
    };
    literal(check, node, array, expected, &words, true, walk).map(Some)
}

/// The values of an array, at `count` items: where code runs the array
/// node, where nothing runs the list of cells seen as the array; at the
/// length expected where it is that count, and cast to it otherwise.
fn literal<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    array: ArrayType,
    expected: Expected,
    count: &[u32],
    repeated: bool,
    mut walk: impl FnMut(&mut Elaborator<'s>, usize, Expected) -> Elab<Typed>,
) -> Elab<Typed> {
    let at_count = match check.closed_natural(array.length)? {
        Some(length) if length == count => None,
        _ => Some(array_at(check, node, array, count)?),
    };
    let asked = match at_count {
        Some(type_) => expected_of(check, type_)?,
        None => expected,
    };
    let items = if repeated {
        1
    } else {
        usize::try_from(natural::to_word(count).unwrap_or(0)).unwrap_or(0)
    };
    let cells = cells_type(check, node, array.held)?;
    let typed = if erased_here(check) && !repeated {
        let list = expected_of(check, cells)?;
        let walked = luminus_rules::Typing::part_apart(check, |check| {
            let step = check.list(Fresh::NEW, list, items)?;
            crate::parts::driven(check, step, |check, position, expected| {
                walk(check, position, crate::parts::asked(expected)?)
            })
        })?;
        let array = array_type(check, asked.type_())?.ok_or(luminus_rules::Wrong::Malformed)?;
        sized(check, node, walked, array)?
    } else {
        let step = check.array(Fresh::NEW, asked, cells, items, repeated)?;
        crate::parts::driven(check, step, |check, position, expected| {
            walk(check, position, crate::parts::asked(expected)?)
        })?
    };
    if at_count.is_none() {
        return Ok(typed);
    }
    crate::expression::checked(check, node, typed, expected)
}

/// A list of cells, walked, seen as the array `array`: the rules'
/// `Sized`, its length a hole decided at the end of the statement.
pub(crate) fn sized(
    check: &mut Elaborator<'_>,
    node: Node,
    cells: Typed,
    array: ArrayType,
) -> Elab<Typed> {
    let Some((block, member)) = check.elaboration.role(Role::ArrayLength) else {
        return Err(crate::literals::missing(
            check,
            node,
            Role::ArrayLength,
            "a list of cells where an array is expected",
        ));
    };
    let at = at_node(node);
    let mut cells = Some(cells);
    let step = check.sized(Fresh::NEW);
    crate::parts::driven(check, step, |check, part, expected| match part {
        SizedPart::Type => Ok(check.written_typed(array.type_)?),
        SizedPart::Statement => crate::resolve::member(check, block, member),
        SizedPart::Cells => Ok(cells.take().ok_or(luminus_rules::Wrong::Malformed)?),
        SizedPart::Length => {
            let asked = crate::parts::asked(expected)?;
            Ok(unknown_at(check, asked, at, Purpose::Hole { owed: None })?.1)
        }
    })
}

/// A list of cells where an array is expected: the list seen as the
/// array, its length owed. The part back where the type expected is no
/// array, or the part no list of its cells.
///
/// A `List(T)` of values where cells are expected, a `List(Content(T))`
/// or an array, is `contents(items)`, the list of its full cells
/// (`language/memory.md`, Arrays), which decided equality and
/// unification invert.
pub(crate) fn cells_where_array(
    check: &mut Elaborator<'_>,
    node: Node,
    typed: Typed,
    asked: Expected,
) -> Elab<Result<Typed, Typed>> {
    let expected = asked.type_();
    let found = typed.type_();
    let Some((Known::List, found_arguments)) = check.known_applied(found)? else {
        return Ok(Err(typed));
    };
    let array = array_type(check, expected)?;
    let of_cells = |check: &mut Elaborator<'_>, list: Value| -> Elab<bool> {
        let Some((Known::List, arguments)) = check.known_applied(list)? else {
            return Ok(false);
        };
        Ok(match arguments.last() {
            Some(&element) => matches!(check.known_applied(element)?, Some((Known::Content, _))),
            None => false,
        })
    };
    let cells_expected = array.is_some() || of_cells(check, expected)?;
    let typed = match found_arguments.last() {
        Some(&element)
            if cells_expected
                && !matches!(check.known_applied(element)?, Some((Known::Content, _))) =>
        {
            contents_of(check, node, typed)?
        }
        _ => typed,
    };
    let Some(array) = array else {
        return Ok(match crate::expression::by_rule(check, typed, asked)? {
            Ok(checked) => Ok(checked),
            Err(luminus_rules::Mismatched(typed, _)) => Err(typed),
        });
    };
    // The rule of `Sized` asks that the array fit the list's type.
    sized(check, node, typed, array).map(Ok)
}

/// `contents(items)`: a list of values as the list of their full cells.
fn contents_of(check: &mut Elaborator<'_>, node: Node, items: Typed) -> Elab<Typed> {
    let Some((block, member)) = check.elaboration.role(Role::Contents) else {
        return Err(crate::literals::missing(
            check,
            node,
            Role::Contents,
            "a list of values where a list of cells is expected",
        ));
    };
    let head = crate::resolve::member(check, block, member)?;
    let subject = check.subject();
    let at = at_node(node);
    let mut items = Some(items);
    crate::call::called(check, head, &subject, 2, |check, parameter| {
        match (parameter.position, items.take()) {
            (1, Some(items)) => Ok::<_, Stop>(items),
            (_, kept) => {
                items = kept;
                let asked = parameter.expected;
                Ok(unknown_at(check, asked, at, Purpose::Hole { owed: None })?.1)
            }
        }
    })
}
