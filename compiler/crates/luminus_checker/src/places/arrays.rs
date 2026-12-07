//! An array where one is expected, and a list of cells seen as one
//! (`language/memory.md`, Arrays; The length of a content).
//!
//! A value of `Array(T, n)` is the list of its cells: an array fits a
//! `List(Content(T))` with nothing asked (`luminus_rules_conversion`, `literals.rs`,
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
//! types`). `[e; n]` is the same at a closed `n`; at any other, one item
//! at the array of that count, a list in each copy where `n` is a key;
//! where code runs and `n` is neither, what holds the array has no
//! layout, which the rules refuse (LUS6002).
//!
//! A list of cells found where an array is expected reaches here from
//! `luminus_checker_tokens`, `checked.rs`, `checked`, as `cells_where_array`,
//! before any cast is tried.
//!
//! Time: O(the items) for a literal, O(1) beside its parts for a list
//! seen as an array.

use crate::walk::entries::check_against;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, Node};
use luminus_checker_state::checker::{Answered as _, Stop, Stopping};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::sized;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::library::{
    ArrayType, array_type, natural_expected, natural_value,
};
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::{Expected, Fresh, Typed, Value};
use luminus_structures::natural;

/// Whether nothing runs where the part in work stands.
fn erased_here(rules: &luminus_rules::Check<'_>) -> bool {
    rules.count_kept().position_here().erased()
}

/// `List(Content(held))`, the type of the cells of an array of `held`.
fn cells_type(check: &mut Asking<'_, '_>, node: Node, held: Value) -> Stopping<Value> {
    let at = luminus_checker_state::checker::node(node);
    let content = check.checker.needed(Role::Content, at, "an array")?;
    let list = check.checker.needed(Role::List, at, "an array")?;
    let content = luminus_checker_unification::library::applied(check, content, &[held])?;
    luminus_checker_unification::library::applied(check, list, &[content])
}

/// The array type of `held` and a closed length, at the former of
/// `like`.
fn array_at(
    check: &mut Asking<'_, '_>,
    node: Node,
    like: ArrayType,
    length: &[u32],
) -> Stopping<Value> {
    let count = natural_value(check, node, length)?;
    array_of_length(check, like, count)
}

/// The array of the element of `like` at a length that is a value.
fn array_of_length(check: &mut Asking<'_, '_>, like: ArrayType, length: Value) -> Stopping<Value> {
    let Some((former, _)) = luminus_checker_unification::shapes::called(
        check,
        luminus_checker_unification::shapes::Stands::AsItStands,
        like.type_,
    )?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(block) = former.block else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let array = check.checker.rules.import(block, former.member);
    Ok(luminus_checker_unification::unify::applied(
        check,
        luminus_rules::Callee::Member(array),
        &[like.held, length],
    )?
    .0)
}

/// A type a rule may ask a part at, from its value.
fn expected_of(rules: &mut luminus_rules::Check<'_>, type_: Value) -> Stopping<Expected> {
    let typed = rules.writing().written_typed(type_)?;
    Ok(rules.typing().as_expected(&typed)?)
}

/// A list written where an array is expected; none where none is.
pub(crate) fn list(
    check: &mut Walking<'_>,
    node: Node,
    items: Children<'_>,
    expected: Expected,
) -> Stopping<Option<Typed>> {
    let Some(array) = array_type(&mut check.asking().checker.rules, expected.type_())? else {
        return Ok(None);
    };
    let items: Vec<Node> = items.collect();
    let count = natural::from_word(items.len() as u64);
    let walk = move |check: &mut Walking<'_>, position: usize, asked: Expected| {
        let began = check.checker.rules.counting().began();
        let typed = check_against(check, items[position], asked)?;
        crate::front::bound_in_front::named(check, items[position], began, typed)
    };
    literal(check, node, array, expected, &count, false, walk).map(Some)
}

/// `[e; n]` where an array is expected; none where none is.
pub(crate) fn repeated(
    check: &mut Walking<'_>,
    node: Node,
    item: Node,
    count: Node,
    expected: Expected,
) -> Stopping<Option<Typed>> {
    let Some(array) = array_type(&mut check.asking().checker.rules, expected.type_())? else {
        return Ok(None);
    };
    if erased_here(&check.checker.rules) {
        return repeated_cells(check, node, item, count, array).map(Some);
    }
    let natural = natural_expected(check.checker(), node)?;
    // The count is read for its value, which the type of the array
    // holds: its walk stands in no term that runs.
    let length = luminus_rules::Typing::aside(check, |check| {
        let length = check_against(check, count, natural)?;
        Ok::<_, Stop>(check.typing().value(&length)?)
    })?;
    let Some(words) = check.checker.rules.converting().closed_natural(length)? else {
        // A count not closed is the array at that count, which the rules
        // hold as a value nothing opens (`luminus_values`, `machine.rs`):
        // a key gives one closed in each copy, and where code runs any
        // other leaves the array no layout, which the rules refuse of
        // what holds it (`luminus_rules_use_count`, LUS6002).
        let at_count = array_of_length(&mut check.asking(), array, length)?;
        let asked = expected_of(&mut check.checker.rules, at_count)?;
        let cells = cells_type(&mut check.asking(), node, array.held)?;
        let walk = move |check: &mut Walking<'_>, _: usize, asked: Expected| {
            let began = check.checker.rules.counting().began();
            let typed = check_against(check, item, asked)?;
            crate::front::bound_in_front::named(check, item, began, typed)
        };
        let step = check.typing().repeated_array(Fresh::NEW, asked, cells)?;
        let typed = luminus_checker_unification::parts::driven(
            check,
            step,
            |check, position, expected| {
                walk(
                    check,
                    position,
                    luminus_checker_unification::parts::asked(expected)?,
                )
            },
        )?;
        return luminus_checker_tokens::call::checked::checked(
            &mut check.tokens(),
            node,
            typed,
            expected,
        )
        .map(Some);
    };
    let walk = move |check: &mut Walking<'_>, _: usize, asked: Expected| {
        let began = check.checker.rules.counting().began();
        let typed = check_against(check, item, asked)?;
        crate::front::bound_in_front::named(check, item, began, typed)
    };
    literal(check, node, array, expected, &words, true, walk).map(Some)
}

/// `[e; n]` as the list `replicate(n, e)` of the cells, each item a
/// `Content(T)`, seen as the array of `T` expected, which owes that its
/// length is the array's: the value where nothing runs, and the content
/// `[.Uninitialized; n]` gives a cell where code runs (`starts.rs`).
pub(super) fn repeated_cells(
    check: &mut Walking<'_>,
    node: Node,
    item: Node,
    count: Node,
    array: ArrayType,
) -> Stopping<Typed> {
    let cells = cells_type(&mut check.asking(), node, array.held)?;
    let asked = expected_of(&mut check.checker.rules, cells)?;
    let walked = luminus_rules::Typing::part_apart(check, |check| {
        let typed = crate::operators::literals::repeated(check, node, item, count)?;
        luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, typed, asked)
    })?;
    sized(&mut check.tokens(), node, walked, array)
}

/// The values of an array, at `count` items: where code runs the array
/// node, where nothing runs the list of cells seen as the array; at the
/// length expected where it is that count, and cast to it otherwise.
fn literal<'s>(
    check: &mut Walking<'s>,
    node: Node,
    array: ArrayType,
    expected: Expected,
    count: &[u32],
    repeated: bool,
    mut walk: impl FnMut(&mut Walking<'s>, usize, Expected) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let at_count = match check
        .checker
        .rules
        .converting()
        .closed_natural(array.length)?
    {
        Some(length) if length == count => None,
        _ => Some(array_at(&mut check.asking(), node, array, count)?),
    };
    let asked = match at_count {
        Some(type_) => expected_of(&mut check.checker.rules, type_)?,
        None => expected,
    };
    let items = if repeated {
        1
    } else {
        usize::try_from(natural::to_word(count).unwrap_or(0))
            .answer()
            .unwrap_or(0)
    };
    let cells = cells_type(&mut check.asking(), node, array.held)?;
    let typed = if erased_here(&check.checker.rules) && !repeated {
        let list = expected_of(&mut check.checker.rules, cells)?;
        let walked = luminus_rules::Typing::part_apart(check, |check| {
            let step = check.typing().list(Fresh::NEW, list, items)?;
            luminus_checker_unification::parts::driven(check, step, |check, position, expected| {
                walk(
                    check,
                    position,
                    luminus_checker_unification::parts::asked(expected)?,
                )
            })
        })?;
        let array = array_type(&mut check.asking().checker.rules, asked.type_())?
            .ok_or(luminus_rules::Wrong::malformed())?;
        sized(&mut check.tokens(), node, walked, array)?
    } else if repeated {
        let step = check.typing().repeated_array(Fresh::NEW, asked, cells)?;
        luminus_checker_unification::parts::driven(check, step, |check, position, expected| {
            walk(
                check,
                position,
                luminus_checker_unification::parts::asked(expected)?,
            )
        })?
    } else {
        let step = check.typing().array(Fresh::NEW, asked, cells, items)?;
        luminus_checker_unification::parts::driven(check, step, |check, position, expected| {
            walk(
                check,
                position,
                luminus_checker_unification::parts::asked(expected)?,
            )
        })?
    };
    if at_count.is_none() {
        return Ok(typed);
    }
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, typed, expected)
}
