//! The cut and the mend of a token of an array by range and by cell,
//! through its former's instance of `Sliceable` (`language/tokens.md`,
//! Cutting and mending; `language/memory.md`, At an index), and a cell
//! forgotten at an index.
//!
//! **The cut.** A range from `f` of `c` cells is `cut` at `f`, where `f`
//! does not convert to 0, and the right piece `cut` at `c`, where `c` does
//! not convert to the cells left; a cell at `i` is the range of one cell
//! there, taken as that cell by `as_cell`. The pieces left stay in scope
//! with no name, and their contents are the table of `memory.md`: `take`,
//! `drop` and `content_at` of the content cut. An array that is
//! `.Uninitialized`, held whole, is first `spread` into its cells. Each
//! move is a call through the instance (`moves.rs`, `moved_through`), as
//! VeriFast splits a `chars` chunk by its lemma `chars_split` and Iris
//! takes a cell of a list by `big_sepL_insert_acc`.
//!
//! **The mend** (`mended`). The tokens below the address asked, each
//! inside it, are all taken in order of address, each by its window, its
//! last step below the steps it shares with the address asked, read as
//! one step (`luminus_checker_asking`, `addresses.rs`, `read`), the windows chained from the first
//! cell asked, a start that converts before one decided arithmetic
//! proves, and the end asked once no piece is left: so a scope that
//! contradicts, where every goal is proved, takes the moves any other
//! does. The content is the one
//! asked, or where the request leaves it open the content the pieces
//! were cut from with each piece that changed applied by its row, in
//! order of address (`content_mended`). The proof is the converse of
//! cutting that content off from the left: each piece is `mend`ed, from
//! the last, with what follows it, a cell first given back as an array of
//! one by `as_array`; a cell or a range cut further below its window, as
//! a variant started in a cell, is first mended from its shell
//! (`windows_mended`). Each piece is cast to its binder along decided
//! equality, which reads the rules of `take`, `drop` and `update` the
//! prelude states: decided at the lists of the cells, and the equation of
//! the arrays is `equal_contents_give_equal_arrays` of theirs
//! (`cast_to_cells`). Silicon's quantified chunks take a request from every
//! chunk that meets it (`QuantifiedChunkSupport.removePermissions`); Iris
//! rebuilds a list from its pieces kept as data (`take_drop_middle`).
//!
//! **Forgetting at an index** (`forgotten_at`). A cell a call asks empty,
//! `content_at(cells, i) == .Uninitialized`, of a token the search found,
//! is cut out, forgotten through `Forgettable` and the pieces mended to
//! `update(cells, i, .Uninitialized)`, as `forget_at` of `memory.lus` is
//! written.
//!
//! Time: a cut, at most three moves, each one call bound in front of the
//! statement, and two conversions; a mend, O(the pieces squared)
//! comparisons of two starts, each a conversion and at most one decided
//! goal, a move for each piece, and where the content is left open, for
//! each candidate content one conversion for each piece. Space: the
//! pieces.

use crate::moves::Applied;
use crate::moves::Instance;
use crate::moves::empty_as_it_stands;
use crate::moves::forgotten;
use crate::moves::held_local;
use crate::moves::holds_free;
use crate::moves::instance_of;
use crate::moves::mend::Mended;
use crate::moves::mend::mended_at;
use crate::moves::moved_through;
use crate::moves::pointed;
use crate::moves::token_operand;
use crate::moves::value_operand;
use crate::moves::written;
use crate::search::address::cast_in_front;
use crate::search::address::cast_to;
use crate::search::address::mended_below;
use crate::search::errors::budget;
use crate::search::errors::missing;
use crate::search::relation::{SameNumber, same_number};
use crate::search::request::Proved;
use crate::search::request::Same;
use crate::search::request::argument_of;
use crate::search::request::prove;
use crate::search::request::same_argument;
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::addresses::Step;
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::token_requests::Asked;
use luminus_checker_asking::token_requests::Head;
use luminus_checker_asking::token_requests::Held;
use luminus_checker_asking::token_requests::read;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::Answered as _;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::checker::node as at_node;
use luminus_checker_state::waited::{AnswerOrWait, ForGood, Waited};
use luminus_names::role_table::Role;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::Value;

/// An access to an array read off its type: the element, the count, the
/// address, the content (none where it is `.Uninitialized`) and the part.
struct Array {
    element: Value,
    count: Value,
    at: Value,
    cells: Option<Value>,
    part: Value,
}

fn array(check: &mut Asking<'_, '_>, held: &Held) -> Stopping<Option<Array>> {
    let Some([of, at, content, part]) = check.typing().access_parts(held.type_)? else {
        return Ok(None);
    };
    let Some(shape) = luminus_checker_asking::library::array_type(&mut check.checker.rules, of)?
    else {
        return Ok(None);
    };
    let cells = match luminus_checker_asking::heads::content_value(
        check,
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        content,
    )? {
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
pub(crate) fn cut_by(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: Held,
    step: Step,
) -> Stopping<Option<Held>> {
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Sliceable,
        &asked,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    // A cell is the range of one cell at its index, then that cell.
    let (from, count) = match step {
        Step::Range { from, count } => (from, count),
        Step::Cell(index) => (
            index,
            luminus_checker_asking::library::natural_value(&mut check.asking(), node, &[1])?,
        ),
        Step::Field(_) | Step::View(_) | Step::Retype(_) => return Ok(None),
    };
    let mut held = held;
    if array(&mut check.asking(), &held)?.is_some_and(|array| array.cells.is_none()) {
        held = spread(check, node, &instance, &held)?;
    }
    // Decided arithmetic decides which piece the step falls in
    // (`language/tokens.md`, Cutting and mending): an edge of the step is
    // the token's own where the one reader of two edges says so, and
    // there the token is not cut, so no piece of no cell is cut off. The
    // token was chosen for the step where a decision that waits keeps the
    // request waiting (`relation.rs`); an edge not decided yet here waits
    // on that decision as the request does.
    let zero = luminus_checker_asking::library::natural_value(&mut check.asking(), node, &[])?;
    if !same_number(check, node, from, zero)?.is_same() {
        let [_, right] = cut(check, node, &instance, &held, from)?;
        held = right;
    }
    let Some(rest) = array(&mut check.asking(), &held)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    match same_number(check, node, count, rest.count)? {
        SameNumber::AsWritten => {}
        // The step ends where the token does, at a count that is the cells
        // left only by arithmetic, or the step may end before it: the
        // token is cut at the count asked. The checker writes the cut
        // (`language/tokens.md`, Cutting and mending, "with nothing
        // written"), so the piece has the count asked as written, whatever
        // form an earlier cut gave the token's; where arithmetic proves
        // the two counts one, the piece after it holds no cell.
        SameNumber::ByArithmetic | SameNumber::NotProved => {
            let [left, _] = cut(check, node, &instance, &held, count)?;
            held = left;
        }
    }
    Ok(Some(if matches!(step, Step::Cell(_)) {
        as_cell(check, node, &instance, &held)?
    } else {
        held
    }))
}

/// The operands every move of an array takes: the element, the count,
/// the address, the content and the part.
fn operands(
    check: &mut Tokens<'_, '_>,
    node: Node,
    array: &Array,
) -> Stopping<Vec<(&'static str, Operand)>> {
    let Some(cells) = array.cells else {
        return Err(luminus_rules::Wrong::malformed().into());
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
    check: &mut Tokens<'_, 's>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
    k: Value,
) -> Stopping<[Held; 2]> {
    let array = array(&mut check.asking(), held)?.ok_or(luminus_rules::Wrong::malformed())?;
    let mut given = operands(check, node, &array)?;
    given.push(("k", value_operand(check, node, k)?));
    given.push(("access", token_operand(check, node, held)?));
    let made = moved_through(check, node, instance, "cut", given, 2)?;
    Ok([
        held_local(&mut check.checker.rules, made[0])?,
        held_local(&mut check.checker.rules, made[1])?,
    ])
}

/// `instance.as_cell(T, at, cells, part, access)`: an array of one cell
/// as that cell.
fn as_cell<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
) -> Stopping<Held> {
    let array = array(&mut check.asking(), held)?.ok_or(luminus_rules::Wrong::malformed())?;
    let Some(cells) = array.cells else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let given = vec![
        ("T", value_operand(check, node, array.element)?),
        ("at", value_operand(check, node, array.at)?),
        ("cells", value_operand(check, node, cells)?),
        ("part", value_operand(check, node, array.part)?),
        ("access", token_operand(check, node, held)?),
    ];
    let made = moved_through(check, node, instance, "as_cell", given, 1)?;
    held_local(&mut check.checker.rules, made[0])
}

/// An array token whose content is `.Uninitialized` as its cells, each
/// `.Uninitialized`, through its former's instance of `Sliceable`: the
/// one state spelled as a move asks it (`as_uninitialized` of
/// `reinterpreted.rs` takes bytes as cells). None where the token is no
/// array's, as an access to a cell of a `type`, and where the former has
/// no instance.
pub(crate) fn spread_whole(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
) -> Stopping<Option<Held>> {
    if array(&mut check.asking(), held)?.is_none() {
        return Ok(None);
    }
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Sliceable,
        &asked,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    Ok(Some(spread(check, node, &instance, held)?))
}

/// `instance.spread(T, n, at, access)`: an array that is
/// `.Uninitialized` as its cells, each `.Uninitialized`.
fn spread<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
) -> Stopping<Held> {
    let array = array(&mut check.asking(), held)?.ok_or(luminus_rules::Wrong::malformed())?;
    let given = vec![
        ("T", value_operand(check, node, array.element)?),
        ("n", value_operand(check, node, array.count)?),
        ("at", value_operand(check, node, array.at)?),
        ("access", token_operand(check, node, held)?),
    ];
    let made = moved_through(check, node, instance, "spread", given, 1)?;
    held_local(&mut check.checker.rules, made[0])
}

/// A token below the address asked, with its window there: where it
/// starts among the cells of the array asked, how many it holds, and
/// whether it is a cell, which holds one.
struct Piece {
    held: Held,
    start: Value,
    count: Value,
    cell: bool,
}

/// The tokens below the steps `shared`, as the pieces of a mend by
/// window: a token whose window is its last step is itself; the tokens
/// below a window that is cut further, a cell of a variant started or a
/// record cut by field, give the token at that window mended from its
/// shell (`mend.rs`, `mended_at`), once for each window. Those below a
/// window no shell is at give nothing, and the windows do not tile.
/// O(the tokens, each read and compared with the windows found).
fn windows_mended(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (former, at): (&Head, usize),
    shared: &luminus_checker_asking::addresses::Address,
    below: Vec<Held>,
) -> Stopping<Vec<Held>> {
    let depth = shared.steps.len() + 1;
    let mut pieces = Vec::with_capacity(below.len());
    let mut windows: Vec<luminus_checker_asking::addresses::Address> = Vec::new();
    for held in below {
        let address = argument_of(check, held.type_, at)?;
        let read = luminus_checker_asking::addresses::read(&mut check.asking(), address)?;
        if read.steps.len() <= depth
            || !matches!(read.steps[depth - 1], Step::Cell(_) | Step::Range { .. })
        {
            pieces.push(held);
            continue;
        }
        let window = luminus_checker_asking::addresses::Address {
            root: read.root,
            steps: read.steps[..depth].to_vec(),
            retyped_twice: read.retyped_twice,
        };
        let mut seen = false;
        for other in &windows {
            if matches!(
                crate::search::relation::relation(check, node, other, &window)?,
                crate::search::relation::Relation::Same
            ) {
                seen = true;
                break;
            }
        }
        if seen {
            continue;
        }
        match mended_at(check, node, (None, former), &window)? {
            Mended::Token(mended) => pieces.push(mended),
            Mended::NoShell => {}
            Mended::Uncovered => {
                return Err(missing(&mut check.asking(), node, None, (None, None)));
            }
        }
        windows.push(window);
    }
    Ok(pieces)
}

/// The access to the array at the address asked mended from the tokens
/// below it that tile it, in order of address (`language/memory.md`, At
/// an index). Each token's window is its last step below the steps it
/// shares with the address asked, read as one step (`luminus_checker_asking`, `addresses.rs`,
/// `read`); the windows are chained from the first cell asked, each where
/// the one before ends, by conversion and then decided arithmetic. The
/// content is the one asked, or the one the pieces were cut from with
/// each piece that changed applied by its row (`content_mended`).
///
/// The proof is one shape for any number of pieces: the converse of
/// cutting the content off from the left. Over the address `a_j`, the
/// count `n_j` and the content `c_j` of what is left from piece `j` on,
/// `a_0` the address asked, `n_0` its count and `c_0` the content, each
/// piece is `mend`ed, from the last, with what follows it:
/// `instance.mend(T, n_j, a_j, c_j, part, k_j, piece_j, rest)`, where
/// `a_{j+1}` is `at_offset(a_j, k_j)`, `n_{j+1}` is `n_j - k_j` and
/// `c_{j+1}` is `drop(k_j, c_j)`, exactly the right side the move
/// states, so no cast stands between two moves. A cell is first given
/// back as an array of one by `as_array`. Each piece is cast to its
/// binder along decided equality: the content in front, at the lists of
/// the cells (`cast_to_cells`), and the address by the rule of the call,
/// by the laws of addresses. None where the tokens do not tile
/// the address, or its former has no instance of `Sliceable`.
///
/// Time: O(the pieces squared) comparisons of two starts, each a
/// conversion and at most one decided goal, then a move for each piece,
/// each one call bound in front. Space: the pieces.
pub(crate) fn mended(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (asked, content): (&Asked, Option<Value>),
    at: usize,
    target: &luminus_checker_asking::addresses::Address,
    below: Vec<Held>,
) -> Stopping<Option<Held>> {
    let Some(part_position) = asked.roles.part else {
        return Ok(None);
    };
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Sliceable,
        asked,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    let Some(pointed) = pointed(&mut check.asking(), asked)? else {
        return Ok(None);
    };
    let Some(shape) =
        luminus_checker_asking::library::array_type(&mut check.asking().checker.rules, pointed)?
    else {
        return Ok(None);
    };
    let (element, count) = (shape.held, shape.length);
    let lists = Lists::new(&mut check.asking(), node, element)?;
    let (zero, one) = (lists.zero, lists.one);
    // The steps every piece shares with the address asked, and the first
    // cell asked below them.
    let (shared, first) = match target.steps.split_last() {
        Some((&Step::Range { from, .. }, shared)) => (shared.to_vec(), from),
        _ => (target.steps.clone(), zero),
    };
    let shared = luminus_checker_asking::addresses::Address {
        root: target.root,
        steps: shared,
        retyped_twice: target.retyped_twice,
    };
    let below = windows_mended(check, node, (&asked.head, at), &shared, below)?;
    let mut pieces = Vec::with_capacity(below.len());
    let mut part = None;
    for held in below {
        let address = argument_of(check, held.type_, at)?;
        let read = luminus_checker_asking::addresses::read(&mut check.asking(), address)?;
        let Some((&last, steps)) = read.steps.split_last() else {
            continue;
        };
        let theirs = luminus_checker_asking::addresses::Address {
            root: read.root,
            steps: steps.to_vec(),
            retyped_twice: read.retyped_twice,
        };
        if !matches!(
            crate::search::relation::relation(check, node, &shared, &theirs)?,
            crate::search::relation::Relation::Same
        ) {
            continue;
        }
        let (start, cells, cell) = match last {
            Step::Range { from, count } => (from, count, false),
            Step::Cell(index) => (index, one, true),
            Step::Field(_) | Step::View(_) | Step::Retype(_) => continue,
        };
        // The pieces of one mend are at one part. Where whether two are
        // reads an unknown, as a part a default gives where the statement
        // ends, the mend waits for it.
        let their_part = argument_of(check, held.type_, part_position)?;
        match part {
            None => part = Some(their_part),
            Some(part) => {
                let of = asked.types[part_position];
                match same_argument(check, node, of, part, their_part, false) {
                    Ok(Same::Converts) => {}
                    Ok(Same::Proved(_) | Same::Apart | Same::Doubt(_)) => return Ok(None),
                    Ok(Same::Stopped(spent)) => return Err(budget(check.checker, node, spent)),
                    Err(stop) => return Err(stop),
                }
            }
        }
        pieces.push(Piece {
            held,
            start,
            count: cells,
            cell,
        });
    }
    let Some(part) = part else {
        return Ok(None);
    };
    // In order of address, each piece where the one before ends: every
    // piece below the address asked is inside it, so each is taken, a
    // start that converts with where the last ended before one decided
    // arithmetic proves there, and the end is asked once none is left. So
    // a scope that contradicts, where every goal is proved, takes the
    // moves a scope that does not would.
    let end = range_end(&mut check.asking(), node, first, count)?;
    let mut order = Vec::with_capacity(pieces.len());
    let mut position = first;
    while !pieces.is_empty() {
        let mut next = None;
        for (index, piece) in pieces.iter().enumerate() {
            if check
                .asking()
                .converts_where_it_stands(piece.start, position)?
            {
                next = Some(index);
                break;
            }
        }
        if next.is_none() {
            for (index, piece) in pieces.iter().enumerate() {
                if same_number(check, node, piece.start, position)?.is_same() {
                    next = Some(index);
                    break;
                }
            }
        }
        let Some(next) = next else {
            return Ok(None);
        };
        let mut piece = pieces.swap_remove(next);
        position = range_end(&mut check.asking(), node, position, piece.count)?;
        piece.start = crate::search::relation::difference(check, node, piece.start, first)?;
        order.push(piece);
    }
    if !same_number(check, node, position, end)?.is_same() {
        return Ok(None);
    }
    if order.is_empty() {
        return Ok(None);
    }
    // The content mended; an access asked `.Uninitialized` is mended to
    // its cells each `.Uninitialized`, then gathered.
    let asked_cells = match content {
        Some(content) => luminus_checker_asking::heads::content_value(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            content,
        )?,
        None => None,
    };
    let empty = crate::moves::mend::pieces::content(&mut check.asking(), node, element, None)?;
    let (content, gathered) = match asked_cells {
        Some(Some(cells)) => (cells, false),
        Some(None) => (lists.replicate(check, count, empty)?, true),
        None => (content_mended(check, &lists, &order)?, false),
    };
    // Where every cell is asked empty, a piece of class `free` that holds
    // values is forgotten first, whatever it holds, and spread into its
    // cells (`language/memory.md`, Forgetting: an array cell by cell, or
    // whole where its cells are not known one by one).
    let asked_empty = gathered || {
        let replicated = lists.replicate(check, count, empty)?;
        check
            .asking()
            .converts_where_it_stands(content, replicated)?
    };
    if asked_empty {
        for piece in &mut order {
            piece.held = emptied(check, node, &piece.held)?;
        }
    }
    // What is left from each piece on: its address, count and content.
    let mut left = Vec::with_capacity(order.len());
    let mut here = (asked.arguments[at], count, content);
    for piece in &order {
        left.push(here);
        let (address, cells, content) = here;
        let rest = lists.difference(check, cells, piece.count)?;
        here = (
            lists.offset(check, (cells, address), piece.count, rest)?,
            rest,
            lists.drop(check, piece.count, content)?,
        );
    }
    let last = order.len() - 1;
    let (address, cells, content) = left[last];
    let mut mended = match order[last].cell {
        true => as_array(
            check,
            node,
            &instance,
            (element, address, content, part),
            &order[last].held,
        )?,
        false => cast_to_cells(
            check,
            node,
            &lists,
            order[last].held.clone(),
            (cells, content),
        )?,
    };
    for index in (0..last).rev() {
        let piece = &order[index];
        let (address, cells, content) = left[index];
        let given = match piece.cell {
            true => {
                let first_address = lists.offset(check, (cells, address), zero, one)?;
                let first_cells = lists.take(check, one, content)?;
                as_array(
                    check,
                    node,
                    &instance,
                    (element, first_address, first_cells, part),
                    &piece.held,
                )?
            }
            false => {
                let taken = lists.take(check, piece.count, content)?;
                cast_to_cells(
                    check,
                    node,
                    &lists,
                    piece.held.clone(),
                    (piece.count, taken),
                )?
            }
        };
        let operands = vec![
            ("T", value_operand(check, node, element)?),
            ("n", value_operand(check, node, cells)?),
            ("at", value_operand(check, node, address)?),
            ("cells", value_operand(check, node, content)?),
            ("part", value_operand(check, node, part)?),
            ("k", value_operand(check, node, piece.count)?),
            ("left", token_operand(check, node, &given)?),
            ("right", token_operand(check, node, &mended)?),
        ];
        let made = moved_through(check, node, &instance, "mend", operands, 1)?;
        mended = held_local(&mut check.checker.rules, made[0])?;
    }
    if last == 0 && !order[0].cell {
        // One piece that is all of what is asked, at another address as
        // written.
        let theirs = argument_of(check, mended.type_, at)?;
        if !check
            .asking()
            .converts_where_it_stands(theirs, asked.arguments[at])?
        {
            mended = cast_to(check, node, mended, asked, &[at])?;
        }
    }
    if gathered {
        mended = gather(check, node, &instance, &mended)?;
    }
    Ok(Some(mended))
}

/// A piece of a mend asked empty: forgotten where it is of class `free`
/// and not empty as it stands, then spread into its cells where it is a
/// range (`moves.rs`, `forgotten`; `spread_whole`). Given as it is
/// otherwise: the move's call then says what it asks.
fn emptied(check: &mut Tokens<'_, '_>, node: Node, held: &Held) -> Stopping<Held> {
    if !holds_free(check, held)? {
        return Ok(held.clone());
    }
    let position = content_position(&mut check.asking(), held)?;
    let content = argument_of(check, held.type_, position)?;
    if empty_as_it_stands(&mut check.asking(), content)? {
        return Ok(held.clone());
    }
    let forgotten = forgotten(check, node, held.clone(), true)?;
    Ok(spread_whole(check, node, &forgotten)?.unwrap_or(forgotten))
}

/// A piece of a mend cast to the cells its move asks of it, `cells`, a
/// list of `count` contents, where its own cells do not convert with
/// them: along the equation of the two arrays, which
/// `equal_contents_give_equal_arrays` gives from that of the lists
/// (`language/memory.md`, At an index), the lists' decided quietly where
/// the mend stands. So a range whose content a call changed to an array
/// of its own, `got`, is mended where the rules of `take`, `drop` and
/// `append` make the lists one, `take(k, append(got, rest))` and `got`
/// with `length(got) == k`. Decided equality proves an equation at the
/// type it is stated at (`language/proofs.md`, Decided equality), so the
/// lemma is written here, where the text says the mend casts. The piece
/// is given as it is where the two convert, where it is no access to an
/// array, or where the lists are not proved one: the move's call then
/// says what it asks. One conversion and at most one decided goal, and
/// two statements in front where it casts.
fn cast_to_cells(
    check: &mut Tokens<'_, '_>,
    node: Node,
    lists: &Lists,
    held: Held,
    (count, cells): (Value, Value),
) -> Stopping<Held> {
    let Some(Array {
        cells: Some(theirs),
        ..
    }) = array(&mut check.asking(), &held)?
    else {
        return Ok(held);
    };
    if check.asking().converts_where_it_stands(theirs, cells)? {
        return Ok(held);
    }
    // At the lists, a list seen as an array is that list.
    let mut sides = [theirs, cells];
    for side in &mut sides {
        if let Some(list) = check.typing().list_seen_as_array(*side)? {
            *side = list;
        }
    }
    // The path to the cells in the token's type: the content of the
    // access, its third argument, then the value of `.Initialized`, the
    // last argument of the content.
    let Some([_, _, content, _]) = check.typing().access_parts(held.type_)? else {
        return Ok(held);
    };
    let Some((_, given)) = check.typing().application(content)? else {
        return Ok(held);
    };
    let path = vec![
        luminus_rules::Step::Unfold,
        luminus_rules::Step::Argument(2),
        luminus_rules::Step::Argument(given.len() as u32 - 1),
    ];
    // `Array`'s row names `List`.
    let of = check.checker.members.proved(Role::List, Role::Array)?;
    let of = luminus_checker_asking::library::applied(&mut check.asking(), of, &[lists.content])?;
    // A decision that waits is a hole the stages decide, whose failure is
    // the mismatch of the piece and its binder.
    let same = match crate::call::proof_casts::decided_at_the_lists(
        check,
        node,
        of,
        (sides[0], sides[1]),
    )? {
        Some(crate::call::proof_casts::Proof::Found(same)) => same,
        Some(crate::call::proof_casts::Proof::Hole) => {
            let asked = check.typing().replaced(held.type_, &path, cells)?;
            crate::call::proof_casts::waiting_at_the_lists(
                &mut check.searching(),
                node,
                of,
                (sides[0], sides[1]),
                (held.type_, asked),
            )?
        }
        None => return Ok(held),
    };
    let lemma = check.checker.needed(
        Role::EqualContentsGiveEqualArrays,
        at_node(node),
        "a piece of a mend cast along its cells",
    )?;
    let operands = vec![
        (Some("T"), value_operand(check, node, lists.element)?),
        (Some("n"), value_operand(check, node, count)?),
        (Some("a"), value_operand(check, node, theirs)?),
        (Some("b"), value_operand(check, node, cells)?),
        (Some("same"), value_operand(check, node, same)?),
    ];
    // The equation of the arrays, a proof bound in front as a `ghost`
    // name, which the cast reads.
    let named = crate::in_front::named_ghost(check, node, move |check: &mut Tokens<'_, '_>| {
        crate::call::called::call_written(
            check,
            node,
            |check| luminus_checker_asking::library::mentioned(check.asking().checker, lemma),
            operands,
            &mut crate::call::called::no_entry,
        )
    })?;
    let crate::in_front::InFront::Written(equal) = named else {
        return Ok(held);
    };
    // The array the lemma's result is at, the list seen as an array, is
    // read off its type, `Equal(T, a, b)`: the cast is to it.
    let equation = check.checker.rules.local_type(equal);
    let Some((_, arguments)) = check.typing().application(equation)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let (Some(&array_type), Some(&to)) = (arguments.first(), arguments.last()) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let along = luminus_checker_asking::heads::Along {
        path: path.clone(),
        of: array_type,
        to,
        proof: Value::local(equal),
    };
    let expected = check.typing().replaced(held.type_, &path, to)?;
    let has = held.type_;
    let local = cast_in_front(
        check,
        node,
        &move |check| written(check, &held),
        &[along],
        (has, expected),
    )?;
    held_local(&mut check.checker.rules, local)
}

/// `instance.as_array(T, at, cells, part, cell)`: a cell given back as
/// the array of one cell at `at` whose content is `cells`, the cell cast
/// to its binder by the rule of the call.
fn as_array<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    instance: &Instance<'s>,
    (element, at, cells, part): (Value, Value, Value, Value),
    cell: &Held,
) -> Stopping<Held> {
    let given = vec![
        ("T", value_operand(check, node, element)?),
        ("at", value_operand(check, node, at)?),
        ("cells", value_operand(check, node, cells)?),
        ("part", value_operand(check, node, part)?),
        ("cell", token_operand(check, node, cell)?),
    ];
    let made = moved_through(check, node, instance, "as_array", given, 1)?;
    held_local(&mut check.checker.rules, made[0])
}

/// A token of an array asked `.Uninitialized` whole, whose content is its
/// cells: gathered (`gather`), the converse of `spread`, where decided
/// equality proves its cells each `.Uninitialized`, whatever the class of
/// what the cells may hold; the token and what the comparison waits on,
/// where it waits.
/// None where the token is no array of a former with an instance of
/// `Sliceable`, or its cells are not proved empty: then only forgetting
/// empties it (`moves.rs`, `forgotten`).
// tidy(waits carried): passes: a gathering that waits passes up with what it holds
pub(crate) fn gathered_whole(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
) -> Stopping<Option<crate::moves::Taken>> {
    let Some(array) = array(&mut check.asking(), held)? else {
        return Ok(None);
    };
    if array.cells.is_none() {
        return Ok(None);
    }
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Sliceable,
        &asked,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    // The token `gather` takes, its cells each `.Uninitialized`, as the
    // move's type writes it.
    let given = [array.element, array.count, array.at];
    let Some(taken) = crate::moves::move_binder(check, &instance, "gather", &given)? else {
        return Ok(None);
    };
    let Some(empty) = read(&mut check.asking(), taken)? else {
        return Ok(None);
    };
    let Some(position) = empty.roles.content else {
        return Ok(None);
    };
    let has = argument_of(check, held.type_, position)?;
    let wanted = empty.arguments[position];
    let held = match Waited::keeping(same_argument(
        check,
        node,
        empty.types[position],
        has,
        wanted,
        false,
    ))? {
        AnswerOrWait::Answer(Same::Converts) => held.clone(),
        AnswerOrWait::Answer(Same::Proved(_)) => {
            cast_to(check, node, held.clone(), &empty, &[position])?
        }
        // The comparison waits on an unknown of the statement: the
        // request waits with it, as one whose part does.
        AnswerOrWait::Waits(on) => {
            return Ok(Some(crate::moves::Taken::Waits {
                held: held.clone(),
                on,
            }));
        }
        AnswerOrWait::Answer(_) => return Ok(None),
    };
    Ok(Some(crate::moves::Taken::Held(gather(
        check, node, &instance, &held,
    )?)))
}

/// `instance.gather(T, n, at, access)`: an array whose cells are each
/// `.Uninitialized` as one that is.
fn gather<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
) -> Stopping<Held> {
    let array = array(&mut check.asking(), held)?.ok_or(luminus_rules::Wrong::malformed())?;
    let given = vec![
        ("T", value_operand(check, node, array.element)?),
        ("n", value_operand(check, node, array.count)?),
        ("at", value_operand(check, node, array.at)?),
        ("access", token_operand(check, node, held)?),
    ];
    let made = moved_through(check, node, instance, "gather", given, 1)?;
    held_local(&mut check.checker.rules, made[0])
}

/// The content a mend gives where the request leaves it open
/// (`language/memory.md`, At an index, the table of the mend): the
/// content the pieces were cut from, read off a piece whose content is
/// its cut of it, with each piece that changed applied by its row in
/// order of address, a cell by `update` and a range by the splice
/// `append(take(from, cells), append(r, drop(count, drop(from, cells))))`,
/// the rest spelled as the cut of the range leaves it.
/// Where no piece holds its cut of a content, every cell changed: the
/// contents of the pieces in order, each cell an array of one.
///
/// Time: for each piece, O(the calls of `take`, `drop` and `content_at`
/// its content is written with) candidates, each compared with every
/// piece by conversion. Space: the candidates.
fn content_mended(check: &mut Tokens<'_, '_>, lists: &Lists, order: &[Piece]) -> Stopping<Value> {
    // What each piece holds: a cell its content, an array the list of
    // its cells, each `.Uninitialized` where the array is.
    let mut contents = Vec::with_capacity(order.len());
    for piece in order {
        let position = content_position(&mut check.asking(), &piece.held)?;
        let content = argument_of(check, piece.held.type_, position)?;
        contents.push(
            match (
                piece.cell,
                luminus_checker_asking::heads::content_value(
                    &mut check.asking(),
                    luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                    content,
                )?,
            ) {
                (true, _) => Some(content),
                (false, Some(Some(cells))) => Some(cells),
                (false, Some(None)) => {
                    let empty = crate::moves::mend::pieces::content(
                        &mut check.asking(),
                        lists.node,
                        lists.element,
                        None,
                    )?;
                    Some(lists.replicate(check, piece.count, empty)?)
                }
                (false, None) => None,
            },
        );
    }
    // The candidates: each piece's content read back through the calls
    // a cut writes.
    let mut candidates = Vec::new();
    for content in contents.iter().flatten() {
        let mut at = *content;
        loop {
            let inner = if let Some(call) = luminus_checker_asking::library::library_call(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                at,
                &[Role::Take, Role::Drop],
            )? {
                call.get(2).copied()
            } else if let Some(call) = luminus_checker_asking::library::library_call(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                at,
                &[Role::ContentAt],
            )? {
                call.get(1).copied()
            } else {
                None
            };
            let Some(inner) = inner else {
                break;
            };
            candidates.push(inner);
            at = inner;
        }
    }
    for base in candidates {
        let unchanged = unchanged_pieces(check, lists, order, &contents, base)?;
        if !unchanged.iter().any(|&same| same) {
            continue;
        }
        let mut mended = base;
        for ((piece, content), same) in order.iter().zip(&contents).zip(unchanged) {
            if same {
                continue;
            }
            let Some(content) = *content else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            mended = match piece.cell {
                true => lists.update(check, mended, piece.start, content)?,
                false => {
                    let before = lists.take(check, piece.start, mended)?;
                    let from = lists.drop(check, piece.start, mended)?;
                    let after = lists.drop(check, piece.count, from)?;
                    let tail = lists.append(check, content, after)?;
                    lists.append(check, before, tail)?
                }
            };
        }
        return Ok(mended);
    }
    // Every cell changed: the pieces' contents in order.
    let one = lists.one;
    let mut whole = None;
    for (piece, content) in order.iter().zip(&contents).rev() {
        let Some(content) = *content else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let list = match piece.cell {
            true => lists.replicate(check, one, content)?,
            false => content,
        };
        whole = Some(match whole {
            None => list,
            Some(after) => lists.append(check, list, after)?,
        });
    }
    whole.ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// Whether each piece holds its cut of `base`, as the chain of the mend
/// writes the cut: `take(k_j, c_j)` of an array, the whole rest `c_j` of
/// the last, `content_at(take(1, c_j), 0)` of a cell, with `c_0` the base
/// and `c_{j+1}` `drop(k_j, c_j)`. By conversion.
fn unchanged_pieces(
    check: &mut Tokens<'_, '_>,
    lists: &Lists,
    order: &[Piece],
    contents: &[Option<Value>],
    base: Value,
) -> Stopping<Vec<bool>> {
    let (zero, one) = (lists.zero, lists.one);
    let mut unchanged = Vec::with_capacity(order.len());
    let mut rest = base;
    for (index, (piece, content)) in order.iter().zip(contents).enumerate() {
        let Some(content) = *content else {
            unchanged.push(false);
            rest = lists.drop(check, piece.count, rest)?;
            continue;
        };
        let cut = lists.take(check, piece.count, rest)?;
        let same = match piece.cell {
            true => {
                let first = lists.take(check, one, rest)?;
                let cell = lists.content_at(check, first, zero)?;
                check.asking().converts_where_it_stands(content, cell)?
            }
            false => {
                check.asking().converts_where_it_stands(content, cut)?
                    || (index + 1 == order.len()
                        && check.asking().converts_where_it_stands(content, rest)?)
            }
        };
        unchanged.push(same);
        rest = lists.drop(check, piece.count, rest)?;
    }
    Ok(unchanged)
}

/// The place of the content among the arguments of a token's type.
fn content_position(check: &mut Asking<'_, '_>, held: &Held) -> Stopping<usize> {
    let Some(asked) = read(check, held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    asked
        .roles
        .content
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// The functions of the prelude over the contents of an array of one
/// element type, as values, and the addresses of its ranges. Each is read
/// where a token of an array is cut or mended through an instance of
/// `Sliceable`, whose row names each but `append` and `update`: those a
/// mend that writes needs (LUS1004 at `node` where none plays them).
struct Lists {
    node: Node,
    element: Value,
    content: Value,
    zero: Value,
    one: Value,
}

/// What needs `append` and `update`.
const MENDED: &str = "a write or a mend of an array";

impl Lists {
    fn new(check: &mut Asking<'_, '_>, node: Node, element: Value) -> Stopping<Self> {
        let content = sliceable(check, Role::Content, &[element])?;
        let zero = luminus_checker_asking::library::natural_value(check, node, &[])?;
        let one = luminus_checker_asking::library::natural_value(check, node, &[1])?;
        Ok(Self {
            node,
            element,
            content,
            zero,
            one,
        })
    }

    fn take(&self, check: &mut Tokens<'_, '_>, count: Value, items: Value) -> Stopping<Value> {
        sliceable(
            &mut check.asking(),
            Role::Take,
            &[self.content, count, items],
        )
    }

    fn drop(&self, check: &mut Tokens<'_, '_>, count: Value, items: Value) -> Stopping<Value> {
        sliceable(
            &mut check.asking(),
            Role::Drop,
            &[self.content, count, items],
        )
    }

    fn append(&self, check: &mut Tokens<'_, '_>, left: Value, right: Value) -> Stopping<Value> {
        let append = check
            .checker
            .needed(Role::Append, at_node(self.node), MENDED)?;
        luminus_checker_asking::library::applied(
            &mut check.asking(),
            append,
            &[self.content, left, right],
        )
    }

    fn replicate(&self, check: &mut Tokens<'_, '_>, count: Value, item: Value) -> Stopping<Value> {
        sliceable(
            &mut check.asking(),
            Role::Replicate,
            &[self.content, count, item],
        )
    }

    fn update(
        &self,
        check: &mut Tokens<'_, '_>,
        cells: Value,
        index: Value,
        value: Value,
    ) -> Stopping<Value> {
        let update = check
            .checker
            .needed(Role::Update, at_node(self.node), MENDED)?;
        luminus_checker_asking::library::applied(
            &mut check.asking(),
            update,
            &[self.element, cells, index, value],
        )
    }

    fn content_at(
        &self,
        check: &mut Tokens<'_, '_>,
        cells: Value,
        index: Value,
    ) -> Stopping<Value> {
        sliceable(
            &mut check.asking(),
            Role::ContentAt,
            &[self.element, cells, index],
        )
    }

    fn difference(&self, check: &mut Tokens<'_, '_>, high: Value, low: Value) -> Stopping<Value> {
        sliceable(&mut check.asking(), Role::TruncatedDifference, &[high, low])
    }

    /// `at_offset(at, from, count = count)` of the array of `cells` at `at`.
    fn offset(
        &self,
        check: &mut Tokens<'_, '_>,
        (cells, at): (Value, Value),
        from: Value,
        count: Value,
    ) -> Stopping<Value> {
        sliceable(
            &mut check.asking(),
            Role::AtOffset,
            &[self.element, cells, at, from, count],
        )
    }
}

/// A role `Sliceable`'s row names, applied: the cut and the mend of an
/// array are moves through an instance of it.
fn sliceable(check: &mut Asking<'_, '_>, role: Role, arguments: &[Value]) -> Stopping<Value> {
    let played = check.checker.members.proved(role, Role::Sliceable)?;
    luminus_checker_asking::library::applied(check, played, arguments)
}

/// The end of a range of an array, `from + count`, which a cut or a mend
/// reads (LUS1004 at `node` where the run plays no `natural_sum`).
fn range_end(check: &mut Asking<'_, '_>, node: Node, from: Value, count: Value) -> Stopping<Value> {
    let sum = check.checker.needed(
        Role::NaturalSum,
        at_node(node),
        "a cut or a mend of an array",
    )?;
    luminus_checker_asking::addresses::sum(check, sum, from, count)
}

/// A token of an array with the cell at `index` forgotten, where the cell
/// is not proved `.Uninitialized` (`language/memory.md`, Forgetting): cut
/// at the cell, the cell forgotten through its former's instance of
/// `Forgettable` (`moves.rs`, `forgotten`), and the pieces mended to the
/// content with the cell `.Uninitialized`, `update(cells, index,
/// .Uninitialized)`, as `forget_at` of `memory.lus` is written. None where
/// the token is no array of a former with an instance of `Sliceable`.
pub(crate) fn forgotten_at(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: Held,
    index: Value,
) -> Stopping<Option<Held>> {
    let Some(array) = array(&mut check.asking(), &held)? else {
        return Ok(None);
    };
    let Some(cells) = array.cells else {
        return Ok(None);
    };
    let lists = Lists::new(&mut check.asking(), node, array.element)?;
    let empty =
        crate::moves::mend::pieces::content(&mut check.asking(), node, array.element, None)?;
    // Where the cell is proved empty, nothing is forgotten; where that
    // is not known yet, forgetting it is a move as right.
    let there = lists.content_at(check, cells, index)?;
    let content = sliceable(&mut check.asking(), Role::Content, &[array.element])?;
    let at_node = luminus_checker_state::checker::node(node);
    // Forgetting a cell that turns out empty loses nothing, so a decision
    // that waits answers here as one that did not prove it.
    if let Some(goal) = luminus_checker_asking::library::equation_goal(
        &mut check.asking(),
        at_node,
        [content, there, empty],
    )? && let Some(Proved::Yes(_)) =
        Waited::answered_for_good(prove(check, node, goal), ForGood::LosesNothing)?
    {
        return Ok(Some(held));
    }
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    let Some(at) = asked.roles.address else {
        return Ok(None);
    };
    let Some(cell) = cut_by(check, node, held, Step::Cell(index))? else {
        return Ok(None);
    };
    forgotten(check, node, cell, true)?;
    // The array mended at the content the mend gives: the content it was
    // cut from with the cell empty, `update(cells, index, .Uninitialized)`.
    match mended_below(check, node, &asked, at)? {
        Some(mended) => Ok(Some(mended)),
        None => Err(missing(&mut check.asking(), node, None, (None, None))),
    }
}

/// The piece of a token of an array that holds some of the cells asked
/// and others, cut at the edges of what is asked: at the first cell asked
/// where the token starts before it, and at the end asked where the token
/// ends past it, each side decided by arithmetic. Where a side is not
/// decided, what the arithmetic found against it. None where the token is
/// no range below the steps of the address asked. Silicon takes a request
/// from every chunk that meets it
/// (`QuantifiedChunkSupport.removePermissions`).
pub(crate) fn inside(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    at: usize,
    held: Held,
) -> Stopping<Option<Result<Held, String>>> {
    use crate::search::relation::proved_order;
    let Some(pointed) = pointed(&mut check.asking(), asked)? else {
        return Ok(None);
    };
    let Some(shape) =
        luminus_checker_asking::library::array_type(&mut check.asking().checker.rules, pointed)?
    else {
        return Ok(None);
    };
    let target = luminus_checker_asking::addresses::read(&mut check.asking(), asked.arguments[at])?;
    let zero = luminus_checker_asking::library::natural_value(&mut check.asking(), node, &[])?;
    let (shared, first) = match target.steps.split_last() {
        Some((&Step::Range { from, .. }, shared)) => (shared.to_vec(), from),
        _ => (target.steps.clone(), zero),
    };
    let end = range_end(&mut check.asking(), node, first, shape.length)?;
    let theirs = argument_of(check, held.type_, at)?;
    let read = luminus_checker_asking::addresses::read(&mut check.asking(), theirs)?;
    let Some((&Step::Range { from: start, count }, steps)) = read.steps.split_last() else {
        return Ok(None);
    };
    let (asked_shared, their_shared) = (
        luminus_checker_asking::addresses::Address {
            root: target.root,
            steps: shared,
            retyped_twice: target.retyped_twice,
        },
        luminus_checker_asking::addresses::Address {
            root: read.root,
            steps: steps.to_vec(),
            retyped_twice: read.retyped_twice,
        },
    );
    if !matches!(
        crate::search::relation::relation(check, node, &asked_shared, &their_shared)?,
        crate::search::relation::Relation::Same
    ) {
        return Ok(None);
    }
    let finish = range_end(&mut check.asking(), node, start, count)?;
    // Where the piece inside starts, and how far into the token.
    let (from, low) = match proved_order(check, node, (first, start), false)? {
        Ok(()) => (zero, start),
        Err(why) => match proved_order(check, node, (start, first), true)?.answer() {
            Some(()) => (
                crate::search::relation::difference(check, node, first, start)?,
                first,
            ),
            None => return Ok(Some(Err(why))),
        },
    };
    // Where it ends: the token's own end, the cells left past the start
    // as the cut writes them, or the end asked.
    let cells = match proved_order(check, node, (finish, end), false)? {
        Ok(()) => {
            match luminus_checker_asking::addresses::is_zero(&mut check.checker.rules, from)? {
                true => count,
                false => {
                    let difference = check.checker.needed(
                        Role::TruncatedDifference,
                        at_node(node),
                        "a range of an array",
                    )?;
                    luminus_checker_asking::library::applied(
                        &mut check.asking(),
                        difference,
                        &[count, from],
                    )?
                }
            }
        }
        Err(why) => match proved_order(check, node, (end, finish), true)?.answer() {
            Some(()) => crate::search::relation::difference(check, node, end, low)?,
            None => return Ok(Some(Err(why))),
        },
    };
    Ok(cut_by(check, node, held, Step::Range { from, count: cells })?.map(Ok))
}
