//! A token of a cell seen at another type, through its former's instance
//! of `Reinterpretable` (`language/tokens.md`, Bytes; `language/memory.md`,
//! Bytes): the step `Retype(U)` of an address, `retype(U, at)`, the first
//! `size(U)` bytes of the cell at `at` seen as a `U`.
//!
//! **The cut** of a token at `a`, a cell of `T`, down to `retype(U, a)`:
//! - `U` is the bytes of `T`, `Array(Byte, size(T))`: `as_bytes` where
//!   the token is whole, `as_full_bytes` below (its `Filled` a hole);
//! - `T` is `Array(Byte, n)` with `n` the size of `U`: `as_uninitialized`
//!   where the bytes are all `.Uninitialized`, else `as_value` (its
//!   `Valid`, `Kept` and `Aligned` holes);
//! - `T` is `Array(Byte, n)` and `U` is smaller: the first `size(U)` bytes
//!   are cut as a range (`sliced.rs`), cast to `retype(Array(Byte,
//!   size(U)), a)`, and taken as above;
//! - any other `T`: to its bytes first, then as above.
//!
//! **The mend** of a token at `retype(U, a)` into the cell of `T` at `a`
//! a request asks (`mended`): the token to its bytes where `U` is no
//! bytes; where `U` is narrower, those bytes cast to the range of the
//! first `size(U)` bytes of `a` (`offset_zero_is_retype`,
//! `retype_retype`) and mended with the rest of them, which the cut left
//! in scope, as any range of an array is (`sliced.rs`, `mended`); then
//! the cell over the bytes, by the move the content of the bytes calls
//! for. A request that asks the cell empty forgets the bytes first where
//! they hold anything (`moves.rs`, `forgotten`), and bytes `.Uninitialized`
//! whole are spread into their cells, the form `as_uninitialized` takes.
//!
//! A move from bytes to a cell owes `Aligned` of the cell, which no fact
//! of a token states yet: a program states it. Each premise the moved
//! token's type names, `valid` of `as_value`, is proved where the move is
//! written (`proof_of`): left a hole, a cast in front of it would be
//! stuck on it.
//!
//! `Array` and `Byte` are read by the former each is to the backend's
//! table (`Known::Former`, `Table::Array` and `Table::Byte`), which their
//! roles state, and `size` as `size_of(layout(T))`, two roles: no name
//! of the library is compared. A former of the program with an instance
//! is seen as its bytes as an access is; each move is a call through the
//! instance (`moves.rs`, `moved_through`), as RefinedC moves between a
//! typed cell and `uninit`/`value` by its layout, and as CompCert's
//! `decode_val` reads a value off the bytes of its chunk.
//!
//! Time: at most four moves a step, each one call bound in front of the
//! statement, a cut of a range and a cast among them; a few conversions
//! of types and numbers. Space: the pieces.

use crate::moves::{
    Applied, Asked, Held, Instance, Proved, argument_of, at_class, budget, cast_in_front,
    held_local, instance_of, moved_through, prove, read, token_operand, value_operand, written,
};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::checker::{Stop, node as at_node};
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::role_table::Role;
use luminus_rules::HoldsTyping;
use luminus_rules::Value;

/// What a narrower cell seen over the bytes of a wider one reads.
const NARROWER: &str = "a cell seen over the bytes of a wider one";
/// A token read off its type: the cell's type, address, content and
/// part.
struct Cell {
    of: Value,
    at: Value,
    content: Value,
    part: Value,
}

fn cell(rules: &mut luminus_rules::Check<'_>, held: &Held) -> Stopping<Cell> {
    let Some([of, at, content, part]) = rules.typing().access_parts(held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    Ok(Cell {
        of,
        at,
        content,
        part,
    })
}

/// A token at `a` cut down to `retype(to, a)`: the piece at it, written
/// at the address the moves give, which the search casts to the one
/// asked. None where the token's former has no instance of
/// `Reinterpretable`.
pub(crate) fn cut_by(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: Held,
    to: Value,
) -> Stopping<Option<Held>> {
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Reinterpretable,
        &asked,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    let mut held = held;
    let token = cell(&mut check.checker.rules, &held)?;
    // A cell that is no bytes goes to its bytes first.
    if luminus_checker_unification::library::bytes_count(
        &mut check.asking().checker.rules,
        token.of,
    )?
    .is_none()
        || is_bytes_of(&mut check.asking(), to, token.of)?
    {
        held = to_bytes(check, node, &instance, &held)?;
        if is_bytes_of(&mut check.asking(), to, token.of)? {
            return Ok(Some(held));
        }
    }
    // Bytes, as many as a cell of `to` or more: the first of them taken.
    let bytes = cell(&mut check.checker.rules, &held)?;
    let count = luminus_checker_unification::library::bytes_count(
        &mut check.asking().checker.rules,
        bytes.of,
    )?
    .ok_or(luminus_rules::Wrong::malformed())?;
    let size = luminus_checker_propositions::valid::size(&mut check.asking(), to)?;
    if !check.asking().converts_where_it_stands(count, size)? {
        let zero =
            luminus_checker_unification::library::natural_value(&mut check.asking(), node, &[])?;
        let first = luminus_checker_unification::addresses::Step::Range {
            from: zero,
            count: size,
        };
        held = match crate::moves::sliced::cut_by(check, node, held, first)? {
            Some(piece) => piece,
            None => return Ok(None),
        };
        // The first bytes, at the address of the narrower bytes, which
        // owes that they are no more than the bytes.
        let narrower = luminus_checker_unification::library::bytes_type(
            &mut check.asking(),
            size,
            Role::Reinterpretable,
        )?;
        let fits = check
            .checker
            .needed(Role::NaturalLessOrEqual, at_node(node), NARROWER)?;
        let fits = luminus_checker_unification::library::applied(
            &mut check.asking(),
            fits,
            &[size, count],
        )?;
        let printed = luminus_checker_report::printer::printed(check.checker, fits);
        let fits = crate::search::owed_proof(
            &mut check.searching(),
            node,
            fits,
            (
                Code::ArithmeticHoleFails,
                "proofs.md#decided-arithmetic",
                Message::new(
                    "the cell asked is larger than the bytes it is seen over: `{goal}` fails",
                )
                .with("goal", Named::Text(printed)),
            ),
        )?;
        let retype = check
            .checker
            .needed(Role::Retype, at_node(node), NARROWER)?;
        let address = luminus_checker_unification::library::applied(
            &mut check.asking(),
            retype,
            &[bytes.of, narrower, bytes.at, fits],
        )?;
        held = at_address(check, node, held, address)?;
    }
    Ok(Some(from_bytes(check, node, &instance, &held, to)?))
}

/// The token at the cell `address` of type `of` taken back from a token
/// at the cell seen at another type, `retype(U, address)`: to the bytes
/// of `U` where `U` is no bytes, then a cell of `of` over them, cast to
/// `address`. None where no token in scope is at such a step below it,
/// or its former has no instance of `Reinterpretable`. A token at a
/// narrower cell is taken back by the mend of the range of its bytes
/// with the rest (`narrower_mended`).
pub(crate) fn mended(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (asked, at): (&Asked, usize),
    of: Value,
) -> Stopping<Option<Held>> {
    let address = asked.arguments[at];
    let target = luminus_checker_unification::addresses::read(&mut check.asking(), address)?;
    let (live, _) = at_class(check, asked.key(), address)?;
    let mut found = None;
    for held in live {
        let theirs = argument_of(check, held.type_, at)?;
        let read = luminus_checker_unification::addresses::read(&mut check.asking(), theirs)?;
        if read.steps.len() != target.steps.len() + 1 {
            continue;
        }
        let Some(&luminus_checker_unification::addresses::Step::Retype(to)) = read.steps.last()
        else {
            continue;
        };
        let mut above = read.clone();
        above.steps.pop();
        if !matches!(
            crate::search::relation::relation(check, node, &target, &above)?,
            crate::search::relation::Relation::Same | crate::search::relation::Relation::Equal
        ) {
            continue;
        }
        found = Some((held, to));
        break;
    }
    let Some((held, to)) = found else {
        return Ok(None);
    };
    let Some(token) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Reinterpretable,
        &token,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    let mut held = held;
    if !is_bytes_of(&mut check.asking(), to, of)? {
        let size = luminus_checker_propositions::valid::size(&mut check.asking(), to)?;
        let whole = luminus_checker_propositions::valid::size(&mut check.asking(), of)?;
        if luminus_checker_unification::library::bytes_count(&mut check.asking().checker.rules, to)?
            .is_none()
        {
            held = to_bytes(check, node, &instance, &held)?;
        }
        if !check.asking().converts_where_it_stands(size, whole)? {
            held = narrower_mended(check, node, held, (asked, at), (of, size, whole))?;
        }
    }
    // A request that asks the cell empty forgets its bytes first, where
    // they hold anything (`language/tokens.md`, Bytes).
    if let Some(content) = crate::moves::mend::asked_content(&mut check.asking(), asked)?
        && matches!(
            luminus_checker_unification::heads::content_value(
                &mut check.asking(),
                luminus_checker_unification::shapes::Stands::WhereTheStepStands,
                content
            )?,
            Some(None)
        )
    {
        let bytes = cell(&mut check.checker.rules, &held)?;
        let holds = match luminus_checker_unification::heads::content_value(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::WhereTheStepStands,
            bytes.content,
        )? {
            Some(Some(cells)) => !all_empty(&mut check.asking(), cells, bytes.of)?,
            Some(None) | None => false,
        };
        if holds {
            held = crate::moves::forgotten(check, node, held, true)?;
        }
    }
    let back = from_bytes(check, node, &instance, &held, of)?;
    Ok(Some(at_address(check, node, back, address)?))
}

/// The bytes of the wider cell of `of` at the address asked, mended from
/// the bytes of a narrower cell, its first `size` of `whole`, and the
/// rest, which its cut left in scope (`sliced.rs`, `mended`): the bytes of
/// the narrower cell are the range of the first `size` bytes, by
/// `offset_zero_is_retype` and `retype_retype`, cast there, then the
/// range is mended with the pieces after it as any range of an array is.
/// LUS4018 where the rest is not in scope.
fn narrower_mended(
    check: &mut Tokens<'_, '_>,
    node: Node,
    bytes: Held,
    (asked, at): (&Asked, usize),
    (of, size, whole): (Value, Value, Value),
) -> Stopping<Held> {
    let address = asked.arguments[at];
    let bytes_of = check
        .checker
        .needed(Role::BytesOf, at_node(node), NARROWER)?;
    let wider = luminus_checker_unification::library::applied(
        &mut check.asking(),
        bytes_of,
        &[of, address],
    )?;
    let byte = check
        .checker
        .members
        .proved(Role::Byte, Role::Reinterpretable)?;
    let byte = luminus_checker_unification::library::applied(&mut check.asking(), byte, &[])?;
    let zero = luminus_checker_unification::library::natural_value(&mut check.asking(), node, &[])?;
    let at_offset = check
        .checker
        .needed(Role::AtOffset, at_node(node), NARROWER)?;
    let first = luminus_checker_unification::library::applied(
        &mut check.asking(),
        at_offset,
        &[byte, whole, wider, zero, size],
    )?;
    let piece = at_address(check, node, bytes, first)?;
    // The request of the wider bytes, at the piece's part: the access to
    // all of them at their address, of no content asked.
    let (Some(position), Some(part_at)) = (asked.roles.address, asked.roles.part) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(theirs) = read(&mut check.asking(), piece.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let part = theirs.arguments[part_at];
    let all = luminus_checker_unification::library::bytes_type(
        &mut check.asking(),
        whole,
        Role::Reinterpretable,
    )?;
    let empty = crate::moves::mend::pieces::content(&mut check.asking(), node, all, None)?;
    // The bytes held are an access.
    let access = check.checker.members.proved(Role::Access, Role::Access)?;
    let over = luminus_checker_unification::library::applied(
        &mut check.asking(),
        access,
        &[all, wider, empty, part],
    )?;
    let Some(request) = read(&mut check.asking(), over)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    match crate::search::address::mended_below(check, node, &request, position)? {
        Some(mended) => Ok(mended),
        None => {
            let printed = luminus_checker_report::printer::printed(check.checker, over);
            Err(crate::search::errors::missing(
                &mut check.asking(),
                node,
                Some((printed, Vec::new(), request.head.clone())),
                None,
            ))
        }
    }
}

/// The token at the bytes of its cell: `as_bytes` of a whole token,
/// `as_full_bytes` of one below part 1, whose content is to be a value
/// (LUS4019 otherwise, as a cut below part 1 is).
fn to_bytes<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
) -> Stopping<Held> {
    let token = cell(&mut check.checker.rules, held)?;
    let whole =
        luminus_checker_unification::heads::is_whole(&mut check.asking(), held.type_, token.part)?;
    let mut given = vec![
        ("T", value_operand(check, node, token.of)?),
        ("at", value_operand(check, node, token.at)?),
    ];
    let field = if whole {
        given.push(("content", value_operand(check, node, token.content)?));
        "as_bytes"
    } else {
        let Some(Some(item)) = luminus_checker_unification::heads::content_value(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::WhereTheStepStands,
            token.content,
        )?
        else {
            return Err(below_whole(check.checker, node));
        };
        given.push(("item", value_operand(check, node, item)?));
        given.push(("part", value_operand(check, node, token.part)?));
        "as_full_bytes"
    };
    given.push(("access", token_operand(check, node, held)?));
    let made = moved_through(check, node, instance, field, given, 1)?;
    held_local(&mut check.checker.rules, made[0])
}

/// The token at a cell of `to` over bytes as many as its size:
/// `as_uninitialized` where they are all `.Uninitialized`, else
/// `as_value`.
fn from_bytes<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    instance: &Instance<'s>,
    held: &Held,
    to: Value,
) -> Stopping<Held> {
    let bytes = cell(&mut check.checker.rules, held)?;
    // Which move is chosen reads the content where the step stands, the
    // comparison with empty cells too: through the door of a loop's head,
    // which keeps a part either rests on. Bytes `.Uninitialized` whole
    // are first spread into their cells, the form `as_uninitialized`
    // takes them in.
    let (empty, whole_empty) =
        luminus_checker_unification::heads::where_it_stands(check, |check| {
            Ok(
                match luminus_checker_unification::heads::content_value(
                    &mut check.asking(),
                    luminus_checker_unification::shapes::Stands::WhereTheStepStands,
                    bytes.content,
                )? {
                    Some(None) => (true, true),
                    Some(Some(cells)) => (all_empty(&mut check.asking(), cells, bytes.of)?, false),
                    None => (false, false),
                },
            )
        })?;
    let spread = match whole_empty {
        true => crate::moves::sliced::spread_whole(check, node, held)?,
        false => None,
    };
    let held = spread.as_ref().unwrap_or(held);
    let mut given = vec![
        ("T", value_operand(check, node, to)?),
        ("raw", value_operand(check, node, bytes.at)?),
    ];
    let field = if empty {
        "as_uninitialized"
    } else {
        let Some(Some(cells)) = luminus_checker_unification::heads::content_value(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::WhereTheStepStands,
            bytes.content,
        )?
        else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        given.push(("bytes", value_operand(check, node, cells)?));
        given.push(("part", value_operand(check, node, bytes.part)?));
        // The value the cell holds is the one `Valid` reads off the
        // bytes, which the type of the cell names, and the rest of the
        // request compares: it is found here, where the move is written,
        // and `kept` and `aligned` where its statement ends.
        let valid = valid_proof(check, node, to, cells)?;
        given.push(("valid", value_operand(check, node, valid)?));
        "as_value"
    };
    given.push(("access", token_operand(check, node, held)?));
    let made = moved_through(check, node, instance, field, given, 1)?;
    held_local(&mut check.checker.rules, made[0])
}

/// The proof that `bytes` are a value of `of`, by the decider of `Valid`
/// (`luminus_checker_propositions`, `valid/`), where the move is written:
/// LUS3005 where they are none, with what it found. Where what it reads
/// waits on an unknown, the request waits for it (`Stop::Waits`, which
/// the search takes back to where the request began: `lib.rs`,
/// `find_among`), since the value is what the rest of the request reads.
fn valid_proof(check: &mut Tokens<'_, '_>, node: Node, of: Value, bytes: Value) -> Stopping<Value> {
    let goal = luminus_checker_propositions::valid::goal(&mut check.asking(), of, bytes)?;
    let proved = luminus_rules::Typing::aside(check, |check| prove(check, node, goal))?;
    let why = match proved {
        Proved::Yes(proof) => return Ok(proof),
        Proved::Stopped(spent) => return Err(budget(check.checker, node, spent)),
        Proved::No(why) => why,
    };
    let goal = luminus_checker_report::printer::printed(check.checker, goal);
    let message = match why.is_empty() {
        true => Message::new("the bytes asked as a cell are no value of its type: `{goal}` fails"),
        false => Message::new(
            "the bytes asked as a cell are no value of its type: `{goal}` fails: {why}",
        )
        .with("why", Named::Text(why)),
    };
    Err(reported(
        check.checker,
        node,
        Code::ValidFails,
        message.with("goal", Named::Text(goal)),
    ))
}

/// Whether the cells of an array of type `of` are `[.Uninitialized; n]`,
/// by conversion: an empty cell's bytes, and an empty array spread.
fn all_empty(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    cells: Value,
    of: Value,
) -> Stopping<bool> {
    let array =
        luminus_checker_unification::library::array_type(&mut check.asking().checker.rules, of)?
            .ok_or(luminus_rules::Wrong::malformed())?;
    // `Reinterpretable`'s row writes `[.Uninitialized; n]`.
    let replicate = check
        .checker
        .members
        .proved(Role::Replicate, Role::Reinterpretable)?;
    let empty = luminus_checker_unification::library::empty_cells(
        &mut check.asking(),
        array.held,
        array.length,
        replicate,
    )?;
    check.asking().converts_where_it_stands(cells, empty)
}

/// The token cast to the same token at `address`, along the proof
/// decided equality writes that the two addresses are one.
fn at_address(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: Held,
    address: Value,
) -> Stopping<Held> {
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(position) = asked.roles.address else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let expected = check.typing().replaced(
        held.type_,
        &[
            luminus_rules::Step::Unfold,
            luminus_rules::Step::Argument(position as u32),
        ],
        address,
    )?;
    let has = held.type_;
    let local = cast_in_front(
        check,
        node,
        &move |check| written(check, &held),
        &[],
        (has, expected),
    )?;
    held_local(&mut check.checker.rules, local)
}

/// Whether `bytes` is the type of the bytes of a cell of `of`,
/// `Array(Byte, size(of))`, its count by conversion.
fn is_bytes_of(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    bytes: Value,
    of: Value,
) -> Stopping<bool> {
    let Some(count) = luminus_checker_unification::library::bytes_count(
        &mut check.asking().checker.rules,
        bytes,
    )?
    else {
        return Ok(false);
    };
    let size = luminus_checker_propositions::valid::size(&mut check.asking(), of)?;
    check.asking().converts_where_it_stands(count, size)
}

/// A token below part 1 whose content is not known to be a value has no
/// bytes to give: another holder may hold them as they are (LUS4019).
fn below_whole(check: &mut Checker<'_>, node: Node) -> Stop {
    let message = Message::new(
        "the bytes of a cell below part 1 are asked, and its content is not known to be a value: below part 1 only a value with no empty cell is seen as its bytes",
    );
    reported(check, node, Code::AccessNotWhole, message)
}

/// A diagnostic of a move, found by the rule of the search.
fn reported(check: &mut Checker<'_>, node: Node, code: Code, message: Message) -> Stop {
    let diagnostic =
        luminus_diagnostics::Diagnostic::new(code, check.here.place(at_node(node)), message)
            .found_by("tokens.md#the-search-for-tokens");
    check.said.say(diagnostic);
    Stop::Reported
}
