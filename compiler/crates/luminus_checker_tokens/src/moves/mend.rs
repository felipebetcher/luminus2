//! An access mended from the pieces of its cut where its shell is at the
//! address asked (`language/memory.md`, The mend), and so a token of
//! another former cut with a shell through its instance of `Shelled`:
//! the shell's family is the token it gives, and each piece of a cell is
//! a token of that family at its field.
//!
//! Which mend is taken is read, not tried (`language/memory.md`, The
//! mend): a field holds what the shell's content has where its cell does,
//! and, of a `tracked` field, where the token in scope is the one the
//! shell names or, of a type of one value, is of the type it had. Where
//! every field does, the first mend gives the shell's content; otherwise
//! the second gives the content asked, or the record of the fields as
//! they are, a `tracked` field holding the token in scope of its type at
//! the fields before it, which fixes the erased fields before it, as a
//! write through the field leaves. A content asked that is open in part,
//! as `.Initialized((items, after))` with `after` a binder its call
//! leaves out, chooses nothing, and the record is built at what it fixes:
//! the parameters of a some-type it packs (`language/memory.md`, The
//! mend: "The erased fields a mend leaves open are found from what the
//! statement asks of the record"). The rule reads the content the mend
//! states, so whichever is read is the one the rule takes
//! (`luminus_rules_typing`, `cut_and_mend.rs`, `mend_stands`).
//!
//! Time: O(the pieces of the cut) at each level of shells mended, each
//! piece found at its own address as a request is; the levels are the
//! nesting of the cell type as written. Space: the pieces found.

use crate::moves::{
    Asked, Found, Held, at_class, candidates, content_differs, forgotten, held_local, missing,
    no_room, read, role_head, token_walked, viewed_back,
};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::token_requests::Head;
use luminus_checker_asking::token_requests::{is_open, token_head};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_diagnostics::{Code, Message};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::{Local, Value};

/// What a mend at an address gives (`mended_at`).
pub(crate) enum Mended {
    /// The token mended.
    Token(Held),
    /// No shell of the former asked is at the address.
    NoShell,
    /// A shell is there, and a piece of a cell is in no token in scope.
    Uncovered,
}

/// The token of the former `former` at an address mended from the
/// pieces of its cut, where its shell is in scope, of a family of that
/// former: each piece is found at its own address, itself mended where
/// its own shell is there, and the content is the one asked, the shell's
/// where each piece holds what the shell's content has, or the record of
/// what the pieces hold, at what a content asked open in part fixes of
/// it (`language/memory.md`, The mend). `NoShell` where no such shell is
/// at the address, and `Uncovered` where a piece of a cell is in no token
/// in scope: the pieces placed do not cover what is asked.
// tidy(bounded): one level for each field of a record held in place in a cell, mended from the
// pieces of its cut: the nesting of the cell type as written
pub(crate) fn mended_at(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (asked, former): (Option<Value>, &Head),
    target: &luminus_checker_asking::addresses::Address,
) -> Stopping<Mended> {
    let Some(head) = role_head(&mut check.checker.members, Role::Shell) else {
        return Ok(Mended::NoShell);
    };
    let (live, _) = at_class(check, (&head, None), target.root)?;
    let mut shell = None;
    for held in live {
        let Some([of, at, content, part, _, _, family]) = check.typing().shell_parts(held.type_)?
        else {
            continue;
        };
        if !crate::search::relation::is_at(check, node, at, target)? {
            continue;
        }
        // The shell gives back a token of its family, of the former asked,
        // read where the mend stands: a family that is a part of a loop's
        // head is kept.
        let head = luminus_checker_asking::heads::where_it_stands(check, |check| {
            let token = crate::moves::mend::pieces::family_at(
                &mut check.asking(),
                node,
                family,
                [of, at, content, part],
            )?;
            token_head(&mut check.asking(), token)
        })?;
        if head.as_ref() == Some(former) {
            shell = Some(held);
            break;
        }
    }
    let Some(shell) = shell else {
        return Ok(Mended::NoShell);
    };
    // A content asked open in part is no content asked: it chooses
    // nothing, and the record is built at the value it asks.
    let (asked, asks) = match asked {
        Some(content) if is_open(&mut check.asking(), content)? => (
            None,
            luminus_checker_asking::heads::content_value(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                content,
            )?
            .flatten(),
        ),
        asked => (asked, None),
    };
    let Some([of, at, held_content, part, taken, kept, family]) =
        check.typing().shell_parts(shell.type_)?
    else {
        return Ok(Mended::NoShell);
    };
    let token_type = crate::moves::mend::pieces::family_at(
        &mut check.asking(),
        node,
        family,
        [of, at, held_content, part],
    )?;
    let whole = luminus_checker_asking::heads::is_whole(&mut check.asking(), token_type, part)?;
    // A content asked that packs other parameters than the shell's asks
    // each `tracked` field at another type than the one it had: the first
    // mend does not answer, and each such field is asked as a request is,
    // by conversion, then by decided equality, its cells asked empty
    // forgotten first (`language/memory.md`, The mend and Forgetting).
    let repacked = match (
        asks,
        luminus_checker_asking::heads::content_value(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            held_content,
        )?,
    ) {
        (Some(asks), Some(Some(before))) => crate::moves::mend::pieces::packs_other_parameters(
            &mut check.asking(),
            of,
            before,
            asks,
        )?,
        _ => false,
    };
    // The pieces of the cut of what the shell holds, each found.
    // A shell that keeps a constructor was started at it.
    let kept = luminus_checker_asking::heads::kept_constructor(&mut check.asking(), kept)?;
    let old = luminus_checker_asking::heads::cut_pieces(
        &mut check.asking(),
        of,
        held_content,
        kept,
        whole,
    )??;
    let named = named_tokens(&mut check.asking(), taken)?;
    // Each piece found, by the field it is of (`Piece::field`).
    let mut found: Vec<(u32, Held)> = Vec::with_capacity(old.len());
    let mut named = named.into_iter();
    let mut changed = Vec::new();
    // The `tracked` fields whose token the shell names is gone: each holds
    // the token in scope that answers its type in the record mended.
    let mut in_field: Vec<u32> = Vec::new();
    let mut same_content = true;
    // Whether a cell that held a value of the shell's content is empty
    // now: no record of the fields as they are is then whole.
    let mut emptied_since = false;
    // Whether every piece is an empty cell now: the whole is then
    // `.Uninitialized` (`language/memory.md`, A variant in a cell).
    let mut all_empty = true;
    for piece in &old {
        match *piece {
            luminus_rules::Piece::Cell { field, value, cell } => {
                let mut below = target.clone();
                below
                    .steps
                    .push(luminus_checker_asking::addresses::Step::Field(field));
                let Some(held) = piece_at(check, node, &below, (Some(family), former))? else {
                    return Ok(Mended::Uncovered);
                };
                let Some([_, _, content, _]) = check.typing().family_parts(family, held.type_)?
                else {
                    return Err(luminus_rules::Wrong::malformed().into());
                };
                let now = luminus_checker_asking::heads::content_value(
                    &mut check.asking(),
                    luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                    content,
                )?;
                all_empty &= matches!(now, Some(None));
                match (now, value) {
                    (Some(None), None) => {}
                    (Some(Some(now)), Some(was))
                        if check.asking().converts_where_it_stands(now, was)? => {}
                    (Some(Some(now)), _) => {
                        same_content = false;
                        // A cell of a some-type holds the field packed
                        // with what it mentions: the record takes its
                        // value.
                        let now = match cell {
                            luminus_rules::FieldCell::Mentions => {
                                let count = check.typing().cell_binder_types(of, field, &[])?.len();
                                check.typing().field_of(now, count as u32 - 1)?
                            }
                            luminus_rules::FieldCell::None | luminus_rules::FieldCell::Type(_) => {
                                now
                            }
                        };
                        changed.push((field.field(), now));
                    }
                    (Some(None), Some(_)) => {
                        same_content = false;
                        emptied_since = true;
                    }
                    _ => same_content = false,
                }
                found.push((field.field(), held));
            }
            luminus_rules::Piece::Token {
                field,
                type_,
                single,
                scaled,
                ..
            } => {
                all_empty = false;
                let type_ = crate::moves::mend::pieces::token_type(
                    &mut check.asking(),
                    node,
                    type_,
                    scaled,
                    part,
                )?;
                let token = if single {
                    token_of_type(check, type_)?
                } else {
                    match named.next().flatten() {
                        Some(Named::InHand(held)) => Some(held),
                        // A field's type names only the fields before it,
                        // so it is the one it had at the cut where each of
                        // those holds what the shell's content has; where
                        // one does not, the first mend is not taken, and
                        // the field is read at its type in the record
                        // mended (`token_in_field`).
                        Some(Named::Spent(local)) if !repacked && same_content => {
                            rebuilt(check, node, type_, local)?
                        }
                        Some(Named::Spent(_)) | None => None,
                    }
                };
                let token = token.filter(|_| !repacked);
                match token {
                    Some(token) => found.push((field, token)),
                    // No token holds what the shell's content has there:
                    // the one the shell names is gone, or none of a type
                    // of one value is of the type it had, as a write
                    // through the field leaves. The field holds another,
                    // and the record of the fields as they are is mended
                    // at part 1 (`language/memory.md`, The mend).
                    None => {
                        same_content = false;
                        in_field.push(field);
                    }
                }
            }
        }
    }
    // The fields the start of the shell gave a value with no name, each
    // where that value still stands (`luminus_checker`, `starts.rs`, `Logs::started`).
    let given: Vec<(u32, Local)> = check
        .checker
        .scope
        .started_in(shell.local)
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter(|&(_, local)| {
            check
                .checker
                .scope
                .standing_for(check.checker.scope.origin_of(local))
                .is_some_and(|(_, standing)| standing == local)
        })
        .collect();
    // The content: the one asked, or the shell's where nothing changed,
    // or the record of what the pieces hold.
    // A content asked that is no constructor of `Content` is the one the
    // cut opened (`address.rs`, `opened`): the shell's content, which the
    // token mended is cast to the content asked from, along the `same`
    // the opening left in scope.
    let asked = match asked {
        Some(content)
            if luminus_checker_asking::heads::content_value(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                content,
            )?
            .is_none() =>
        {
            None
        }
        asked => asked,
    };
    let content = match asked {
        Some(content) => content,
        None if same_content => held_content,
        None if all_empty && whole => {
            crate::moves::mend::pieces::content(&mut check.asking(), node, of, None)?
        }
        _ => {
            // The erased and `tracked` fields the start of the shell
            // gave, where their values are still in scope (`luminus_checker`, `starts.rs`).
            for &(field, local) in &given {
                if !changed.iter().any(|(at, _)| *at == field) {
                    changed.push((field, Value::local(local)));
                }
            }
            // The record is the constructor the shell was cut at applied
            // to the fields as they are; the shell's content is read, as
            // the value of a full content is, only for a field not given
            // (`language/memory.md`, The mend). The cut opened it, so it
            // is `.Initialized` of a value or `.Uninitialized`
            // (`language/tokens.md`, Cutting and mending).
            let constructor = match kept {
                Some(kept) => Some(kept),
                None => luminus_checker_asking::heads::content_constructor(
                    &mut check.asking(),
                    of,
                    held_content,
                )?,
            };
            let before = match crate::moves::mend::pieces::every_field_given(
                check.checker(),
                of,
                constructor,
                &changed,
            )? {
                true => None,
                false => luminus_checker_asking::heads::full_value(
                    &mut check.asking(),
                    node,
                    of,
                    held_content,
                )?,
            };
            let record = match emptied_since {
                true => None,
                false => crate::moves::mend::pieces::record_of(
                    check,
                    node,
                    of,
                    (before, asks, constructor),
                    (&changed, &in_field),
                )?,
            };
            let Some((record, tokens)) = record else {
                return Err(no_record(check.checker, node));
            };
            found.extend(tokens);
            // The fields fix the index they fix: where it does not convert
            // with the cell's, the equation is owed and the record is cast
            // along it, as any part that meets its type
            // (`language/memory.md`, An index). A cell of a some-type
            // holds the record packed at the parameters it was built at,
            // a value of the cell's type already, whatever they are.
            let record = match crate::moves::mend::pieces::fields(check.checker(), of)? {
                Some(_) => record,
                None => {
                    let typed = check.checker.rules.writing().written_typed(record)?;
                    let asked = check.typing().as_type(of)?;
                    let cast = crate::call::checked::checked(check, node, typed, asked)?;
                    check.typing().value(&cast)?
                }
            };
            crate::moves::mend::pieces::content(&mut check.asking(), node, of, Some(record))?
        }
    };
    if !check
        .asking()
        .converts_where_it_stands(content, held_content)?
        && !whole
    {
        return Err(check.checker.error_found_by(
            Code::AccessNotWhole,
            "memory.md",
            at_node(node),
            Message::new("a record held below part 1 is not changed: its mend asks part 1"),
        ));
    }
    // A variant is mended to the constructor its shell was cut at and no
    // other (`language/memory.md`, A variant in a cell).
    let constructor = match kept {
        Some(kept) => Some(kept),
        None => luminus_checker_asking::heads::content_constructor(
            &mut check.asking(),
            of,
            held_content,
        )?,
    };
    let asked_constructor =
        luminus_checker_asking::heads::content_constructor(&mut check.asking(), of, content)?;
    if let (Some(cut), Some(asked)) = (constructor, asked_constructor)
        && cut != asked
    {
        return Err(content_differs(
            check.checker,
            node,
            content,
            held_content,
            &shell,
        ));
    }
    // Each piece of the new content is answered by its field: the piece
    // found there, a cell asked empty that holds a value of class `free`
    // forgotten first, or, for a `tracked` field the cut gave no piece
    // for, as at a start, the token the start gave it (`luminus_checker`, `starts.rs`).
    let mended = crate::moves::mend::pieces::mend(check, node, &shell, content, |check, piece| {
        let field = piece.field();
        if let Some(at) = found.iter().position(|&(of, _)| of == field) {
            let (_, held) = found.swap_remove(at);
            return match piece {
                luminus_rules::Piece::Cell { value: None, .. } => {
                    emptied(check, node, held, family)
                }
                // A field the content asked holds a value, and its cell
                // holds none: the record is not whole
                // (`language/memory.md`, The mend).
                luminus_rules::Piece::Cell { value: Some(_), .. }
                    if holds_no_value(&mut check.asking(), &held, family)? =>
                {
                    Err(no_record(check.checker, node))
                }
                luminus_rules::Piece::Cell { .. } | luminus_rules::Piece::Token { .. } => Ok(held),
            };
        }
        match (piece, given.iter().find(|&&(of, _)| of == field)) {
            (luminus_rules::Piece::Token { .. }, Some(&(_, local))) => {
                held_local(&mut check.checker.rules, local)
            }
            // A field whose named token is gone holds the token in scope
            // of its type in the content asked, which, of a type whose
            // values differ, is that content's field.
            (
                luminus_rules::Piece::Token {
                    type_,
                    value,
                    single,
                    ..
                },
                None,
            ) if in_field.contains(&field) => {
                let Some(held) = token_in_field(check, node, type_)? else {
                    return Err(missing(&mut check.asking(), node, None, (None, None)));
                };
                let holds = held_value(&mut check.asking(), &held)?;
                match single || check.asking().converts_where_it_stands(holds, value)? {
                    true => Ok(held),
                    false => Err(missing(&mut check.asking(), node, None, (None, None))),
                }
            }
            _ => Err(missing(&mut check.asking(), node, None, (None, None))),
        }
    })?;
    Ok(Mended::Token(mended))
}

/// The token in scope that answers the type of a `tracked` field as a
/// request does: found by conversion, then by decided equality and cast
/// to the field's type, with its moves written in front of the
/// statement, or, where no candidate answers and the module may build
/// its type, built there and bound with no name, each `tracked` field a
/// request (`language/memory.md`, The mend; `language/tokens.md`,
/// Building). The one reader of it: for the token the shell names a use
/// spent (`rebuilt`), for the record of the fields as they are
/// (`pieces.rs`, `record_of`) and for a content asked. Where the scope
/// contradicts, the value the contradiction gives (`refuted_token`). None
/// where none answers. O(one search and a build).
// tidy(waits carried): answers now: a request in a field that defers is no token there; its
// solution could give one
pub(crate) fn token_in_field(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
) -> Stopping<Option<Held>> {
    match crate::search::find(check, node, type_, true)? {
        Found::Token(held) => Ok(Some(held)),
        Found::Built => built_in_front(check, node, type_).map(Some),
        Found::Refuted(at) => {
            crate::search::refuted_token(check, node, at.unwrap_or(type_)).map(Some)
        }
        Found::Fact(_) | Found::AtItsStatementEnd | Found::Missing(_) | Found::Deferred { .. } => {
            Ok(None)
        }
    }
}

/// LUS4005: a record asked whole, a field of it in the program holding
/// no value (`language/memory.md`, The mend).
// tidy(decides read_of_cell_not_full): a record mended whole where a field in the program holds no
// value: emptied since the cut, not given where the shell's content is `.Uninitialized`, or empty
// where the content asked holds a value in it
fn no_record(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error_found_by(
        Code::ReadOfCellNotFull,
        "memory.md",
        at_node(node),
        Message::new("a record is asked whole, and a field of it in the program holds no value"),
    )
}

/// The value of a token in hand: its local, read through its fields.
pub(crate) fn held_value(check: &mut Asking<'_, '_>, held: &Held) -> Stopping<Value> {
    let mut value = Value::local(held.local);
    for &step in &held.path {
        value = check.typing().field_of(value, step)?;
    }
    Ok(value)
}

/// Whether a token of `family` is of an empty cell, as it stands.
fn holds_no_value(check: &mut Asking<'_, '_>, held: &Held, family: Value) -> Stopping<bool> {
    let Some([_, _, content, _]) = check.typing().family_parts(family, held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    Ok(matches!(
        luminus_checker_asking::heads::content_value(
            check,
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            content
        )?,
        Some(None)
    ))
}

/// A token of `family` emptied where it holds a value: forgotten
/// (`moves.rs`, `forgotten`).
fn emptied(check: &mut Tokens<'_, '_>, node: Node, held: Held, family: Value) -> Stopping<Held> {
    let Some([_, _, content, _]) = check.typing().family_parts(family, held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    if matches!(
        luminus_checker_asking::heads::content_value(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            content
        )?,
        Some(None)
    ) {
        return Ok(held);
    }
    forgotten(check, node, held, true)
}

/// The token of `family`, of the former `former`, at an address, as it
/// stands: one there, or one mended from its pieces where its shell is
/// there; for an access, one taken back from a view too. The family is
/// none where the token is an access whose family is not at hand.
// tidy(bounded): one level for each field of a record held in place in a cell, mended from the
// pieces of its cut: the nesting of the cell type as written
pub(crate) fn piece_at(
    check: &mut Tokens<'_, '_>,
    node: Node,
    target: &luminus_checker_asking::addresses::Address,
    (family, former): (Option<Value>, &Head),
) -> Stopping<Option<Held>> {
    let (live, _) = at_class(check, (former, None), target.root)?;
    for held in live {
        let parts = match family {
            Some(family) => check.typing().family_parts(family, held.type_)?,
            None => check.typing().access_parts(held.type_)?,
        };
        let Some([_, at, ..]) = parts else {
            continue;
        };
        if crate::search::relation::is_at(check, node, at, target)? {
            return Ok(Some(held));
        }
    }
    if let Some(back) = viewed_back(check, node, target)? {
        return Ok(Some(back));
    }
    Ok(match mended_at(check, node, (None, former), target)? {
        Mended::Token(held) => Some(held),
        Mended::NoShell | Mended::Uncovered => None,
    })
}

/// The content a request fixes, where it fixes one.
pub(crate) fn asked_content(check: &mut Asking<'_, '_>, asked: &Asked) -> Stopping<Option<Value>> {
    match asked.roles.content {
        Some(position) if !is_open(check, asked.arguments[position])? => {
            Ok(Some(asked.arguments[position]))
        }
        _ => Ok(None),
    }
}

/// A token a shell names, as the path to here leaves it.
enum Named {
    /// In hand: a local no use spent, or a field of a local
    /// (`field_named`).
    InHand(Held),
    /// A local a use spent, or a part of it held once (`rebuilt`).
    Spent(Local),
}

/// The tokens a shell names in `taken`, in order, where each is one.
fn named_tokens(check: &mut Asking<'_, '_>, taken: Value) -> Stopping<Vec<Option<Named>>> {
    // Read where the mend stands: a list that is a part of a loop's head
    // is kept at its value at the entry, which names the tokens.
    let named = luminus_checker_asking::heads::where_it_stands(check, |check| {
        Ok(check.typing().named_pieces(taken)?)
    })?;
    let Some(named) = named else {
        return Ok(Vec::new());
    };
    let mut tokens = Vec::with_capacity(named.len());
    for (_, token) in named {
        let token = check.checker.rules.converting().read_through(token)?;
        tokens.push(match token.as_it_stands_or_fault()?.local() {
            Some(local) => Some(
                match luminus_checker_state::path_index::spent(check.checker, local, &[])? {
                    None => Named::InHand(held_local(&mut check.checker.rules, local)?),
                    Some(_) => Named::Spent(local),
                },
            ),
            None => field_named(check, token)?.map(Named::InHand),
        });
    }
    Ok(tokens)
}

/// The token in hand a shell names that is a field of a local, at any
/// depth, as the `allocation` of the kept part of a trade: the token no
/// use spent, of the type of the one named, whose value, its local read
/// through its fields, is that one. The type is asked first: conversion
/// takes two values as one where the type of the first has one value.
/// O(the tokens of the scope).
fn field_named(check: &mut Asking<'_, '_>, named: Value) -> Stopping<Option<Held>> {
    let Some(type_) = check.typing().type_of_value(named)? else {
        return Ok(None);
    };
    for (_, held) in luminus_checker_asking::unify::live_held(check)? {
        if held.path.is_empty() || !check.converts_where_it_stands(held.type_, type_)? {
            continue;
        }
        let holds = held_value(check, &held)?;
        if check.converts_where_it_stands(holds, named)? {
            return Ok(Some(held));
        }
    }
    Ok(None)
}

/// A token that converts with the one the shell names, where a use on
/// the path took a part of that one: a value of a tuple type, or of a
/// type of one constructor, converts with that constructor applied to its
/// projections (`language/theory.md`, Eta), and a token of a type of one
/// value with any other of its type, so one built from the fields of the
/// named token still in hand and the token a use gave back for the field
/// it took is the named token, and holds what the shell's content has
/// (`language/memory.md`, The mend). The token that answers the field
/// (`token_in_field`), all of it taken back where it does not convert
/// with the named token. None where none does. O(one search, a build,
/// and one comparison).
fn rebuilt(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    named: Local,
) -> Stopping<Option<Held>> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let Some(held) = token_in_field(check, node, type_)? else {
            return Ok(Tried::GivenUp(()));
        };
        let holds = held_value(&mut check.asking(), &held)?;
        Ok(
            match check
                .asking()
                .converts_where_it_stands(holds, Value::local(named))?
            {
                true => Tried::Kept(held),
                false => Tried::GivenUp(()),
            },
        )
    })?;
    Ok(match tried {
        Tried::Kept(held) => Some(held),
        Tried::GivenUp(()) => None,
    })
}

/// A value of `type_` built in front of the statement in work with every
/// entry left out (`called.rs`, `built`), bound with no name: the token
/// it is.
// tidy(decides write_in_front): the token of a `tracked` field the mend builds where no candidate
// answers, a statement in front with every entry left out, as a request is built
fn built_in_front(check: &mut Tokens<'_, '_>, node: Node, type_: Value) -> Stopping<Held> {
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Err(no_room(check.checker, node));
    };
    let made = crate::in_front::write_in_front(check, statement, (), |check, ()| {
        let began = check.checker.rules.counting().began();
        let asked = check.checker.rules.writing().written_typed(type_)?;
        let asked = check.typing().as_expected(&asked)?;
        let typed = luminus_rules::Typing::part_apart(check, |check| {
            luminus_rules::Typing::given_to_name(check, asked.type_(), |check| {
                crate::call::called::built(check, node, asked)?
                    .ok_or_else(|| luminus_rules::Wrong::malformed().into())
            })
            .map_err(Stop::from)
            .and_then(|typed| typed)
        })?;
        crate::in_front::bound_local(check, node, began, typed)
    })?;
    match made {
        Some(local) => held_local(&mut check.checker.rules, local),
        None => Err(no_room(check.checker, node)),
    }
}

/// A token in scope of a type all of whose values are one.
fn token_of_type(check: &mut Tokens<'_, '_>, type_: Value) -> Stopping<Option<Held>> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        return Ok(None);
    };
    let (live, _) = candidates(check, asked.key())?;
    for held in live {
        if check.asking().converts_where_it_stands(held.type_, type_)? {
            return Ok(Some(held));
        }
    }
    Ok(None)
}

pub mod pieces;
pub(crate) mod viewed;
