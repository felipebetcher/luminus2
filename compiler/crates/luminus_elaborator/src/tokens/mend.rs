//! An access mended from the pieces of its cut where its shell is at the
//! address asked (`language/memory.md`, The mend).
//!
//! Time: O(the pieces of the cut) at each level of shells mended, each
//! piece found at its own address as a request is; the levels are the
//! nesting of the cell type as written. Space: the pieces found.

use super::*;

/// The access at an address mended from the pieces of its cut, where its
/// shell is in scope: each piece is found at its own address, itself
/// mended where its own shell is there, and the content is the one asked,
/// the shell's where each piece holds what the shell's content has, or
/// the record of what the pieces hold (`language/memory.md`, The mend).
/// None where no shell is at the address.
pub(super) fn mended_at(
    check: &mut Elaborator<'_, '_>,
    node: Node,
    asked: Option<Value>,
    target: &crate::addresses::Address,
) -> Elab<Option<Held>> {
    let Some(head) = role_head(check, Role::Shell) else {
        return Ok(None);
    };
    let (live, _) = at_class(check, (&head, None), target.root)?;
    let mut shell = None;
    for held in live {
        let Some([_, at, ..]) = check.shell_parts(held.type_)? else {
            continue;
        };
        if crate::addresses::is_at(check, at, target)? {
            shell = Some(held);
            break;
        }
    }
    let Some(shell) = shell else {
        return Ok(None);
    };
    let Some([of, at, held_content, part, taken, _]) = check.shell_parts(shell.type_)? else {
        return Ok(None);
    };
    let access_type = memory_value(check, Role::Access, &[of, at, held_content, part])?
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    let whole = check.is_whole(access_type, part)?;
    // The pieces of the cut of what the shell holds, each found.
    let old = check.cut_pieces(of, held_content, whole)?;
    let named = named_tokens(check, taken)?;
    let mut found = Vec::with_capacity(old.len());
    let mut named = named.into_iter();
    let mut changed = Vec::new();
    let mut same_content = true;
    // Whether a cell that held a value of the shell's content is empty
    // now: no record of the fields as they are is then whole.
    let mut emptied_since = false;
    for piece in &old {
        match *piece {
            luminus_kernel::Piece::Cell { field, value, cell } => {
                let mut below = target.clone();
                below.steps.push(crate::addresses::Step::Field(field));
                let Some(held) = piece_at(check, node, &below)? else {
                    return Err(missing(check, node, None, None));
                };
                let Some([_, _, content, _]) = check.access_parts(held.type_)? else {
                    return Err(luminus_kernel::Wrong::Malformed.into());
                };
                let now = check.content_value(content)?;
                match (now, value) {
                    (Some(None), None) => {}
                    (Some(Some(now)), Some(was)) if check.converts_as_it_stands(now, was)? => {}
                    (Some(Some(now)), _) => {
                        same_content = false;
                        // A cell of a some-type holds the field packed
                        // with what it mentions: the record takes its
                        // value.
                        let now = match cell {
                            luminus_kernel::FieldCell::Mentions => {
                                let count = check.cell_binder_types(of, field, &[])?.len();
                                check.field_of(now, count as u32 - 1)?
                            }
                            _ => now,
                        };
                        changed.push((field, now));
                    }
                    (Some(None), Some(_)) => {
                        same_content = false;
                        emptied_since = true;
                    }
                    _ => same_content = false,
                }
                found.push(held);
            }
            luminus_kernel::Piece::Token {
                type_,
                single,
                scaled,
                ..
            } => {
                let type_ = crate::pieces::token_type(check, type_, scaled, part)?;
                let token = if single {
                    token_of_type(check, type_)?
                } else {
                    named.next().flatten()
                };
                let Some(token) = token else {
                    return Err(missing(check, node, None, None));
                };
                found.push(token);
            }
        }
    }
    // The content: the one asked, or the shell's where nothing changed,
    // or the record of what the pieces hold.
    let content = match asked {
        Some(content) => content,
        None if same_content => held_content,
        _ => {
            let before = check.content_value(held_content)?.flatten();
            let record = match emptied_since {
                true => None,
                false => crate::pieces::record_of(check, node, of, before, &changed)?,
            };
            let Some(record) = record else {
                return Err(check.elaboration.error_found_by(
                    Code::ReadOfCellNotFull,
                    "memory.md",
                    at_node(node),
                    Message::new(
                        "a record is asked whole, and a field of it in the program holds no value",
                    ),
                ));
            };
            crate::pieces::content(check, of, Some(record))?
        }
    };
    if !check.converts_as_it_stands(content, held_content)? && !whole {
        return Err(check.elaboration.error_found_by(
            Code::AccessNotWhole,
            "memory.md",
            at_node(node),
            Message::new("a record held below part 1 is not changed: its mend asks part 1"),
        ));
    }
    // A piece asked empty that holds a value of class `free` is
    // forgotten first.
    let new = check.cut_pieces(of, content, whole)?;
    let mut pieces = Vec::with_capacity(found.len());
    for (piece, held) in new.into_iter().zip(found) {
        let held = match piece {
            luminus_kernel::Piece::Cell { value: None, .. } => emptied(check, node, held)?,
            _ => held,
        };
        pieces.push(held);
    }
    Ok(Some(crate::pieces::mend(
        check, node, &shell, content, pieces,
    )?))
}

/// An access emptied where it holds a value: forgotten where the value is
/// of class `free`, and LUS4006 where it is used once.
pub(super) fn emptied(check: &mut Elaborator<'_, '_>, node: Node, held: Held) -> Elab<Held> {
    let Some([of, at, content, _]) = check.access_parts(held.type_)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    if matches!(check.content_value(content)?, Some(None)) {
        return Ok(held);
    }
    let class = check.class_of(of)?;
    if class.in_program != luminus_kernel::Answer::Yes
        || class.used_once != luminus_kernel::Answer::No
    {
        return Err(check.elaboration.error_found_by(
            Code::CellCannotDie,
            "memory.md",
            at_node(node),
            Message::new(
                "an empty cell is asked, and the cell holds a value used once: move it out first",
            ),
        ));
    }
    let at = value_operand(check, node, at)?;
    let access = token_operand(check, node, &held)?;
    let made = moved(
        check,
        node,
        Role::Forget,
        vec![("at", at), ("access", access)],
        1,
    )?;
    held_local(check, made[0])
}

/// The token at an address, as it stands: an access there, or one mended
/// from its pieces where its shell is there.
pub(super) fn piece_at(
    check: &mut Elaborator<'_, '_>,
    node: Node,
    target: &crate::addresses::Address,
) -> Elab<Option<Held>> {
    let Some(head) = role_head(check, Role::Access) else {
        return Ok(None);
    };
    let (live, _) = at_class(check, (&head, None), target.root)?;
    for held in live {
        let Some([_, at, ..]) = check.access_parts(held.type_)? else {
            continue;
        };
        if crate::addresses::is_at(check, at, target)? {
            return Ok(Some(held));
        }
    }
    mended_at(check, node, None, target)
}

/// The content a request fixes, where it fixes one.
pub(super) fn asked_content(check: &mut Elaborator<'_, '_>, asked: &Asked) -> Elab<Option<Value>> {
    match asked.roles.content {
        Some(position) if !is_open(check, asked.arguments[position])? => {
            Ok(Some(asked.arguments[position]))
        }
        _ => Ok(None),
    }
}

/// The tokens a shell names in `taken`, in order, each a local no use on
/// the path to here spent, where it is one.
pub(super) fn named_tokens(
    check: &mut Elaborator<'_, '_>,
    taken: Value,
) -> Elab<Vec<Option<Held>>> {
    let Some(named) = check.named_pieces(taken)? else {
        return Ok(Vec::new());
    };
    let mut tokens = Vec::with_capacity(named.len());
    for (_, token) in named {
        tokens.push(match check.read_through(token)? {
            Value::Local(local) if crate::tokens::index::spent(check, local, &[]).is_none() => {
                Some(held_local(check, local)?)
            }
            _ => None,
        });
    }
    Ok(tokens)
}

/// A token in scope of a type all of whose values are one.
pub(super) fn token_of_type(check: &mut Elaborator<'_, '_>, type_: Value) -> Elab<Option<Held>> {
    let Some(asked) = read(check, type_)? else {
        return Ok(None);
    };
    let (live, _) = candidates(check, asked.key())?;
    for held in live {
        if check.converts_as_it_stands(held.type_, type_)? {
            return Ok(Some(held));
        }
    }
    Ok(None)
}
