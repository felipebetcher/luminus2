//! A `match` on an address (`language/syntax.md`, A `match` on an
//! address): the scrutinee is the value in the cell, read for its tag
//! through a token at the cell and taken apart where it lies.
//!
//! The token is the access at the address, at any part, or, with none,
//! the shell of a cut there (`language/memory.md`, A variant in a cell);
//! a token no use on the path spent. Its content is `.Initialized(v)`, and
//! the scrutinee is the rules' `Primitive::Tag` of the token and `v`,
//! whose value is `v`: each branch refines `v`, and with it the token's
//! type, so the access states `.C(fields)` there and `p.f` names a field
//! of `.C` (`cells.rs`, `field`). The rules check that the token looks
//! at the cell holding `v` and, for a shell, that no field covers the
//! tag (`luminus_rules`, `tags.rs`).
//!
//! Time: O(the tokens of the class of the address), each compared once
//! (`tokens::at_address`).

use luminus_diagnostics::{Code, Message};
use luminus_diagnostics::{Diagnostic, Value as Named};
use luminus_rules::{Fresh, Shape, TagBytes, TagPart, Typed, Value};
use luminus_syntax::Node;
use luminus_syntax::Token;

use crate::layer::Walking;
use luminus_checker_asking::token_requests::Held;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_names::names::{At, Place};

/// The scrutinee of a `match` on the address `typed`, of a `Pointer(T)`
/// with `T` a `type`: the value in the cell read for its tag, and that
/// value; none where `typed` is no such address.
pub(crate) fn in_cell(
    check: &mut Walking<'_>,
    node: Node,
    typed: &Typed,
) -> Stopping<Option<(Typed, Value)>> {
    let Some(of) = check.pointed(typed.type_())? else {
        return Ok(None);
    };
    if !check.has_constructors(of)? {
        return Ok(None);
    }
    let address = check.value(typed)?;
    let Some((held, content)) = token_at(check, node, address)? else {
        return Err(check.state.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(node),
            Message::new(
                "a `match` on an address reads the tag through the access to the cell, or the shell of its cut, and none is in scope",
            ),
        ));
    };
    // Through a shell, the tag is read where no field covers it: not at
    // the niche shape, whose tag is in the bytes of a field the cut gave
    // away, nor where the layout is not known (`language/memory.md`, A
    // variant in a cell).
    if check.shell_parts(held.type_)?.is_some() {
        match check.tag_bytes(of)? {
            TagBytes::Outside => {}
            TagBytes::Niche => return Err(in_niche(check, node, of)?),
            TagBytes::Unknown => {
                return Err(check.state.error_found_by(
                    Code::NoAccessHere,
                    "memory.md",
                    at_node(node),
                    Message::new(
                        "the access to the cell is cut, and the layout of its type is not known here: with no access, the tag is read through the shell only where the layout keeps it where no field is",
                    ),
                ));
            }
        }
    }
    let Some(Some(value)) = luminus_checker_asking::heads::content_value(
        check,
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        content,
    )?
    else {
        return Err(check.state.error_found_by(
            Code::ReadOfCellNotFull,
            "memory.md",
            at_node(node),
            Message::new("the cell holds no value here: a `match` on its address reads a value"),
        ));
    };
    // No branch could say which constructor the cell holds of a value
    // that is not a name, a path or a constructor.
    let weak = check.weak_head(value)?;
    if !matches!(
        check.shape(weak)?.0,
        Shape::Local(_) | Shape::Neutral(_) | Shape::Rigid(..)
    ) {
        return Err(check.state.error_found_by(
            Code::MatchOnTypeWithoutConstructors,
            "syntax.md#match",
            at_node(node),
            Message::new("the cell holds a value no branch can name"),
        ));
    }
    // A part of its own, which the rows place where the split takes it.
    let tag = luminus_rules::Typing::part_apart(check, |check| {
        let step = check.tag(Fresh::NEW);
        luminus_checker_asking::parts::driven(check, step, |check, part, _| match part {
            TagPart::Type => Ok(check.written_typed(of)?),
            TagPart::Token => luminus_checker_tokens::moves::written(check, &held),
            TagPart::Value => Ok(check.written_typed(value)?),
        })
    })?;
    Ok(Some((tag, value)))
}

/// The token a tag at `address` is read through, with its content: the
/// access there, or else the shell of a cut there; none where neither is
/// in scope unspent.
fn token_at(
    check: &mut Walking<'_>,
    node: Node,
    address: Value,
) -> Stopping<Option<(Held, Value)>> {
    let (live, _) = luminus_checker_tokens::address::at_address(check, node, address, false)?;
    let mut shell = None;
    for held in live {
        let (content, is_access) = match (
            check.access_parts(held.type_)?,
            check.shell_parts(held.type_)?,
        ) {
            (Some([_, _, content, _]), _) => (content, true),
            // A shell of another family than the access's keeps no tag
            // the model knows of (`model/README.md`).
            (None, Some([_, _, content, .., family])) if check.shell_of_access(family)? => {
                (content, false)
            }
            (None, _) => continue,
        };
        if is_access {
            return Ok(Some((held, content)));
        }
        shell.get_or_insert((held, content));
    }
    Ok(shell)
}

/// LUS4018 where the tag of a cut cell is in the niche of a field: its
/// fix writes `#[tag(W)]` in front of the statement of the type, `W` the
/// narrowest of `u8`, `u16`, `u32` and `u64` that holds the number of its
/// last constructor (`language/memory.md`, A variant in a cell). A fix
/// writes only in the file of the error, since a place of the checker
/// is a statement of its file: where the type is of another module, or
/// is a `type` that nothing binds, the message names the type and where
/// it is, and there is no edit. O(the names of the file) to find the
/// statement.
fn in_niche(check: &mut Walking<'_>, node: Node, of: Value) -> Stopping<Stop> {
    let weak = check.weak_head(of)?;
    let (block, member) = match luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        weak,
    )? {
        Some((mentioned, _)) => (mentioned.block.cloned(), mentioned.member),
        None => return Err(luminus_rules::Wrong::Malformed.into()),
    };
    let written = luminus_checker_report::printer::printed(check, weak);
    let run = &check.below.state;
    // The statement of the type in this file, and how many constructors
    // it has.
    let here = match &block {
        None => run
            .own()
            .values()
            .find(|own| own.member == Some(member))
            .map(|own| {
                (
                    own.statement,
                    run.own_types().get(&member).map_or(0, Vec::len),
                )
            }),
        Some(block) if run.names().holds(std::sync::Arc::as_ptr(block) as usize) => {
            run.names().statement_of(block, member).map(|statement| {
                let count = run
                    .names()
                    .constructors_of(block, member)
                    .map_or(0, <[_]>::len);
                (statement, count)
            })
        }
        Some(_) => None,
    };
    let message = Message::new(
        "the access to the cell is cut, and the layout of {type} keeps the tag in the bytes of a field: with no access, the tag is read through the shell only where no field covers it, as `#[tag(u8)]` before the statement of {type} keeps it",
    )
    .with("type", Named::Text(written));
    let place = run.place(at_node(node));
    let mut diagnostic = Diagnostic::new(Code::NoAccessHere, place, message).found_by("memory.md");
    if let Some((statement, count)) = here
        && let Some(&written_in) = check.statements.get(statement as usize)
    {
        let last = count.saturating_sub(1) as u64;
        let width = match last {
            0..=0xff => "u8",
            0x100..=0xffff => "u16",
            0x1_0000..=0xffff_ffff => "u32",
            _ => "u64",
        };
        let first = Token::from_index(0);
        let at = Place {
            statement,
            at: At::Token(first),
        };
        diagnostic = diagnostic.with_edit(
            at,
            format!("#[tag({width})]\n{}", written_in.token_text(first)),
        );
    }
    check.state.say(diagnostic);
    Ok(Stop::Reported)
}
