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

use luminus_abstract_syntax::Node;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::view::Tokens;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_diagnostics::{Diagnostic, Value as Named};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::{Fresh, TagBytes, TagPart, Typed, Value};

use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_unification::token_requests::Held;
use luminus_names::names::{At, Place};

/// The scrutinee of a `match` on the address `typed`, of a `Pointer(T)`
/// with `T` a `type`: the value in the cell read for its tag, and that
/// value; none where `typed` is no such address.
// tidy(decides read_of_cell_not_full): a cell written `.Uninitialized`, its tag read
pub(super) fn in_cell(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    node: Node,
    typed: &Typed<luminus_rules::terms::Inferable>,
) -> Stopping<Option<(Typed, Value)>> {
    let Some(of) = check.typing().pointed(typed.type_())? else {
        return Ok(None);
    };
    if !check.typing().has_constructors(of)? {
        return Ok(None);
    }
    let address = check.typing().value(typed)?;
    let Some((held, content)) = token_at(&mut check.tokens(), node, address)? else {
        return Err(check.checker.error_found_by(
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
    if check.typing().shell_parts(held.type_)?.is_some() {
        match luminus_rules::tag_bytes(&mut check.checker.rules.converting(), of)? {
            TagBytes::Outside => {}
            TagBytes::Niche => return Err(in_niche(&mut check.asking(), node, of)?),
            TagBytes::Unknown => {
                return Err(check.checker.error_found_by(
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
    let Some(value) =
        luminus_checker_unification::heads::full_value(&mut check.asking(), node, of, content)?
    else {
        return Err(check.checker.error_found_by(
            Code::ReadOfCellNotFull,
            "memory.md",
            at_node(node),
            Message::new("the cell holds no value here: a `match` on its address reads a value"),
        ));
    };
    // A part of its own, which the rows place where the split takes it.
    let tag = luminus_rules::Typing::part_apart(check, |check| {
        let step = check.typing().tag(Fresh::NEW);
        luminus_checker_unification::parts::driven(check, step, |check, part, _| match part {
            TagPart::Type => Ok(check.checker.rules.writing().written_typed(of)?),
            TagPart::Token => luminus_checker_tokens::moves::written(&mut check.tokens(), &held),
            TagPart::Value => Ok(check.checker.rules.writing().written_typed(value)?),
        })
    })?;
    Ok(Some((tag, value)))
}

/// The token a tag at `address` is read through, with its content: the
/// access there, or else the shell of a cut there; none where neither is
/// in scope unspent.
fn token_at(
    check: &mut Tokens<'_, '_>,
    node: Node,
    address: Value,
) -> Stopping<Option<(Held, Value)>> {
    let (live, _) =
        luminus_checker_tokens::search::address::at_address(check, node, address, false)?;
    let mut shell = None;
    for held in live {
        let (content, is_access) = match (
            check.typing().access_parts(held.type_)?,
            check.typing().shell_parts(held.type_)?,
        ) {
            (Some([_, _, content, _]), _) => (content, true),
            // A shell of another family than the access's keeps no tag
            // the model knows of (`model/README.md`).
            (None, Some([_, _, content, .., family]))
                if check.typing().shell_of_access(family)? =>
            {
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
fn in_niche(check: &mut Asking<'_, '_>, node: Node, of: Value) -> Stopping<Stop> {
    let weak = check.checker.rules.converting().weak_head(of)?;
    let (block, member) = match luminus_checker_unification::shapes::called(
        check,
        luminus_checker_unification::shapes::Stands::AsItStands,
        weak,
    )? {
        Some((mentioned, _)) => (mentioned.block.cloned(), mentioned.member),
        None => return Err(luminus_rules::Wrong::malformed().into()),
    };
    let written = luminus_checker_report::printer::printed(check.checker, weak);
    // The statement of the type in this file, and how many constructors
    // it has.
    let here = match &block {
        None => check
            .checker
            .members
            .own()
            .values()
            .find(|own| own.member == Some(member))
            .map(|own| {
                (
                    own.statement,
                    check
                        .checker
                        .members
                        .own_types()
                        .get(&member)
                        .map_or(0, Vec::len),
                )
            }),
        Some(block)
            if check
                .checker
                .members
                .names()
                .holds(std::sync::Arc::as_ptr(block) as usize) =>
        {
            check
                .checker
                .members
                .names()
                .statement_of(block, member)
                .map(|statement| {
                    let count = check
                        .checker
                        .members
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
    let place = check.checker.here.place(at_node(node));
    let mut diagnostic = Diagnostic::new(Code::NoAccessHere, place, message).found_by("memory.md");
    if let Some((statement, count)) = here
        && let Some(&written_in) = check.checker.here.statements().get(statement as usize)
    {
        let last = count.saturating_sub(1) as u64;
        let width = match last {
            0..=0xff => "u8",
            0x100..=0xffff => "u16",
            0x1_0000..=0xffff_ffff => "u32",
            _ => "u64",
        };
        let root = written_in.root();
        let at = Place::new(statement, At::First(root));
        diagnostic = diagnostic.with_edit(
            at,
            format!(
                "#[tag({width})]\n{}",
                luminus_checker_report::written::first(written_in, root)
            ),
        );
    }
    check.checker.said.say(diagnostic);
    Ok(Stop::Reported)
}
