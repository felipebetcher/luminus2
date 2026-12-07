//! The two moves of a view as the search writes them
//! (`language/memory.md`, Views; `luminus_rules_typing`, `views.rs`): an
//! access to a cell of a some-type taken at a view of its address, and
//! back. Each is a statement in front of the one in work, as a cut is
//! (`pieces.rs`): the rule takes the token and gives the access
//! of the type stated, which is written here and which the rule checks.
//!
//! Into the view, by a request at the view of a cell whose access is in
//! scope (`address.rs`, `cut_down`): an empty cell at any values, a full
//! one only at the values its content packs, which the search reads
//! before it writes the move. A view is valid while an access states it:
//! once the cell holds a value packed at other values, a use of the
//! viewed address finds no access (LUS4018), and so does one where the
//! access to the cell was cut. Back from the view, the access at the
//! some-type holds the values packed with the value, or is empty: a
//! request at a cell of a some-type, and a mend that asks one, take a
//! token at a view of it back (`viewed_back`).
//!
//! Time: O(the binders of the some-type) a move, and O(the accesses of
//! the class of the address) to find the token back.

use crate::moves::mend::{Held, at_class, held_local, no_room, role_head, token_walked};
use crate::moves::piece_at;
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Stopping;
use luminus_checker_unification::addresses::{Address, Step};
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ViewedPart;
use luminus_rules::{Fresh, Value};

/// An access to a cell of a some-type taken at the view `view` of its
/// address: an empty cell at any values, a full one only at the values
/// its content packs. None where the access is neither.
pub(crate) fn into_view(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
    view: Value,
) -> Stopping<Option<Held>> {
    let Some([some, _, content, part]) = check.typing().access_parts(held.type_)? else {
        return Ok(None);
    };
    let Some((_, values)) = check.typing().view_of(view)? else {
        return Ok(None);
    };
    let value_type = check.typing().view_binder(some, &values)?;
    let viewed = match luminus_checker_unification::heads::content_value(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::WhereTheStepStands,
        content,
    )? {
        Some(None) => {
            crate::moves::mend::pieces::content(&mut check.asking(), node, value_type, None)?
        }
        Some(Some(packed)) => {
            for (position, &given) in values.iter().enumerate() {
                let field = check.typing().field_of(packed, position as u32)?;
                if !check.asking().converts_where_it_stands(field, given)? {
                    return Ok(None);
                }
            }
            let value = check.typing().field_of(packed, values.len() as u32)?;
            crate::moves::mend::pieces::content(&mut check.asking(), node, value_type, Some(value))?
        }
        _ => return Ok(None),
    };
    // The token at the view is an access.
    let access = check.checker.members.proved(Role::Access, Role::Access)?;
    let stated = luminus_checker_unification::library::applied(
        &mut check.asking(),
        access,
        &[value_type, view, viewed, part],
    )?;
    moved(check, node, held, stated, true).map(Some)
}

/// The access at the cell of a some-type `target` taken back from a
/// token at a view of it, where one is in scope: its content the values
/// of the view packed with the value, or empty. None where none is.
pub(crate) fn viewed_back(
    check: &mut Tokens<'_, '_>,
    node: Node,
    target: &Address,
) -> Stopping<Option<Held>> {
    // The addresses of the accesses and of the shells in scope at a view
    // of the target: an access there, or one mended there from its
    // pieces, is taken back.
    let mut views = Vec::new();
    for role in [Role::Access, Role::Shell] {
        let Some(head) = role_head(&mut check.checker.members, role) else {
            continue;
        };
        let (live, _) = at_class(check, (&head, None), target.root)?;
        for held in live {
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "the search names no role but those `TOKEN_ROLES` lists (`luminus_tidy`, `roles.rs`): every other role is read by its shell"
            )]
            let at = match role {
                Role::Access => check
                    .typing()
                    .access_parts(held.type_)?
                    .map(|[_, at, ..]| at),
                _ => check
                    .typing()
                    .shell_parts(held.type_)?
                    .map(|[_, at, ..]| at),
            };
            let Some(at) = at else {
                continue;
            };
            let mut read = luminus_checker_unification::addresses::read(&mut check.asking(), at)?;
            if !matches!(read.steps.pop(), Some(Step::View(_))) {
                continue;
            }
            if matches!(
                crate::search::relation::relation(check, node, target, &read)?,
                crate::search::relation::Relation::Same
            ) {
                views.push(at);
            }
        }
    }
    let Some(access) = role_head(&mut check.checker.members, Role::Access) else {
        return Ok(None);
    };
    for at in views {
        let read = luminus_checker_unification::addresses::read(&mut check.asking(), at)?;
        let Some(held) = piece_at(check, node, &read, (None, &access))? else {
            continue;
        };
        let Some([_, _, content, part]) = check.typing().access_parts(held.type_)? else {
            continue;
        };
        let Some((of, values)) = check.typing().view_of(at)? else {
            continue;
        };
        let Some(pointer) = check.typing().type_of_value(of)? else {
            continue;
        };
        let Some(some) = check.typing().pointed(pointer)? else {
            continue;
        };
        let back = match luminus_checker_unification::heads::content_value(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::WhereTheStepStands,
            content,
        )? {
            Some(None) => {
                crate::moves::mend::pieces::content(&mut check.asking(), node, some, None)?
            }
            Some(Some(value)) => {
                let mut fields = values;
                fields.push(value);
                let packed = luminus_checker_unification::unify::tuple_at(
                    &mut check.asking(),
                    some,
                    &fields,
                )?;
                crate::moves::mend::pieces::content(&mut check.asking(), node, some, Some(packed))?
            }
            None => continue,
        };
        // The token taken back is an access.
        let access = check.checker.members.proved(Role::Access, Role::Access)?;
        let stated = luminus_checker_unification::library::applied(
            &mut check.asking(),
            access,
            &[some, of, back, part],
        )?;
        return moved(check, node, &held, stated, false).map(Some);
    }
    Ok(None)
}

/// The move of a view, `into` it or back, of the token `held`, giving
/// the access `stated`, written in front of the statement in work.
// tidy(decides write_in_front): a move of a view, into it or back, a move of the search written in
// front as any move is
fn moved(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
    stated: Value,
    into: bool,
) -> Stopping<Held> {
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Err(no_room(check.checker, node));
    };
    let token = token_walked(check, held)?;
    let made = crate::in_front::write_in_front(check, statement, token, |check, token| {
        let began = check.checker.rules.counting().began();
        let mut token = Some(token);
        let step = check.typing().viewed(Fresh::NEW, into);
        let moved =
            luminus_checker_unification::parts::driven(check, step, |check, part, _| match part {
                ViewedPart::Type => Ok(check.checker.rules.writing().written_typed(stated)?),
                ViewedPart::Token => Ok(token.take().ok_or(luminus_rules::Wrong::malformed())?),
            })?;
        crate::in_front::opened(check, node, began, moved, 1)
    })?;
    match made.as_deref() {
        Some(&[local]) => held_local(&mut check.checker.rules, local),
        _ => Err(no_room(check.checker, node)),
    }
}
