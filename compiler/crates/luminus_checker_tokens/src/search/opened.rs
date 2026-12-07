//! What a request opens to reach a token held inside another: an access
//! cut open, a token hidden in a field, and whether a type is buildable.
//!
//! Time: O(the scope and the fields of the formers met), each former met
//! once.

use crate::call::role_head;
use crate::search::request::candidates;
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Reading as _;
use luminus_checker_state::checker::Stopping;
use luminus_checker_unification::token_requests::Head;
use luminus_checker_unification::token_requests::token_head;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::Local;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::Value;

/// Cuts an access in scope whose content holds, in a field at any depth,
/// a token of the former `head`: whether one was cut.
pub(crate) fn opened_content(
    check: &mut Tokens<'_, '_>,
    node: Node,
    head: &Head,
) -> Stopping<bool> {
    let Some(access) = role_head(&mut check.checker.members, Role::Access) else {
        return Ok(false);
    };
    let (live, _) = candidates(check, (&access, None))?;
    for held in live {
        let Some([of, _, content, part]) = check.typing().access_parts(held.type_)? else {
            continue;
        };
        // Only a cell whose record has a field that reaches the token is
        // cut, so only its content is read, here (`heads::content_value`).
        if !reaches(check, of, head, &mut Vec::new())?
            || !matches!(
                luminus_checker_unification::heads::content_value(
                    &mut check.asking(),
                    luminus_checker_unification::shapes::Stands::WhereTheStepStands,
                    content
                )?,
                Some(Some(_))
            )
        {
            continue;
        }
        let whole =
            luminus_checker_unification::heads::is_whole(&mut check.asking(), held.type_, part)?;
        let Some(pieces) = luminus_checker_unification::heads::cut_pieces(
            &mut check.asking(),
            of,
            content,
            None,
            whole,
        )?
        .refused_as_none()?
        else {
            continue;
        };
        let mut holds = false;
        // A token of the former in a field, at any depth of the fields
        // the search reaches (`reaches`): what comes out of the cut is a
        // candidate by its path, or an access to the cell of a field,
        // cut in turn (`find_among`, one cut at a time).
        for piece in pieces {
            let type_ = match piece {
                luminus_rules::Piece::Token { type_, .. } => Some(type_),
                luminus_rules::Piece::Cell {
                    value: Some(value), ..
                } => check.typing().type_of_value(value)?,
                luminus_rules::Piece::Cell { value: None, .. } => None,
            };
            if let Some(type_) = type_
                && reaches(check, type_, head, &mut Vec::new())?
            {
                holds = true;
            }
        }
        if holds {
            crate::moves::mend::pieces::cut(check, node, &held)?;
            return Ok(true);
        }
    }
    Ok(false)
}

/// Takes apart, in front, the innermost `tracked` value in scope whose
/// type has several constructors and leaves one by its indices, visible
/// here, a field of which has a token of the former `head`
/// (`language/tokens.md`, Opening): whether one was. A value of one
/// constructor needs none, since its fields are read through it. O(the
/// tokens live in scope, and the fields of the constructor of each).
pub(crate) fn opened_alone(check: &mut Tokens<'_, '_>, node: Node, head: &Head) -> Stopping<bool> {
    for (_, local) in luminus_checker_unification::unify::live_tokens(&mut check.asking())?
        .into_iter()
        .rev()
    {
        let weak = check.checker.rules.local_type(local);
        let weak = check.checker.rules.converting().weak_head(weak)?;
        if luminus_checker_report::printer::field_signs(check.checker, weak)?.is_some()
            || luminus_checker_unification::unify::private_constructor(&mut check.asking(), weak)?
        {
            continue;
        }
        let Some(constructor) = crate::in_front::alone(check, weak)? else {
            continue;
        };
        let Some(mut telescope) = check.typing().fields_at(weak, constructor)? else {
            continue;
        };
        let mut holds = false;
        while !holds && telescope.given() < telescope.count() {
            let field = check.checker.rules.converting().parameter(&telescope)?;
            holds = reaches(check, field, head, &mut Vec::new())?;
            check.checker.rules.converting().bind(&mut telescope)?;
        }
        if holds && crate::in_front::taken_apart(check, node, local, constructor)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a local in scope is a value whose type leaves one
/// constructor, not visible here, a field of which reaches a token of the
/// former `head`: a value that holds tokens, which only its module opens.
/// Asked only where a request failed. O(the scope and the fields of the
/// formers met).
pub(crate) fn held_where_hidden(check: &mut Tokens<'_, '_>, head: &Head) -> Stopping<bool> {
    let locals: Vec<Local> = check
        .checker
        .scope
        .entries()
        .iter()
        .map(|entry| entry.local)
        .collect();
    for local in locals {
        let weak = check.checker.rules.local_type(local);
        let weak = check.checker.rules.converting().weak_head(weak)?;
        if !luminus_checker_unification::unify::private_constructor(&mut check.asking(), weak)? {
            continue;
        }
        let Some(constructor) = crate::in_front::alone(check, weak)? else {
            continue;
        };
        let Some(mut telescope) = check.typing().fields_at(weak, constructor)? else {
            continue;
        };
        while telescope.given() < telescope.count() {
            let field = check.checker.rules.converting().parameter(&telescope)?;
            if reaches(check, field, head, &mut Vec::new())? {
                return Ok(true);
            }
            check.checker.rules.converting().bind(&mut telescope)?;
        }
    }
    Ok(false)
}

/// Whether a value of a type holds a token of the former `head` at any
/// depth of fields the search reaches (`language/tokens.md`, Opening):
/// it is one, or it is a record or tuple, or a `tracked` value whose type
/// leaves one constructor visible here, a field of which reaches one. One
/// walk down the fields, each former met once on the way (`seen`), so a
/// token is opened at any depth one level at a time. O(the fields of the
/// formers met).
fn reaches(
    check: &mut Tokens<'_, '_>,
    type_: Value,
    head: &Head,
    seen: &mut Vec<Head>,
) -> Stopping<bool> {
    let Some(former) = token_head(&mut check.asking(), type_)? else {
        return Ok(false);
    };
    if &former == head {
        return Ok(true);
    }
    if seen.contains(&former) {
        return Ok(false);
    }
    seen.push(former);
    let weak = check.checker.rules.converting().weak_head(type_)?;
    if luminus_checker_unification::unify::private_constructor(&mut check.asking(), weak)? {
        return Ok(false);
    }
    let telescope = match luminus_checker_report::printer::field_signs(check.checker, weak)? {
        Some((fields, _)) => fields.telescope,
        None => match crate::in_front::alone(check, weak)? {
            Some(constructor) => check.typing().fields_at(weak, constructor)?,
            None => None,
        },
    };
    let Some(mut telescope) = telescope else {
        return Ok(false);
    };
    while telescope.given() < telescope.count() {
        let field = check.checker.rules.converting().parameter(&telescope)?;
        if check.nested(|check| reaches(check, field, head, seen))? {
            return Ok(true);
        }
        check.checker.rules.converting().bind(&mut telescope)?;
    }
    Ok(false)
}

/// Whether a value of a type is built where no token answers: a tuple
/// type, or a `type` that its indices leave one constructor of that can
/// be built (`Check::alone`), which the module may write.
pub(crate) fn buildable(check: &mut Tokens<'_, '_>, type_: Value) -> Stopping<bool> {
    if luminus_checker_unification::shapes::kind(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::WhereTheStepStands,
        type_,
    )? == luminus_checker_unification::shapes::Kind::TupleType
    {
        return Ok(true);
    }
    if luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::WhereTheStepStands,
        type_,
    )?
    .is_none()
    {
        return Ok(false);
    }
    let weak = check.checker.rules.converting().weak_head(type_)?;
    Ok(crate::in_front::alone(check, weak)?.is_some()
        && !luminus_checker_unification::unify::private_constructor(&mut check.asking(), weak)?)
}
