//! The cut by field of a token of a former other than `Access`, and its
//! mend, through the former's instance of `Divisible`
//! (`language/tokens.md`, Cutting and mending): the token at a record is
//! the token at each field in the program, at its part, with no shell.
//! Through an instance of `Shelled` the token is cut as an access is, with
//! a shell (`cut_shelled`, `pieces.rs`), and mended as an access is, from
//! the shell alone (`mend.rs`).
//!
//! The cut and the mend are the rules of a field step, given the
//! instance (`luminus_rules`, `divided.rs`), since what a cut gives is a
//! tuple that the fields of the record decide, which no field of an
//! instance can state for every record. What they give is the rules'
//! (`Check::divided_pieces`): the type of each piece is the instance's
//! family at the cell type of the field, its address and the part, and
//! the rule reads it again and compares. The instance is found
//! as every move finds its own (`moves.rs`, `instance_of`).
//!
//! Time: O(the fields of the record) a cut or a mend; a mend finds each
//! piece among the tokens of its class, one comparison of addresses each,
//! and mends a piece of its own pieces first where none is at its field.
//! Space: the pieces.

use crate::moves::{
    Applied, Asked, Held, argument_of, at_class, held_local, instance_mentioned, instance_of,
    no_room, read, token_walked,
};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Stopping;
use luminus_checker_unification::token_requests::is_open;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::{CutThroughPart, MendThroughPart};
use luminus_rules::{Fresh, Typed, Value};

/// The token of a former with an instance of `Divisible`, cut by field
/// in front of the statement in work: each field in the program with
/// the token at it. None where the former has no instance.
// tidy(decides write_in_front): the cut of a token through its former's instance of `Divisible`, a
// move of the search written in front as any move is
pub(crate) fn cut_through(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
) -> Stopping<Option<Vec<(luminus_rules::FieldAt, Held)>>> {
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Divisible,
        &asked,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    let Some(trait_at) = instance.trait_at(check)? else {
        return Ok(None);
    };
    // Read where the cut stands.
    let pieces = luminus_checker_unification::heads::divided_pieces(
        &mut check.asking(),
        trait_at,
        held.type_,
    )??;
    let types = piece_types(check, held.type_, &pieces)?;
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Err(no_room(check.checker, node));
    };
    let count = types.len();
    let token = token_walked(check, held)?;
    let made = crate::in_front::write_in_front(check, statement, token, |check, token| {
        let began = check.checker.rules.counting().began();
        let mut token = Some(token);
        let step = check.typing().cut::<luminus_rules::Through>(Fresh::NEW);
        let cut =
            luminus_checker_unification::parts::driven(check, step, |check, part, _| match part {
                CutThroughPart::Pieces => tuple_of(check, &types),
                CutThroughPart::Instance => instance_mentioned(check, &instance),
                CutThroughPart::Access => {
                    Ok(token.take().ok_or(luminus_rules::Wrong::malformed())?)
                }
            })?;
        crate::in_front::opened(check, node, began, cut, count)
    })?;
    let Some(locals) = made.filter(|locals| locals.len() == count) else {
        return Err(no_room(check.checker, node));
    };
    let mut out = Vec::with_capacity(count);
    for (&(field, _), &local) in pieces.fields.iter().zip(&locals) {
        out.push((field, held_local(&mut check.checker.rules, local)?));
    }
    Ok(Some(out))
}

/// The token of a former with an instance of `Shelled`, cut by field in
/// front of the statement in work as an access is, its pieces and its
/// shell of the instance's family (`pieces.rs`). None where the former
/// has no instance.
pub(crate) fn cut_shelled<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    held: &Held,
) -> Stopping<Option<Vec<(luminus_rules::Piece, Held)>>> {
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    let Some(instance) = instance_of(&mut check.asking(), Role::Shelled, &asked, Applied::Nothing)?
    else {
        return Ok(None);
    };
    let Some(trait_at) = instance.trait_mentioned(check)? else {
        return Ok(None);
    };
    let Some(family) = check.typing().shelled_family(trait_at)? else {
        return Ok(None);
    };
    let written = |check: &mut Tokens<'_, 's>| instance_mentioned(check, &instance);
    crate::moves::mend::pieces::cut_shelled(check, node, held, family, &written).map(Some)
}

/// The token a request asks at a record, mended in front of the statement
/// in work from the token at each field in the program, at the part
/// asked, where its former has an instance of `Divisible` and each piece
/// is in scope: at its field, or itself mended from its own. None
/// otherwise.
// tidy(bounded): one level for each field of a record held in place in a cell, mended through an
// instance of `Divisible` from the token at each field: the nesting of the cell type as written
// tidy(decides write_in_front): the mend of a token through its former's instance of `Divisible`, a
// move of the search written in front as any move is
pub(crate) fn mended_through(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    asked: &Asked,
) -> Stopping<Option<Held>> {
    let Some(at) = asked.roles.address else {
        return Ok(None);
    };
    if let Some(part) = asked.roles.part
        && is_open(&mut check.asking(), asked.arguments[part])?
    {
        return Ok(None);
    }
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Divisible,
        asked,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    let Some(trait_at) = instance.trait_at(check)? else {
        return Ok(None);
    };
    // A token of a cell that is no record, or whose record has no field
    // in the program, is not mended so.
    let pieces = match luminus_checker_unification::heads::divided_pieces(
        &mut check.asking(),
        trait_at,
        type_,
    )? {
        Ok(pieces) => pieces,
        Err(refused)
            if matches!(
                refused.refusal(),
                luminus_rules::Refusal::Wrong(
                    luminus_rules::Wrong::Cut
                        | luminus_rules::Wrong::CellType
                        | luminus_rules::Wrong::NotARecord
                ) | luminus_rules::Refusal::Differs(
                    luminus_rules::Wrong::Cut
                        | luminus_rules::Wrong::CellType
                        | luminus_rules::Wrong::NotARecord,
                    _
                )
            ) =>
        {
            return Ok(None);
        }
        Err(refusal) => return Err(refusal.into()),
    };
    let types = piece_types(check, type_, &pieces)?;
    let mut found = Vec::with_capacity(types.len());
    for &piece in &types {
        let Some(held) = piece_of(check, node, at, piece)? else {
            return Ok(None);
        };
        found.push(held);
    }
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Err(no_room(check.checker, node));
    };
    let count = found.len();
    let mut walked = Vec::with_capacity(count);
    for piece in &found {
        walked.push(Some(token_walked(check, piece)?));
    }
    let made = crate::in_front::write_in_front(check, statement, walked, |check, mut walked| {
        let began = check.checker.rules.counting().began();
        let step = check
            .typing()
            .mend::<luminus_rules::Through>(Fresh::NEW, count);
        let mend =
            luminus_checker_unification::parts::driven(check, step, |check, part, _| match part {
                MendThroughPart::Type => Ok(check.checker.rules.writing().written_typed(type_)?),
                MendThroughPart::Instance => instance_mentioned(check, &instance),
                MendThroughPart::Piece(position) => Ok(walked
                    .get_mut(position)
                    .and_then(Option::take)
                    .ok_or(luminus_rules::Wrong::malformed())?),
            })?;
        crate::in_front::opened(check, node, began, mend, 1)
    })?;
    match made.as_deref() {
        Some(&[local]) => Ok(Some(held_local(&mut check.checker.rules, local)?)),
        _ => Err(no_room(check.checker, node)),
    }
}

/// The token of the type `type_` in scope at its address, or mended from
/// its own pieces where its former is cut so. O(the tokens of its class).
// tidy(bounded): one level for each field of a record held in place in a cell, mended through an
// instance of `Divisible` from the token at each field: the nesting of the cell type as written
fn piece_of(
    check: &mut Tokens<'_, '_>,
    node: Node,
    at: usize,
    type_: Value,
) -> Stopping<Option<Held>> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        return Ok(None);
    };
    let address = asked.arguments[at];
    let target = luminus_checker_unification::addresses::read(&mut check.asking(), address)?;
    let (live, _) = at_class(check, asked.key(), address)?;
    for held in live {
        let theirs = argument_of(check, held.type_, at)?;
        if crate::search::relation::is_at(check, node, theirs, &target)?
            && check.asking().converts_where_it_stands(held.type_, type_)?
        {
            return Ok(Some(held));
        }
    }
    mended_through(check, node, type_, &asked)
}

/// The type of each piece: the token's type with the cell type of its
/// field and the address of the field at their places, as the
/// instance's family is at them.
fn piece_types(
    check: &mut Tokens<'_, '_>,
    whole: Value,
    pieces: &luminus_rules::DividedPieces,
) -> Stopping<Vec<Value>> {
    use luminus_rules::Step;
    let [of, at, _] = pieces.whole;
    let [type_place, address_place, _] = pieces.places;
    // Only the values are read: what writing them walks stands nowhere.
    luminus_rules::Typing::aside(check, |check| {
        let mut types = Vec::with_capacity(pieces.fields.len());
        for &(field, cell) in &pieces.fields {
            // A field that mentions others is at its cell, a some-type.
            let cell = crate::moves::mend::pieces::cell_type(check, of, field, cell)?;
            let address = crate::moves::mend::pieces::field_address(check, at, field, cell)?;
            let type_ = check.typing().replaced(
                whole,
                &[Step::Unfold, Step::Argument(type_place)],
                cell,
            )?;
            let type_ = check.typing().replaced(
                type_,
                &[Step::Unfold, Step::Argument(address_place)],
                address,
            )?;
            types.push(type_);
        }
        Ok(types)
    })
}

/// The tuple type of the pieces, written through the rule of a tuple
/// type.
fn tuple_of(check: &mut Tokens<'_, '_>, types: &[Value]) -> Stopping<Typed> {
    luminus_checker_unification::function_drivers::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            Ok(luminus_rules::BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check
                    .checker
                    .rules
                    .writing()
                    .written_typed(types[position])?,
            })
        },
        |_, _, _, _| Ok(luminus_rules::DefaultPart::Written),
        |check, _, variable| check.checker.scope.enter_marked(None, variable, None),
    )
}
