//! A `Frozen` that answers a request that only reads, by `thaw`, and the
//! access frozen again where the path that thawed it closes what it
//! holds (`luminus_checker`, `path_end.rs`, `close`): where its statement
//! ends, and wherever a path leaves the statement before.
//!
//! Time: a thaw is a request at the address or above it and a cut down,
//! O(the steps between the two addresses); freezing again is one call for
//! each access thawed. Space: one entry for each access thawed and not
//! frozen again yet.

use crate::moves::{
    Applied, Asked, Held, Same, budget, cut_down, held_local, instance_of, moved_through, pointed,
    read, same_argument, value_operand,
};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Stopping;
use luminus_checker_unification::token_requests::Head;
use luminus_checker_unification::token_requests::token_head;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::Value;

/// An access a `Frozen` gave by `thaw`, to be frozen again: the address
/// of the `Frozen` and the former of the token, whose instance of
/// `Freezable` freezes it.
#[derive(Clone, Copy)]
pub struct Thawed {
    pub address: Value,
    pub former: luminus_names::names::Key,
}

/// The access a `Frozen` in scope at the address, or above it, gives by
/// `thaw`, of a part it leaves open, cut down to the address asked
/// (`cut_down`), so that a `Frozen` of a record answers a read of a
/// field; the address of the `Frozen` is kept beside the local of the
/// access thawed, whose place in the scope says which statement and which
/// block it ends with (`Thawed`). None where no `Frozen` is at the address
/// or above it.
// tidy(decides type_of_waiting): the type of a fact found
pub(crate) fn thawed(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    at: usize,
    address: Value,
) -> Stopping<Option<Held>> {
    let Head::Former(former) = asked.head else {
        return Ok(None);
    };
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Freezable,
        asked,
        Applied::Nothing,
    )?
    else {
        return Ok(None);
    };
    // The fact is what the second family of the instance gives.
    let Some(type_) = instance.trait_at(check)? else {
        return Ok(None);
    };
    let Some((_, Some(families))) = luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::WhereTheStepStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let fact = check.checker.rules.converting().argument_at(families, 1)?;
    let fact = check.checker.rules.converting().family_head(fact)?;
    let Some(Head::Former((block, member))) = token_head(&mut check.asking(), fact)? else {
        return Ok(None);
    };
    let mut facts = luminus_checker_unification::unify::facts_here(
        &mut check.asking(),
        (block, member.index() as u32),
    )?;
    let asked_address = luminus_checker_unification::addresses::read(&mut check.asking(), address)?;
    // An address in read-only static data has its `Frozen` wherever it
    // is made (`language/values.md`, The address of a constant).
    for (address_of, frozen_of) in [
        (Role::TextAddress, Role::TextFrozen),
        (Role::ConstantAddress, Role::ConstantFrozen),
    ] {
        if let Some(arguments) = luminus_checker_unification::library::library_call(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::WhereTheStepStands,
            asked_address.root,
            &[address_of],
        )? && let Some(fact) = luminus_checker_unification::library::offered_applied(
            &mut check.asking(),
            frozen_of,
            &arguments,
        )? {
            let type_ = check
                .checker
                .rules
                .converting()
                .type_of_waiting(fact)?
                .ok_or(luminus_rules::Wrong::malformed())?;
            facts.push((fact, type_));
        }
    }
    for (fact, type_) in facts {
        let Some(frozen) = read(&mut check.asking(), type_)? else {
            continue;
        };
        let (Some(position), Some(content)) = (frozen.roles.address, frozen.roles.content) else {
            continue;
        };
        let theirs = frozen.arguments[position];
        let held_address =
            luminus_checker_unification::addresses::read(&mut check.asking(), theirs)?;
        use crate::search::relation::Relation;
        let steps =
            match crate::search::relation::relation(check, node, &asked_address, &held_address)? {
                Relation::Same => Vec::new(),
                Relation::Inside(steps) => steps,
                Relation::Stopped(spent) => return Err(budget(check.checker, node, spent)),
                Relation::Other
                    if asked_address.steps.is_empty() && held_address.steps.is_empty() =>
                {
                    match same_argument(check, node, asked.types[at], theirs, address, true)? {
                        Same::Converts => Vec::new(),
                        Same::Stopped(spent) => return Err(budget(check.checker, node, spent)),
                        Same::Proved(_) | Same::Apart | Same::Doubt(_) => continue,
                    }
                }
                Relation::Equal
                | Relation::Covers
                | Relation::Apart
                | Relation::Overlap
                | Relation::Doubt(_)
                | Relation::Other => continue,
            };
        // The cell type is the fact's own, which is the record's where it
        // is at an address above the one asked.
        let Some(of) = pointed(&mut check.asking(), &frozen)? else {
            return Ok(None);
        };
        let content = frozen.arguments[content];
        let operands = vec![
            ("T", value_operand(check, node, of)?),
            ("at", value_operand(check, node, theirs)?),
            ("content", value_operand(check, node, content)?),
            ("fact", value_operand(check, node, fact)?),
        ];
        let made = moved_through(check, node, &instance, "thaw", operands, 2)?;
        check.tokens.logs.thawed.insert(
            made[1],
            Thawed {
                address: theirs,
                former,
            },
        );
        let held = held_local(&mut check.checker.rules, made[1])?;
        return Ok(Some(cut_down(check, node, held, &steps)?));
    }
    Ok(None)
}
