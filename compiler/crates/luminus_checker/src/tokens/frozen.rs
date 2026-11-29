//! A `Frozen` that answers a request that only reads, by `thaw`, and the
//! access frozen again after the statement.
//!
//! Time: a thaw is a request at the address or above it and a cut down,
//! O(the steps between the two addresses); freezing again is one call for
//! each access thawed since the mark. Space: the addresses thawed since
//! the mark.

use super::*;
use crate::tokens::layer::Tokens;

/// The access a `Frozen` in scope at the address, or above it, gives by
/// `thaw`, of a part it leaves open, cut down to the address asked
/// (`cut_down`), so that a `Frozen` of a record answers a read of a
/// field; the address of the `Frozen` is kept to be frozen again after
/// the statement (`refrozen`). None where no `Frozen` is at the address
/// or above it.
pub(crate) fn thawed(
    check: &mut Tokens<'_>,
    node: Node,
    asked: &Asked,
    at: usize,
    address: Value,
) -> Stopping<Option<Held>> {
    let Head::Former(former) = asked.head else {
        return Ok(None);
    };
    let Some(instance) = instance_of(check, Role::Freezable, asked, Applied::Nothing)? else {
        return Ok(None);
    };
    // The fact is what the second family of the instance gives.
    let Some(type_) = instance.trait_at(check)? else {
        return Ok(None);
    };
    let Some((_, Some(families))) = crate::asking::shapes::called(
        check,
        crate::asking::shapes::Stands::WhereTheStepStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let fact = check.argument_at(families, 1)?;
    let fact = check.family_head(fact)?;
    let Some(Head::Former((block, member))) = token_head(check, fact)? else {
        return Ok(None);
    };
    let mut facts = crate::asking::unify::facts_here(check, (block, member.index() as u32))?;
    let asked_address = crate::asking::addresses::read(check, address)?;
    // An address in read-only static data has its `Frozen` wherever it
    // is made (`language/values.md`, The address of a constant).
    for (address_of, frozen_of) in [
        (Role::TextAddress, Role::TextFrozen),
        (Role::ConstantAddress, Role::ConstantFrozen),
    ] {
        if let Some(arguments) = crate::asking::library::library_call(
            check,
            crate::asking::shapes::Stands::WhereTheStepStands,
            asked_address.root,
            &[address_of],
        )? && let Some(fact) = memory_value(check, frozen_of, &arguments)?
        {
            let type_ = check
                .type_of_waiting(fact)?
                .ok_or(luminus_rules::Wrong::Malformed)?;
            facts.push((fact, type_));
        }
    }
    for (fact, type_) in facts {
        let Some(frozen) = read(check, type_)? else {
            continue;
        };
        let (Some(position), Some(content)) = (frozen.roles.address, frozen.roles.content) else {
            continue;
        };
        let theirs = frozen.arguments[position];
        let held_address = crate::asking::addresses::read(check, theirs)?;
        use crate::tokens::relation::Relation;
        let steps =
            match crate::tokens::relation::relation(check, node, &asked_address, &held_address)? {
                Relation::Same => Vec::new(),
                Relation::Inside(steps) => steps,
                Relation::Stopped(spent) => return Err(budget(check, node, spent)),
                Relation::Other
                    if asked_address.steps.is_empty() && held_address.steps.is_empty() =>
                {
                    match same_argument(check, node, asked.types[at], theirs, address, true)? {
                        Same::Converts => Vec::new(),
                        Same::Stopped(spent) => return Err(budget(check, node, spent)),
                        _ => continue,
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
        let Some(of) = pointed(check, &frozen)? else {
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
        check.logs.thawed.push((theirs, node, former));
        let held = held_local(check, made[1])?;
        return Ok(Some(cut_down(check, node, held, &steps)?));
    }
    Ok(None)
}
