//! A `Frozen` that answers a request that only reads, by `thaw`, and the
//! access frozen again after the statement.
//!
//! Time: a thaw is a request at the address or above it and a cut down,
//! O(the steps between the two addresses); freezing again is one call for
//! each access thawed since the mark. Space: the addresses thawed since
//! the mark.

use super::*;

/// The access a `Frozen` in scope at the address, or above it, gives by
/// `thaw`, of a part it leaves open, cut down to the address asked
/// (`cut_down`), so that a `Frozen` of a record answers a read of a
/// field; the address of the `Frozen` is kept to be frozen again after
/// the statement (`refrozen`). None where no `Frozen` is at the address
/// or above it.
pub(super) fn thawed(
    check: &mut Elaborator<'_, '_>,
    node: Node,
    asked: &Asked,
    at: usize,
    address: Value,
) -> Elab<Option<Held>> {
    let Some((block, member)) = check.elaboration.role(Role::Frozen) else {
        return Ok(None);
    };
    let head = (
        crate::constructors::address(Some(block)).unwrap_or(0),
        member.index() as u32,
    );
    let mut facts = crate::unify::facts_here(check, head)?;
    let asked_address = crate::addresses::read(check, address)?;
    // An address in read-only static data has its `Frozen` wherever it
    // is made (`language/values.md`, The address of a constant).
    for (address_of, frozen_of) in [
        (Role::TextAddress, Role::TextFrozen),
        (Role::ConstantAddress, Role::ConstantFrozen),
    ] {
        if let Some(arguments) = memory_call(check, asked_address.root, address_of)?
            && let Some(fact) = memory_value(check, frozen_of, &arguments)?
        {
            let type_ = check
                .type_of_waiting(fact)?
                .ok_or(luminus_kernel::Wrong::Malformed)?;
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
        let held_address = crate::addresses::read(check, theirs)?;
        use crate::addresses::Relation;
        let steps = match crate::addresses::relation(check, &asked_address, &held_address)? {
            Relation::Same => Vec::new(),
            Relation::Below(steps) => steps,
            Relation::Other if asked_address.steps.is_empty() && held_address.steps.is_empty() => {
                match same_argument(check, node, asked.types[at], theirs, address, true)? {
                    Same::Converts => Vec::new(),
                    Same::Stopped(spent) => return Err(budget(check, node, spent)),
                    _ => continue,
                }
            }
            Relation::Above | Relation::Apart | Relation::Other => continue,
        };
        // The cell type is the `Frozen`'s own, which is the record's
        // where it is at an address above the one asked.
        let Some(of) = pointed(check, &frozen)? else {
            return Ok(None);
        };
        let content = frozen.arguments[content];
        let operands = vec![
            ("T", value_operand(check, node, of)?),
            ("at", value_operand(check, node, theirs)?),
            ("content", value_operand(check, node, content)?),
            ("frozen", value_operand(check, node, fact)?),
        ];
        let made = moved(check, node, Role::Thaw, operands, 2)?;
        let _ = at;
        check.elaboration.logs.thawed.push((theirs, node));
        let held = held_local(check, made[1])?;
        return Ok(Some(cut_down(check, node, held, &steps)?));
    }
    Ok(None)
}

/// Freezes again, after the statement that thawed them, the accesses a
/// `Frozen` gave since `since`: each `freeze` at its address, a statement
/// whose access the search finds, given back by the call that read it.
pub(crate) fn refrozen<'s>(check: &mut Elaborator<'_, 's>, since: usize) -> Elab<()> {
    let thawed = check.elaboration.logs.thawed.split_off(since);
    for (address, node) in thawed {
        let mut walk = move |check: &mut Elaborator<'_, 's>| frozen_again(check, node, address);
        let since = crate::unify::Since::begin(check);
        crate::statements::bind_walked(check, node, &mut walk)?;
        crate::unify::settle_statement(check, since)?;
    }
    Ok(())
}

/// Freezes again, in front of the statement in work, the accesses a
/// `Frozen` gave since `since` to a read, which gave them back: so a read
/// through a `Frozen` is whole wherever it stands, at the end of a path
/// as well as in a statement.
pub(crate) fn refrozen_in_front(check: &mut Elaborator<'_, '_>, since: usize) -> Elab<()> {
    let thawed = check.elaboration.logs.thawed.split_off(since);
    for (address, node) in thawed {
        let began = check.began();
        let call = frozen_again(check, node, address)?;
        if crate::front::bound_local(check, node, &began, call)?.is_none() {
            return Err(luminus_kernel::Wrong::Malformed.into());
        }
    }
    Ok(())
}

/// The call `freeze(at = address)`, its access found by the search.
pub(super) fn frozen_again(
    check: &mut Elaborator<'_, '_>,
    node: Node,
    address: Value,
) -> Elab<Typed> {
    let freeze = crate::cells::role(check, node, Role::Freeze)?.clone_walked(check)?;
    let at = value_operand(check, node, address)?;
    crate::expression::call_written(check, node, freeze, vec![(Some("at"), at)])
}
