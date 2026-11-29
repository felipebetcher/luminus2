//! A fact thawed frozen again where its statement ends (`luminus_checker_tokens`, `frozen.rs`):
//! the token written back through the instance of `Freezable`
//! (`frozen_again`), at the end of a statement (`refrozen`) or in front
//! of one (`refrozen_in_front`).
//!
//! Time: one call written for each fact thawed.

use crate::layer::Walking;
use luminus_checker_asking::token_requests::Asked;
use luminus_checker_asking::token_requests::Head;
use luminus_checker_asking::token_requests::Roles;
use luminus_checker_state::checker::Stopping;
use luminus_checker_tokens::moves::value_operand;
use luminus_checker_tokens::moves::{Applied, instance_mentioned, instance_of};
use luminus_names::Role;
use luminus_rules::{Typed, Value};
use luminus_syntax::Node;

/// Freezes again, after the statement that thawed them, the accesses a
/// fact gave since `since`: each `instance.freeze(at)` at its address, a
/// statement whose token the search finds, given back by the call that
/// read it.
pub(crate) fn refrozen<'s>(check: &mut Walking<'s>, since: usize) -> Stopping<()> {
    let thawed = check.take_thawed_since(since);
    for (address, node, former) in thawed {
        let mut walk = move |check: &mut Walking<'s>| frozen_again(check, node, address, former);
        let since = luminus_checker_asking::unify::Since::begin(check);
        crate::statements::bind_walked(check, node, &mut walk)?;
        crate::ends::settle_statement(check, since)?;
    }
    Ok(())
}

/// Freezes again, in front of the statement in work, the accesses a fact
/// gave since `since` to a read, which gave them back: so a read through
/// a fact is whole wherever it stands, at the end of a path as well as in
/// a statement.
pub(crate) fn refrozen_in_front(check: &mut Walking<'_>, since: usize) -> Stopping<()> {
    let thawed = check.take_thawed_since(since);
    for (address, node, former) in thawed {
        let began = check.began();
        let call = frozen_again(check, node, address, former)?;
        if luminus_checker_tokens::in_front::bound_local(check, node, began, call)?.is_none() {
            return Err(luminus_rules::Wrong::Malformed.into());
        }
    }
    Ok(())
}

/// The call `instance.freeze(at = address)` of the instance of
/// `Freezable` at the former, its token found by the search.
pub(crate) fn frozen_again(
    check: &mut Walking<'_>,
    node: Node,
    address: Value,
    former: luminus_names::names::Key,
) -> Stopping<Typed> {
    let asked = Asked {
        head: Head::Former(former),
        function: None,
        arguments: Vec::new(),
        roles: Roles::default(),
        types: Vec::new(),
    };
    let Some(instance) = instance_of(check, Role::Freezable, &asked, Applied::Nothing)? else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let freezes = instance_mentioned(check, &instance)?;
    let Some(index) =
        luminus_checker_search::decisions::field_index(check, freezes.type_(), "freeze")?
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let freeze = luminus_checker_tokens::checked::field_written(check, freezes, index as u32)?;
    let at = value_operand(check, node, address)?;
    crate::expression::call_written(check, node, freeze, vec![(Some("at"), at)])
}
