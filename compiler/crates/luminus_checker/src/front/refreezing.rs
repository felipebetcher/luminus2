//! An access a fact thawed frozen again (`luminus_checker_tokens`,
//! `frozen.rs`): the token written back through the instance of
//! `Freezable` (`frozen_again`). Where it is written is where the path
//! that thawed it closes the scope the thaw stands in (`paths.rs`,
//! `close`).
//!
//! Time: one call written for each fact thawed.

use crate::walk::layer::Walking;
use luminus_checker_asking::token_requests::Asked;
use luminus_checker_asking::token_requests::Head;
use luminus_checker_asking::token_requests::Roles;
use luminus_checker_state::checker::Stopping;
use luminus_checker_tokens::moves::value_operand;
use luminus_checker_tokens::moves::{Applied, instance_mentioned, instance_of};
use luminus_names::Role;
use luminus_reduced::Node;
use luminus_rules::{Typed, Value};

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
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let freezes = instance_mentioned(check, &instance)?;
    let Some(index) =
        luminus_checker_search::decisions::field_index(check, freezes.type_(), "freeze")?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let freeze = luminus_checker_tokens::checked::field_written(check, freezes, index as u32)?;
    let at = value_operand(check, node, address)?;
    crate::expression::call_written(check, node, freeze, vec![(Some("at"), at)])
}
