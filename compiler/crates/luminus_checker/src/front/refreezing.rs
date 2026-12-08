//! An access a fact thawed frozen again (`luminus_checker_tokens`,
//! `frozen.rs`): the token written back through the instance of
//! `Freezable` (`frozen_again`). Where it is written is where the path
//! that thawed it closes the scope the thaw stands in (`path_end.rs`,
//! `close`), and in front of the statement in work where what took it was
//! just bound in front (`frozen_in_front`).
//!
//! Time: one call written for each fact thawed; O(the binders since the
//! depth asked) to find them.

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::token_requests::{Asked, Head, Roles};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::Stopping;
use luminus_checker_tokens::moves::{Applied, instance_mentioned, instance_of, value_operand};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_names::Role;
use luminus_rules::HoldsCounting;
use luminus_rules::{Local, Typed, Value};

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
    let Some(instance) = instance_of(
        &mut check.asking(),
        Role::Freezable,
        &asked,
        Applied::Nothing,
    )?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let at = value_operand(&mut check.tokens(), node, address)?;
    crate::calls::written::call_written(
        check,
        node,
        |check| {
            let freeze = luminus_checker_tokens::call::checked::field_found_written(
                check,
                |check| instance_mentioned(&mut check.tokens(), &instance),
                |check, freezes| {
                    let index = luminus_checker_goals::decisions::field_index(
                        check.searching().checker,
                        freezes.type_(),
                        "freeze",
                    )?;
                    Ok(index.map(|index| index as u32))
                },
            )?;
            match freeze {
                luminus_checker_tokens::call::checked::FieldFound::Read(read) => Ok(read),
                luminus_checker_tokens::call::checked::FieldFound::NoField(_) => {
                    Err(luminus_rules::Wrong::malformed().into())
                }
            }
        },
        vec![(Some("at"), at)],
    )
}

/// Freezes again, in front of the statement in work, each access a
/// `Frozen` thawed since the scope stood at `depth`: where what took it
/// was just bound in front, a read or a call that is no term, which is
/// a statement of its own, so a call through a fact is whole wherever it
/// stands. Each is no more after. O(the binders since `depth`).
pub(crate) fn frozen_in_front(check: &mut Walking<'_>, node: Node, depth: usize) -> Stopping<()> {
    let thawed: Vec<(Local, luminus_checker_tokens::moves::frozen::Thawed)> =
        check.checker.scope.entries()[depth.min(check.checker.scope.entries().len())..]
            .iter()
            .rev()
            .filter_map(|entry| {
                check
                    .tokens
                    .thawed(entry.local)
                    .map(|thawed| (entry.local, thawed))
            })
            .collect();
    for (local, thawed) in thawed {
        let began = check.checker.rules.counting().began();
        let call =
            crate::front::refreezing::frozen_again(check, node, thawed.address, thawed.former)?;
        if luminus_checker_tokens::in_front::bound_local(&mut check.tokens(), node, began, call)?
            .is_none()
        {
            return Err(luminus_rules::Wrong::malformed().into());
        }
        check.tokens.frozen_again(local);
    }
    Ok(())
}
