//! A declaration that plays a role a rule reads (`#[role(name)]`), stated
//! so in its block; a shape the rule does not read is LUS1015 at the
//! attribute (`state_role`); a role with an expected type is checked
//! against the type the role is read at (`expected_types.rs`,
//! `fits_expected`), where its statement ends (`role_owed`).
//!
//! Time: one check of the shape and of the type for each role a
//! declaration plays.

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Reading as _, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::names::Place;
use luminus_names::role_table::Role;
use luminus_rules::terms::{Known, Member};

/// That the body of a member declared ahead was walked, its value or its
/// constructors: what its role reads of them is read after they are
/// given (`language/syntax.md`, Attributes), so the role owed of the
/// definition (`RoleOwed::Defined`) holds one. Made where the body ends
/// (`definition.rs`, `define_ahead`; `types.rs`, `type_definition`), and
/// nowhere else.
#[derive(Clone, Copy)]
pub(crate) struct Given(());

impl Given {
    /// The body is walked. Called at the end of the walk of a body alone.
    pub(super) fn body_walked() -> Self {
        Self(())
    }
}

/// What a statement owes of a role where it ends (`role_owed`): a
/// declaration plays it from its statement on, and what the role reads
/// of a body or of constructors is read where they are given
/// (`language/syntax.md`, Attributes; `language/library.md`, Roles).
#[derive(Clone, Copy)]
pub(crate) enum RoleOwed {
    /// A definition that plays it: all of it, at the attribute.
    Whole(Role, Node),
    /// A forward declaration that plays it: what it reads of the type,
    /// at the attribute; the rest is owed where its definition ends.
    Declared(Role, Node),
    /// The definition of a forward declaration that plays it: what it
    /// reads of the body and of the constructors, said at the attribute
    /// of the declaration, once they are given.
    Defined(Role, Place, Given),
}

/// The definition of a forward declaration whose attribute names a role
/// owes, where its statement ends, what the role reads of its body and
/// of its constructors.
pub(super) fn defined_ahead(
    statement_owed: &mut crate::statement_end::members_owed::StatementOwed,
    ahead: luminus_checker_state::attributes::Ahead,
    member: Member,
    given: Given,
) {
    if let Some((role, at)) = ahead.role {
        statement_owed.role(RoleOwed::Defined(role, at, given), member);
    }
}

/// What a statement owes of a role, where it ends.
pub(crate) fn role_owed(check: &mut Walking<'_>, owed: RoleOwed, member: Member) -> Stopping<()> {
    match owed {
        RoleOwed::Whole(role, node) => state_role(check, Some((role, node)), Some(member)),
        RoleOwed::Declared(role, node) => {
            let at = check.checker.here.place(at_node(node));
            known_of(&mut check.checker, role, at)?;
            crate::definitions::expected_types::type_fits(check, role, member, at)?;
            check.checker.members.role_declared(role, member);
            Ok(())
        }
        RoleOwed::Defined(role, at, _given) => {
            let known = known_of(&mut check.checker, role, at)?;
            role_known(check.checker(), role, member, known, at)?;
            if let Err(stop) =
                luminus_checker_state::roles::names_fit(&mut check.checker, role, member, at)
                    .and_then(|()| {
                        crate::definitions::expected_types::constructors_fit(
                            check, role, member, at,
                        )
                    })
            {
                check
                    .checker
                    .rules
                    .state_known(member, None)
                    .refused_as_none()?;
                return Err(stop);
            }
            Ok(())
        }
    }
}

/// What the rules know a member that plays a role as, with each role it
/// names beside it where the run has it; LUS1004 at the attribute for
/// one the run does not play.
fn known_of(check: &mut Checker<'_>, name: Role, at: Place) -> Stopping<Option<Known>> {
    let mut missing = None;
    let known = name.known(|name| {
        // Needed: one the run does not play is LUS1004 at the attribute
        // (`not_played`).
        let found = check.members.offered(name);
        if found.is_none() {
            missing.get_or_insert(name);
        }
        Some(found?.target(check))
    });
    if let Some(missing) = missing {
        return Err(luminus_checker_state::roles::not_played(
            check, name, missing, at,
        ));
    }
    Ok(known)
}

/// The member stated as the name the rules know it by, which their rule
/// checks by its shape (`roles!`): LUS1015 at the attribute where it
/// has not that shape.
fn role_known(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    name: Role,
    member: Member,
    known: Option<Known>,
    at: Place,
) -> Stopping<()> {
    if known.is_some()
        && check
            .rules
            .state_known(member, known)
            .refused_as_none()?
            .is_none()
    {
        return Err(check.error_found_by(
            Code::AttributeDoesNotFit,
            "library.md#roles",
            at,
            Message::new("this declaration does not have the shape the role `{role}` is read by")
                .with("role", Named::Text(name.name().to_owned())),
        ));
    }
    Ok(())
}

/// A declaration that plays a role, checked whole where it stands: the
/// shape the rules know it by, then its type and its constructors
/// against the role's expected type; it plays the role where both fit.
pub(super) fn state_role(
    check: &mut Walking<'_>,
    role: Option<(Role, Node)>,
    member: Option<Member>,
) -> Stopping<()> {
    let (Some((name, node)), Some(member)) = (role, member) else {
        return Ok(());
    };
    let at = check.checker.here.place(at_node(node));
    let known = known_of(&mut check.checker, name, at)?;
    role_known(check.checker(), name, member, known, at)?;
    if let Err(stop) = crate::definitions::expected_types::fits_expected(check, name, member, at) {
        // A member stated no known name stands as any other.
        check
            .checker
            .rules
            .state_known(member, None)
            .refused_as_none()?;
        return Err(stop);
    }
    check.checker.members.role_declared(name, member);
    Ok(())
}
