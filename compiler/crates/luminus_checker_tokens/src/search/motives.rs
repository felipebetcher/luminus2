//! The motive of a `match` read off the type expected, its scrutinee
//! abstracted where it is no variable (`motive_read_off`, `abstracts`),
//! which the rows and the search for tokens both write their `match`
//! with; the motive of a family (`family_motive`), what a branch states
//! (`stated`), and the exclusions of the default branch (`excluded`,
//! `indexed_sides`, `empty`).
//!
//! Time: one abstraction of the type expected for each motive, and one
//! exclusion for each constructor with a branch of its own.
//!
//! tidy(mentions_role): `Empty` as the type of a branch, taken by the rule of the branch

use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Reading as _;
use luminus_checker_state::checker::{Stop, Stopping, Tried, node as at_node};
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::{
    BinderPart, DefaultPart, Equation, Exclusion, Expected, Hypothesis, Motive, Stated, Typed,
    Value, Wrong,
};

/// Whether the motive of a `match` on `value`, of `type_`, is read off
/// the type expected with the scrutinee abstracted (`language/syntax.md`,
/// Refinement): a scrutinee that is no variable, which no refinement
/// reaches. One whose type has one value, a proof or a token, is every
/// value of its type: nothing of the type expected is read as it.
pub fn abstracts(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    value: Value,
    type_: Value,
) -> Stopping<bool> {
    Ok(check
        .rules
        .converting()
        .settled_head(value)?
        .local()
        .is_none()
        && !check.rules.converting().one_value_type(type_)?
        && check
            .rules
            .converting()
            .one_value(type_)
            .refused_as_none()?
            == Some(None))
}

/// The motive of a `match` on `value` at the type expected, its rule's
/// variable under `inside`: where it `abstracts`, the type expected with
/// each occurrence of the scrutinee read as that variable, where it
/// occurs and the family so read types; otherwise the type expected.
/// The `match` a program writes and the one the search for tokens writes
/// on an address that waits (`cases.rs`) take it so. O(the type
/// expected), and one typing of the family.
// tidy(waits stop_waits): a type expected that holds what is not known yet is read as it stands:
// the motive is constant, and the rules fit each branch to it
pub fn motive_read_off(
    check: &mut Tokens<'_, '_>,
    expected: Expected,
    value: Value,
    inside: luminus_rules::Environment,
    abstracted: bool,
) -> Stopping<Motive> {
    let constant = Motive::Constant(expected);
    if !abstracted {
        return Ok(constant);
    }
    let level = check
        .checker
        .rules
        .writer()
        .depth()
        .innermost()
        .ok_or(Wrong::malformed())?;
    // A type expected that holds what is not known yet is read as it
    // stands: the motive is constant, and the rules fit each branch to it.
    let read = match luminus_rules::quote_abstracting(
        &mut check.typing(),
        expected.type_(),
        value,
        level,
        &[],
        &[],
    )
    .refused_as_none()
    {
        Ok(read) => read,
        Err(Stop::Waits(_)) => None,
        Err(stop) => return Err(stop),
    };
    Ok(match read {
        Some(read) if read.occurs => family_motive(check, read.family, inside)?.unwrap_or(constant),
        _ => constant,
    })
}

/// The motive of a `match` read off the type expected, the scrutinee
/// abstracted, where it types: a family under the variable of the rule.
/// None where it does not, and what typing it did is given up.
fn family_motive(
    check: &mut Tokens<'_, '_>,
    family: luminus_rules::terms::Term,
    inside: luminus_rules::Environment,
) -> Stopping<Option<Motive>> {
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        check
            .typing()
            .infer_written(family, inside)
            .given_up_where_refused()
    })?;
    Ok(match tried {
        Tried::Kept(family) => Some(Motive::Family(family)),
        Tried::GivenUp(()) => None,
    })
}

/// The `Equal` in scope at the type and the two sides of an equation.
pub fn equal_of(check: &mut Asking<'_, '_>, node: Node, equation: &Equation) -> Stopping<Value> {
    let sides = [equation.left_type, equation.left, equation.right];
    luminus_checker_unification::library::equal_of_role(check, at_node(node), sides)
}

/// The type a branch states for a hypothesis the rule asks of: the
/// `Equal` in scope at the type and the two sides of its equation
/// (`language/syntax.md`, The hypothesis of a branch). It is made as a
/// value: the names the branch binds are not open in the builder yet, and
/// `hypothesis_type` writes it once they are.
pub fn stated(
    check: &mut Tokens<'_, '_>,
    node: Node,
    hypothesis: &Hypothesis<'_>,
) -> Stopping<Option<Value>> {
    match &hypothesis.stated {
        Stated::Equation(equation) => equal_of(&mut check.asking(), node, equation).map(Some),
        // A file that knows no `Equal` or no `Empty` states none.
        Stated::Excluded(exclusion) => {
            for name in [
                luminus_names::role_table::Role::Equal,
                luminus_names::role_table::Role::Empty,
            ] {
                if check.checker.members.offered(name).is_none() {
                    return Ok(None);
                }
            }
            excluded(check, node, exclusion).map(Some)
        }
    }
}

/// The type of a hypothesis of the default branch, that the scrutinee is
/// no value of a constructor with a branch of its own: `function (fields,
/// Equal(scrutinee, .C(fields))) -> Empty`, written by the rule of a
/// function type, its binders the fields of the constructor at the
/// parameters of the type of the scrutinee (`language/syntax.md`, The
/// hypotheses of a branch). O(the fields).
// tidy(drops_error): a field given its value where the driver enters it, which has no way to stop:
// the rule reads it again, and refuses or waits where it does not fit
fn excluded(check: &mut Tokens<'_, '_>, node: Node, exclusion: &Exclusion) -> Stopping<Value> {
    let fields = check.typing().excluded_fields(exclusion)?;
    let count = fields
        .as_ref()
        .map_or(0, |fields| (fields.count() - fields.given()) as usize);
    let exclusion = *exclusion;
    // The fields' telescope, given each binder as it is bound, and the
    // binders bound so far.
    let state = std::cell::RefCell::new((fields, Vec::new()));
    let typed = luminus_checker_unification::function_drivers::function_type_driven(
        check,
        count + 1,
        Some(luminus_rules::terms::Kind::Erased),
        (None, None),
        |check, position, _| {
            let type_ = {
                let (fields, bound) = &*state.borrow();
                if position < count {
                    check
                        .checker
                        .rules
                        .converting()
                        .parameter(fields.as_ref().ok_or(Wrong::malformed())?)?
                } else {
                    let value = check.typing().excluded_value(&exclusion, bound)?;
                    let sides = match check.typing().exclusion_indices(&exclusion)? {
                        None => [exclusion.scrutinee_type, exclusion.scrutinee, value],
                        Some((family, indices)) => {
                            indexed_sides(check, &exclusion, family, indices, bound, value)?
                        }
                    };
                    luminus_checker_unification::library::equal_of_role(
                        &mut check.asking(),
                        at_node(node),
                        sides,
                    )?
                }
            };
            // Nothing runs in it: a field of a type used once is no use
            // of a value.
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: Some(luminus_rules::terms::Class::Ghost),
                constant: false,
                type_: check.checker.rules.writing().written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| {
            if position < count {
                let mut guard = state.borrow_mut();
                let (fields, bound) = &mut *guard;
                if let Some(fields) = fields {
                    // A field given its value is read by the rule again,
                    // which refuses or waits where it does not fit.
                    #[expect(clippy::let_underscore_must_use, reason = "the rule reads it again")]
                    let _ = luminus_checker_unification::unify::give_fitted(
                        &mut check.asking(),
                        fields,
                        local.into(),
                    );
                }
                bound.push(Value::from(local));
            }
            check.checker.scope.enter(None, local);
        },
        |check, _| empty(check.checker, node),
    );
    let (typed, _) = typed?;
    Ok(check.typing().value(&typed)?)
}

/// The sides of the `Equal` an exclusion of a `type` with an index
/// states: the tuple type of the indices and of the type at them, the
/// tuple of the indices of the scrutinee and of it, and the tuple of the
/// indices the constructor gives and of its value at `fields`. O(the
/// indices).
// tidy(drops_error): a binder given its value where the driver enters it, which has no way to stop:
// the rule reads it again, and refuses or waits where it does not fit
fn indexed_sides(
    check: &mut Tokens<'_, '_>,
    exclusion: &Exclusion,
    family: luminus_rules::Telescope,
    indices: Vec<Value>,
    fields: &[Value],
    value: Value,
) -> Stopping<[Value; 3]> {
    let count = indices.len();
    let state = std::cell::RefCell::new((family, Vec::with_capacity(count)));
    let typed = luminus_checker_unification::function_drivers::tuple_type_driven(
        check,
        count + 1,
        |check, position, _| {
            let type_ = {
                let (family, bound) = &*state.borrow();
                if position < count {
                    check.checker.rules.converting().parameter(family)?
                } else {
                    check.typing().excluded_family(exclusion, bound)?
                }
            };
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.checker.rules.writing().written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| {
            if position < count {
                let mut guard = state.borrow_mut();
                let (family, bound) = &mut *guard;
                // Read by the rule again, which refuses or waits where it
                // does not fit.
                #[expect(clippy::let_underscore_must_use, reason = "the rule reads it again")]
                let _ = luminus_checker_unification::unify::give_fitted(
                    &mut check.asking(),
                    family,
                    local.into(),
                );
                bound.push(Value::from(local));
            }
            check.checker.scope.enter(None, local);
        },
    );
    let of = check.typing().value(&typed?)?;
    let mut left = indices;
    left.push(exclusion.scrutinee);
    let mut right = check.typing().excluded_indices(exclusion, fields)?;
    right.push(value);
    Ok([
        of,
        luminus_checker_unification::unify::tuple_at(&mut check.asking(), of, &left)?,
        luminus_checker_unification::unify::tuple_at(&mut check.asking(), of, &right)?,
    ])
}

/// The known `Empty`, mentioned.
pub fn empty(check: &mut Checker<'_>, node: Node) -> Stopping<Typed> {
    let empty = check.needed(
        luminus_names::role_table::Role::Empty,
        at_node(node),
        "an `Empty` the checker states",
    )?;
    luminus_checker_state::roles::role_mention(check, empty)
}
