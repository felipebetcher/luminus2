//! Some value of a type (`language/syntax.md`, Some value of a type;
//! Tuple types): a `type` written with value parameters left out is the
//! tuple type of those parameters, as erased fields in order, then the
//! value, named `self` where it is written; a some-type is told by its
//! shape alone (`Check::some_type`), not by that name.
//!
//! The rules have nothing for it: the type is a tuple type, packing a
//! value is building that tuple, and a path, a pattern or a constructor
//! that reaches the value is a projection. So what is here is how the
//! source is read: where a some-type is formed, where a value is packed,
//! and where a reading goes through to the value.
//!
//! Time: forming one costs the binders of its former, and packing and
//! going through cost the fields of the tuple.

use crate::calls::entries::{Callee, Entries, One, read_entries};
use crate::walk::entries::{check_against, infer};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, Node};
use luminus_checker_state::checker::{
    Answered as _, Reading as _, Stop, Stopping, node as at_node,
};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_tokens::call::called::through;
use luminus_checker_tokens::call::checked::checked;
use luminus_checker_tokens::moves::mend::pieces::fields;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::unify::unknown_at;
use luminus_checker_unification::view::HoldsAsking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::terms::Class;
use luminus_rules::{Asked, BinderPart, DefaultPart, Expected, Fresh, Typed, Value};

/// What the walk of a some-type keeps between the steps of its rule.
struct Forming {
    /// The former and the subject its walk was, until the field that
    /// applies it.
    head: Option<(Typed, luminus_rules::Subject)>,
    /// The binders of the former, those before `next` given.
    telescope: luminus_rules::Telescope,
    next: usize,
    /// How many fields given their binder.
    fields: usize,
    /// The argument for each binder given: the part walked for it, or
    /// the field that stands for it.
    arguments: Vec<Argument>,
}

/// An argument of the former of a some-type.
enum Argument {
    /// A parameter written, a default, or a `_`, walked where nothing is
    /// counted.
    Walked(Typed),
    /// A parameter left out: the field that stands for it.
    Field(luminus_rules::Local),
}

/// The some-type an expression is, where it stands as a type: the former
/// of a `type`, bare or applied, that leaves a value parameter out. None
/// for any other expression, which is then read as it is written.
pub(crate) fn formed<'s>(
    check: &mut Walking<'s>,
    node: Node,
) -> Stopping<Option<luminus_rules::Typed>> {
    let statement = check.checker.here.statement();
    let (primary, entries): (Node, Option<Children<'s>>) = match statement.called_once(node) {
        Some((primary, entries)) if statement.expression(primary).name().is_some() => {
            (primary, Some(entries))
        }
        Some(_) => return Ok(None),
        None if statement.expression(node).name().is_some() => (node, None),
        None => return Ok(None),
    };
    // Only a name that is in scope is asked what it is: any other is
    // said by the walk that reads the expression as written.
    if let Some(name) = statement.expression(primary).name() {
        let written = statement.text(name);
        let now = check.checker.here.statement_index();
        let of_file = check
            .checker
            .members
            .own()
            .get(written)
            .is_some_and(|own| own.statement < now)
            || check
                .checker
                .members
                .names()
                .entries()
                .contains_key(written);
        if check.checker.scope.find(written).is_some() || !of_file {
            return Ok(None);
        }
    }
    let subject = check.checker.rules.counting().subject();
    let head = infer(check, primary)?;
    let head_type = head.type_();
    let value = check.typing().value(&head)?;
    let weak = check.checker.rules.converting().weak_head(value)?;
    if !matches!(
        luminus_checker_unification::shapes::called(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::AsItStands,
            weak
        )?,
        Some((_, None))
    ) || !check.typing().has_constructors(weak)?
    {
        return Ok(given_up(&mut check.checker.rules, head));
    }
    if luminus_checker_unification::shapes::kind(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        head_type,
    )? != luminus_checker_unification::shapes::Kind::FunctionType
    {
        return Ok(given_up(&mut check.checker.rules, head));
    }
    let telescope = check.checker.rules.converting().telescope(head_type)?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let filled = match entries {
        Some(entries) => read_entries(
            &mut check.checker,
            node,
            entries,
            &signs,
            Callee::Erased,
            Entries::Values,
            One::ByPlace,
        )?,
        None => vec![None; signs.len()],
    };
    // The binders left out that are value parameters, by the type each
    // has under variables for those before it.
    let mut probe = check.typing().telescope_anew(&telescope)?;
    let mut left = Vec::new();
    for (position, sign) in signs.iter().enumerate() {
        let binder = check.checker.rules.converting().parameter(&probe)?;
        let of_a_sort = luminus_checker_unification::shapes::kind(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::AsItStands,
            binder,
        )? == luminus_checker_unification::shapes::Kind::Sort;
        match filled[position] {
            Some(_) => {}
            None if sign.asked == Asked::Written && !of_a_sort => left.push(position),
            // A parameter with a default takes it, where the fields are
            // formed.
            None if sign.asked != Asked::Written => {}
            // A type parameter is written: one left out is found as a
            // call finds it.
            None => return Ok(given_up(&mut check.checker.rules, head)),
        }
        check.checker.rules.converting().bind(&mut probe)?;
    }
    if left.is_empty() {
        // A bare former whose parameters each have a default is the type
        // at them: with no parameter left out it is the type itself.
        if entries.is_none() && !signs.is_empty() {
            return crate::calls::written::call_with(check, node, head, subject, Vec::new(), None)
                .map(Some);
        }
        return Ok(given_up(&mut check.checker.rules, head));
    }

    let depth = check.checker.scope.entries().len();
    let mut forming = Forming {
        head: Some((
            head.standing_anywhere()
                .answer()
                .ok_or(luminus_rules::Wrong::Misplaced)?,
            subject,
        )),
        telescope,
        next: 0,
        fields: 0,
        arguments: Vec::new(),
    };
    let count = left.len() + 1;
    let type_ = luminus_checker_unification::function_drivers::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            // Each field bound since stands for the parameter it was
            // made for: its binder is the entry of the scope it made.
            while forming.fields < position.min(left.len()) {
                let local = check.checker.scope.entries()[depth + forming.fields].local;
                forming.fields += 1;
                if luminus_checker_unification::unify::give_fitted(
                    &mut check.asking(),
                    &mut forming.telescope,
                    local.into(),
                )
                .refused_as_none()?
                .is_some()
                {
                    forming.arguments.push(Argument::Field(local));
                    forming.next += 1;
                }
            }
            // The parameters written before this field are walked where
            // they stand, under the fields before it.
            let upto = left.get(position).copied().unwrap_or(signs.len());
            while forming.next < upto {
                let expected = check.typing().parameter_expected(&forming.telescope)?;
                let typed = match filled[forming.next] {
                    Some(entry) => check_against(check, entry, expected)?,
                    // A parameter left out that has a default takes it,
                    // read at the parameters before it; one that writes
                    // `= _` is found as a binder left out is.
                    None => match check.typing().binder_shape(&forming.telescope)?.default {
                        luminus_rules::DefaultShape::Given(default) => {
                            luminus_checker_unification::unify::written_back(
                                &mut check.asking(),
                                default,
                                expected,
                            )?
                        }
                        luminus_rules::DefaultShape::Written
                        | luminus_rules::DefaultShape::Found => {
                            unknown_at(check.checker(), expected, at_node(node), Purpose::Made)?.1
                        }
                    },
                };
                let value = check.typing().value(&typed)?;
                luminus_checker_unification::unify::give_fitted(
                    &mut check.asking(),
                    &mut forming.telescope,
                    value,
                )?;
                let walked = typed
                    .standing_anywhere()
                    .answer()
                    .ok_or(luminus_rules::Wrong::Misplaced)?;
                forming.arguments.push(Argument::Walked(walked));
                forming.next += 1;
            }
            if position < left.len() {
                let type_ = check
                    .checker
                    .rules
                    .converting()
                    .parameter(&forming.telescope)?;
                let name = signs[upto].name.clone();
                let name = name.map(|name| check.checker.rules.name(&name));
                return Ok::<_, Stop>(BinderPart {
                    name,
                    mark: Some(Class::Ghost),
                    constant: false,
                    type_: check.checker.rules.writing().written_typed(type_)?,
                });
            }
            // The value: the former at what was written and at the
            // fields, by the rule of a call.
            let (head, subject) = forming
                .head
                .take()
                .ok_or(luminus_rules::Wrong::malformed())?;
            let (head, subject) = (head, subject);
            let mut arguments = std::mem::take(&mut forming.arguments).into_iter();
            let count = signs.len();
            let applied = luminus_checker_tokens::call::checked::called(
                check,
                head,
                &subject,
                count,
                |check, parameter| {
                    let typed = match arguments.next() {
                        Some(Argument::Walked(walked)) => walked,
                        Some(Argument::Field(local)) => {
                            check.typing().variable(Fresh::NEW, local)?
                        }
                        None => return Err(luminus_rules::Wrong::ArgumentCount.into()),
                    };
                    checked(&mut check.tokens(), node, typed, parameter.expected)
                },
            )?;
            let name = Some(check.checker.rules.name("self"));
            Ok(BinderPart {
                name,
                mark: None,
                constant: false,
                type_: applied,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| {
            let mark = (position < left.len()).then_some(Class::Ghost);
            check.checker.scope.enter_marked(None, local, mark);
        },
    );
    let type_ = type_?;
    Ok(Some(type_))
}

/// The head of what is no some-type, walked to tell, given up: it is
/// read again as it is written. None.
fn given_up(rules: &mut luminus_rules::Check<'_>, head: Typed) -> Option<Typed> {
    rules.typing().given_up(head);
    None
}

/// Whether a value of a type found is packed where a type is expected:
/// the type expected is a some-type, and the type found is a former at
/// its arguments.
pub(crate) fn packs(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    found: Value,
    expected: Value,
) -> Stopping<bool> {
    if fields(check.checker(), expected)?.is_none() {
        return Ok(false);
    }
    Ok(luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::WhereTheStepStands,
        found,
    )?
    .is_some())
}

/// A value of the full type, packed where a some-type is expected: the
/// tuple of the parameters it leaves out, each found from the type of
/// the value, and the value.
pub(crate) fn packed(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    node: Node,
    walked: Typed,
    expected: Expected,
) -> Stopping<Typed> {
    let count =
        fields(check.checker(), expected.type_())?.ok_or(luminus_rules::Wrong::malformed())?;
    through(check, node, expected, count, |check, asked| {
        checked(&mut check.tokens(), node, walked, asked)
    })
}

/// The some-type the cell of a local of type `held` is at
/// (`language/memory.md`, A local with an address): a `type` applied, with
/// its positional value parameters left out, but each its layout reads,
/// told by whether the some-type that leaves it out alone has a layout.
/// The some-type, and the arguments it left out, in order; none where it
/// leaves none out. O(the parameters) layouts of the type.
pub(crate) fn of_cell(
    check: &mut Walking<'_>,
    held: Value,
) -> Stopping<Option<(Value, Vec<Value>)>> {
    let weak = check.checker.rules.converting().weak_head(held)?;
    if !matches!(
        luminus_checker_unification::shapes::called(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::WhereTheStepStands,
            weak
        )?,
        Some((_, Some(_)))
    ) || !check.typing().has_constructors(weak)?
    {
        return Ok(None);
    }
    let Some((former, arguments)) = check.typing().application(weak)? else {
        return Ok(None);
    };
    let Some(former_type) = check.typing().type_of_value(former)? else {
        return Ok(None);
    };
    let telescope = check.checker.rules.converting().telescope(former_type)?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    if signs.len() != arguments.len() {
        return Ok(None);
    }
    let mut probe = check.typing().telescope_anew(&telescope)?;
    let mut candidates = Vec::new();
    for (position, sign) in signs.iter().enumerate() {
        let binder = check.checker.rules.converting().parameter(&probe)?;
        let of_a_sort = luminus_checker_unification::shapes::kind(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::WhereTheStepStands,
            binder,
        )? == luminus_checker_unification::shapes::Kind::Sort;
        if sign.asked == Asked::Written && !of_a_sort {
            candidates.push(position);
        }
        luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut probe,
            arguments[position],
        )?;
    }
    let mut left = Vec::new();
    for position in candidates {
        let alone = left_out(check, former, &telescope, &arguments, &[position])?;
        let Some(call) = luminus_checker_unification::library::offered_applied(
            &mut check.asking(),
            luminus_names::role_table::Role::LayoutOf,
            &[alone],
        )?
        else {
            return Ok(None);
        };
        if luminus_rules::lays_out(&mut check.checker.rules.converting(), call)? == Some(true) {
            left.push(position);
        }
    }
    if left.is_empty() {
        return Ok(None);
    }
    let some = left_out(check, former, &telescope, &arguments, &left)?;
    Ok(Some((
        some,
        left.iter().map(|&position| arguments[position]).collect(),
    )))
}

/// The some-type of `former` at `arguments` with those at the positions
/// `left` left out, each an erased field in order, then the value,
/// written through the rule of a tuple type. O(the parameters).
// tidy(drops_error): a binder given its value where the driver enters it, which has no way to stop:
// the rule reads it again, and refuses or waits where it does not fit
fn left_out(
    check: &mut Walking<'_>,
    former: Value,
    telescope: &luminus_rules::Telescope,
    arguments: &[Value],
    left: &[usize],
) -> Stopping<Value> {
    struct Walk {
        telescope: luminus_rules::Telescope,
        values: Vec<Value>,
    }
    let walk = std::cell::RefCell::new(Walk {
        telescope: check.typing().telescope_anew(telescope)?,
        values: Vec::with_capacity(arguments.len()),
    });
    // The arguments given before `upto`, each at its binder.
    let given_upto = |check: &mut Walking<'_>, upto: usize| -> Stopping<()> {
        let mut walk = walk.borrow_mut();
        while walk.values.len() < upto {
            let value = arguments[walk.values.len()];
            luminus_checker_unification::unify::give_fitted(
                &mut check.asking(),
                &mut walk.telescope,
                value,
            )?;
            walk.values.push(value);
        }
        Ok(())
    };
    let count = left.len() + 1;
    let typed = luminus_checker_unification::function_drivers::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            if position < left.len() {
                given_upto(check, left[position])?;
                let type_ = check
                    .checker
                    .rules
                    .converting()
                    .parameter(&walk.borrow().telescope)?;
                return Ok::<_, Stop>(BinderPart {
                    name: None,
                    mark: Some(Class::Ghost),
                    constant: false,
                    type_: check.checker.rules.writing().written_typed(type_)?,
                });
            }
            given_upto(check, arguments.len())?;
            let values = walk.borrow().values.clone();
            let (value, _) = luminus_checker_unification::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Value(former),
                &values,
            )?;
            let name = Some(check.checker.rules.name("self"));
            Ok(BinderPart {
                name,
                mark: None,
                constant: false,
                type_: check.checker.rules.writing().written_typed(value)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, variable| {
            if position < left.len() {
                let mut walk = walk.borrow_mut();
                // Read by the rule again, which refuses or waits where it
                // does not fit.
                #[expect(clippy::let_underscore_must_use, reason = "the rule reads it again")]
                let _ = luminus_checker_unification::unify::give_fitted(
                    &mut check.asking(),
                    &mut walk.telescope,
                    variable.into(),
                );
                walk.values.push(variable.into());
                check
                    .checker
                    .scope
                    .enter_marked(None, variable, Some(Class::Ghost));
            }
        },
    );
    Ok(check.typing().value(&typed?)?)
}
