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

use luminus_rules::terms::Class;
use luminus_rules::{Asked, BinderPart, DefaultPart, Expected, Fresh, Shape, Typed, Value};
use luminus_syntax::{Children, Expression, Node, Postfix};

use crate::asking::unify::unknown_at;
use crate::state::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::state::unknowns::Purpose;
use crate::tokens::checked::checked;
use crate::tokens::pieces::fields;
use crate::walk::call::{Callee, Entries, One, read_entries};
use crate::walk::expression::{check_against, infer};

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
    check: &mut Elaborator<'s>,
    node: Node,
) -> Elab<Option<luminus_rules::Typed>> {
    let statement = check.elaboration.statement;
    let (primary, entries): (Node, Option<Children<'s>>) = match statement.expression(node) {
        Expression::Name(_) => (node, None),
        Expression::Operand {
            primary,
            mut postfixes,
        } if matches!(statement.expression(primary), Expression::Name(_)) => {
            match (
                postfixes.next().map(|first| statement.postfix(first)),
                postfixes.next(),
            ) {
                (Some(Postfix::Call(entries)), None) => (primary, Some(entries)),
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    // Only a name that is in scope is asked what it is: any other is
    // said by the walk that reads the expression as written.
    if let Expression::Name(name) = statement.expression(primary) {
        let written = statement.token_text(name);
        let run = &check.elaboration;
        let now = run.statement_index;
        let of_file = run.own.get(written).is_some_and(|own| own.statement < now)
            || run.names.entries.contains_key(written);
        if run.find(written).is_some() || !of_file {
            return Ok(None);
        }
    }
    let subject = check.subject();
    let head = infer(check, primary)?;
    let head_type = head.type_();
    let value = check.value(&head)?;
    let weak = check.weak_head(value)?;
    if !matches!(
        crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, weak)?,
        Some((_, None))
    ) || !check.has_constructors(weak)?
    {
        return Ok(given_up(check, head));
    }
    if crate::asking::shapes::kind(check, crate::asking::shapes::Stands::AsItStands, head_type)?
        != crate::asking::shapes::Kind::FunctionType
    {
        return Ok(given_up(check, head));
    }
    let telescope = check.telescope(head_type)?;
    let signs = check.signature(&telescope)?;
    let filled = match entries {
        Some(entries) => read_entries(
            check,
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
    let mut probe = check.telescope_anew(&telescope)?;
    let mut left = Vec::new();
    for (position, sign) in signs.iter().enumerate() {
        let binder = check.parameter(&probe)?;
        let of_a_sort =
            crate::asking::shapes::kind(check, crate::asking::shapes::Stands::AsItStands, binder)?
                == crate::asking::shapes::Kind::Sort;
        match filled[position] {
            Some(_) => {}
            None if sign.asked == Asked::Written && !of_a_sort => left.push(position),
            // A parameter with a default takes it, where the fields are
            // formed.
            None if sign.asked != Asked::Written => {}
            // A type parameter is written: one left out is found as a
            // call finds it.
            None => return Ok(given_up(check, head)),
        }
        check.bind(&mut probe)?;
    }
    if left.is_empty() {
        // A bare former whose parameters each have a default is the type
        // at them: with no parameter left out it is the type itself.
        if entries.is_none() && !signs.is_empty() {
            return crate::walk::expression::call_with(
                check,
                node,
                head,
                subject,
                Vec::new(),
                None,
            )
            .map(Some);
        }
        return Ok(given_up(check, head));
    }

    let depth = check.elaboration.scope.len();
    let mut forming = Forming {
        head: Some((
            head.standing_anywhere()
                .map_err(|_| luminus_rules::Wrong::Misplaced)?,
            subject,
        )),
        telescope,
        next: 0,
        fields: 0,
        arguments: Vec::new(),
    };
    let count = left.len() + 1;
    let type_ = crate::asking::function_drivers::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            // Each field bound since stands for the parameter it was
            // made for: its binder is the entry of the scope it made.
            while forming.fields < position.min(left.len()) {
                let local = check.elaboration.scope[depth + forming.fields].local;
                forming.fields += 1;
                if let Value::Local(field) = local
                    && crate::asking::unify::give_fitted(check, &mut forming.telescope, local)
                        .is_ok()
                {
                    forming.arguments.push(Argument::Field(field));
                    forming.next += 1;
                }
            }
            // The parameters written before this field are walked where
            // they stand, under the fields before it.
            let upto = left.get(position).copied().unwrap_or(signs.len());
            while forming.next < upto {
                let expected = check.parameter_expected(&forming.telescope)?;
                let typed = match filled[forming.next] {
                    Some(entry) => check_against(check, entry, expected)?,
                    // A parameter left out that has a default takes it,
                    // read at the parameters before it; one that writes
                    // `= _` is found as a binder left out is.
                    None => match check.binder_shape(&forming.telescope)?.default {
                        luminus_rules::DefaultShape::Given(default) => {
                            crate::asking::unify::written_back(check, default, expected)?
                        }
                        _ => unknown_at(check, expected, at_node(node), Purpose::Made)?.1,
                    },
                };
                let value = check.value(&typed)?;
                crate::asking::unify::give_fitted(check, &mut forming.telescope, value)?;
                let walked = typed
                    .standing_anywhere()
                    .map_err(|_| luminus_rules::Wrong::Misplaced)?;
                forming.arguments.push(Argument::Walked(walked));
                forming.next += 1;
            }
            if position < left.len() {
                let type_ = check.parameter(&forming.telescope)?;
                let name = signs[upto].name.clone();
                let name = name.map(|name| check.check.name(&name));
                return Ok::<_, Stop>(BinderPart {
                    name,
                    mark: Some(Class::Ghost),
                    constant: false,
                    type_: check.written_typed(type_)?,
                });
            }
            // The value: the former at what was written and at the
            // fields, by the rule of a call.
            let (head, subject) = forming.head.take().ok_or(luminus_rules::Wrong::Malformed)?;
            let (head, subject) = (head, subject);
            let mut arguments = std::mem::take(&mut forming.arguments).into_iter();
            let count = signs.len();
            let applied = crate::tokens::checked::called(
                check,
                head,
                &subject,
                count,
                |check, parameter| {
                    let typed = match arguments.next() {
                        Some(Argument::Walked(walked)) => walked,
                        Some(Argument::Field(local)) => check.variable(Fresh::NEW, local)?,
                        None => return Err(luminus_rules::Wrong::ArgumentCount.into()),
                    };
                    checked(check, node, typed, parameter.expected)
                },
            )?;
            let name = Some(check.check.name("self"));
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
            check.elaboration.enter_marked(None, local, mark);
        },
    );
    let type_ = type_?;
    Ok(Some(type_))
}

/// The head of what is no some-type, walked to tell, given up: it is
/// read again as it is written. None.
fn given_up(check: &mut Elaborator<'_>, head: Typed) -> Option<Typed> {
    check.given_up(head);
    None
}

/// Whether a value of a type found is packed where a type is expected:
/// the type expected is a some-type, and the type found is a former at
/// its arguments.
pub(crate) fn packs(check: &mut Elaborator<'_>, found: Value, expected: Value) -> Elab<bool> {
    if fields(check, expected)?.is_none() {
        return Ok(false);
    }
    Ok(crate::asking::shapes::called(
        check,
        crate::asking::shapes::Stands::WhereTheStepStands,
        found,
    )?
    .is_some())
}

/// A value of the full type, packed where a some-type is expected: the
/// tuple of the parameters it leaves out, each found from the type of
/// the value, and the value.
pub(crate) fn packed(
    check: &mut Elaborator<'_>,
    node: Node,
    walked: Typed,
    expected: Expected,
) -> Elab<Typed> {
    let count = fields(check, expected.type_())?.ok_or(luminus_rules::Wrong::Malformed)?;
    through(check, node, expected, count, |check, asked| {
        checked(check, node, walked, asked)
    })
}

/// The tuple of a some-type whose value `value` writes, given the type
/// the value has there: each parameter left out is found from it.
pub(crate) fn through<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    expected: Expected,
    count: usize,
    value: impl FnOnce(&mut Elaborator<'s>, Expected) -> Elab<Typed>,
) -> Elab<Typed> {
    let mut value = Some(value);
    crate::tokens::checked::tupled(check, expected, count, |check, parameter| {
        if parameter.position + 1 < count {
            return Ok::<_, Stop>(
                unknown_at(check, parameter.expected, at_node(node), Purpose::Made)?.1,
            );
        }
        let value = value.take().ok_or(luminus_rules::Wrong::FieldCount)?;
        let typed = value(check, parameter.expected)?;
        checked(check, node, typed, parameter.expected)
    })
}

/// An address of a cell of a some-type `S` found where an address of
/// another type is expected: the address viewed at values of the
/// binders `S` leaves out (`language/memory.md`, Views), each an unknown
/// the type expected fixes. Where one is not fixed yet, the view waits on
/// it (`walk/steps.rs`, `Step::View`). An address grants nothing: a request at
/// the view takes the access to the cell there (`tokens/viewed.rs`). The part given back where the address is
/// of no some-type, or the type expected is no address, or one of a
/// some-type, or one of another former than the value's, or where the
/// two do not unify. O(the binders of `S`).
pub(crate) fn viewed(
    check: &mut Elaborator<'_>,
    node: Node,
    walked: Typed,
    expected: Expected,
) -> Elab<Result<Typed, Typed>> {
    let (Some(some), Some(wanted)) = (
        check.pointed(walked.type_())?,
        check.pointed(expected.type_())?,
    ) else {
        return Ok(Err(walked));
    };
    let Some(count) = fields(check, some)? else {
        return Ok(Err(walked));
    };
    // Viewed only where the value's former is the one asked.
    let Some(value) = check.some_value(some)? else {
        return Ok(Err(walked));
    };
    if fields(check, wanted)?.is_some() || !same_former(check, value, wanted)? {
        return Ok(Err(walked));
    }
    // The values, each an unknown of its binder's type, which the type
    // asked fixes.
    let mut values: Vec<Value> = Vec::with_capacity(count - 1);
    for _ in 1..count {
        let binder = check.view_binder(some, &values)?;
        let asked = check.as_type(binder)?;
        let value = luminus_rules::Typing::aside(check, |check| {
            let (_, typed) = unknown_at(check, asked, at_node(node), Purpose::Made)?;
            let value = check.value(&typed)?;
            check.given_up(typed);
            Ok::<_, Stop>(value)
        })?;
        values.push(value);
    }
    let value_type = check.view_binder(some, &values)?;
    if crate::asking::unify::fit(check, value_type, wanted).is_err() {
        return Ok(Err(walked));
    }
    view_at(check, node, walked, expected, values).map(Ok)
}

/// The view of the address `walked` at `values`, once each is known:
/// where one is still an unknown, the view waits on it.
pub(crate) fn view_at(
    check: &mut Elaborator<'_>,
    node: Node,
    walked: Typed,
    expected: Expected,
    values: Vec<Value>,
) -> Elab<Typed> {
    for &value in &values {
        let value = check.read_through(value)?;
        if let (Shape::Unknown { unknown, .. }, _) = check.shape(value)? {
            let step = crate::walk::steps::Step::View {
                node,
                value: walked,
                expected,
                values,
            };
            return crate::tokens::waiting::postpone(
                check,
                step,
                Some(expected),
                unknown,
                at_node(node),
            );
        }
    }
    let Some(some) = check.pointed(walked.type_())? else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let value_type = check.view_binder(some, &values)?;
    let pointer = crate::tokens::memory_value(
        check,
        crate::source::role_table::Role::Pointer,
        &[value_type],
    )?
    .ok_or(luminus_rules::Wrong::Malformed)?;
    let step = check.view(Fresh::NEW, walked, values.len())?;
    let typed = crate::asking::parts::driven(check, step, |check, part, _| match part {
        luminus_rules::ViewPart::Value(position) => {
            let value = *values
                .get(position)
                .ok_or(luminus_rules::Wrong::Malformed)?;
            Ok(check.written_typed(value)?)
        }
        luminus_rules::ViewPart::Type => Ok(check.written_typed(pointer)?),
    })?;
    checked(check, node, typed, expected)
}

/// Whether two types are of one former at their weak heads.
fn same_former(check: &mut Elaborator<'_>, one: Value, other: Value) -> Elab<bool> {
    Ok(
        match (
            crate::asking::shapes::called(
                check,
                crate::asking::shapes::Stands::WhereTheStepStands,
                one,
            )?,
            crate::asking::shapes::called(
                check,
                crate::asking::shapes::Stands::WhereTheStepStands,
                other,
            )?,
        ) {
            (Some((one, _)), Some((other, _))) => crate::asking::shapes::same_member(&one, &other),
            _ => false,
        },
    )
}

/// The some-type the cell of a local of type `held` is at
/// (`language/memory.md`, A local with an address): a `type` applied, with
/// its positional value parameters left out, but each its layout reads,
/// told by whether the some-type that leaves it out alone has a layout.
/// The some-type, and the arguments it left out, in order; none where it
/// leaves none out. O(the parameters) layouts of the type.
pub(crate) fn of_cell(
    check: &mut Elaborator<'_>,
    held: Value,
) -> Elab<Option<(Value, Vec<Value>)>> {
    let weak = check.weak_head(held)?;
    if !matches!(
        crate::asking::shapes::called(
            check,
            crate::asking::shapes::Stands::WhereTheStepStands,
            weak
        )?,
        Some((_, Some(_)))
    ) || !check.has_constructors(weak)?
    {
        return Ok(None);
    }
    let Some((former, arguments)) = check.application(weak)? else {
        return Ok(None);
    };
    let Some(former_type) = check.type_of_value(former)? else {
        return Ok(None);
    };
    let telescope = check.telescope(former_type)?;
    let signs = check.signature(&telescope)?;
    if signs.len() != arguments.len() {
        return Ok(None);
    }
    let mut probe = check.telescope_anew(&telescope)?;
    let mut candidates = Vec::new();
    for (position, sign) in signs.iter().enumerate() {
        let binder = check.parameter(&probe)?;
        let of_a_sort = crate::asking::shapes::kind(
            check,
            crate::asking::shapes::Stands::WhereTheStepStands,
            binder,
        )? == crate::asking::shapes::Kind::Sort;
        if sign.asked == Asked::Written && !of_a_sort {
            candidates.push(position);
        }
        crate::asking::unify::give_fitted(check, &mut probe, arguments[position])?;
    }
    let mut left = Vec::new();
    for position in candidates {
        let alone = left_out(check, former, &telescope, &arguments, &[position])?;
        let Some(call) = crate::tokens::memory_value(
            check,
            crate::source::role_table::Role::LayoutOf,
            &[alone],
        )?
        else {
            return Ok(None);
        };
        if check.lays_out(call)? == Some(true) {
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
fn left_out(
    check: &mut Elaborator<'_>,
    former: Value,
    telescope: &luminus_rules::Telescope,
    arguments: &[Value],
    left: &[usize],
) -> Elab<Value> {
    struct Walk {
        telescope: luminus_rules::Telescope,
        values: Vec<Value>,
    }
    let walk = std::cell::RefCell::new(Walk {
        telescope: check.telescope_anew(telescope)?,
        values: Vec::with_capacity(arguments.len()),
    });
    // The arguments given before `upto`, each at its binder.
    let given_upto = |check: &mut Elaborator<'_>, upto: usize| -> Elab<()> {
        let mut walk = walk.borrow_mut();
        while walk.values.len() < upto {
            let value = arguments[walk.values.len()];
            crate::asking::unify::give_fitted(check, &mut walk.telescope, value)?;
            walk.values.push(value);
        }
        Ok(())
    };
    let count = left.len() + 1;
    let typed = crate::asking::function_drivers::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            if position < left.len() {
                given_upto(check, left[position])?;
                let type_ = check.parameter(&walk.borrow().telescope)?;
                return Ok::<_, Stop>(BinderPart {
                    name: None,
                    mark: Some(Class::Ghost),
                    constant: false,
                    type_: check.written_typed(type_)?,
                });
            }
            given_upto(check, arguments.len())?;
            let values = walk.borrow().values.clone();
            let (value, _) = crate::asking::unify::applied(
                check,
                luminus_rules::Callee::Value(former),
                &values,
            )?;
            let name = Some(check.check.name("self"));
            Ok(BinderPart {
                name,
                mark: None,
                constant: false,
                type_: check.written_typed(value)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, variable| {
            if position < left.len() {
                let mut walk = walk.borrow_mut();
                let _ = crate::asking::unify::give_fitted(check, &mut walk.telescope, variable);
                walk.values.push(variable);
                check
                    .elaboration
                    .enter_marked(None, variable, Some(Class::Ghost));
            }
        },
    );
    Ok(check.value(&typed?)?)
}
