//! Some value of a type (`language/syntax.md`, Some value of a type;
//! Tuple types): a `type` written with value parameters left out is the
//! tuple type of those parameters, as erased fields in order, then the
//! value in a field named `self`.
//!
//! The kernel has nothing for it: the type is a tuple type, packing a
//! value is building that tuple, and a path, a pattern or a constructor
//! that reaches the value is a projection. So what is here is how the
//! source is read: where a some-type is formed, where a value is packed,
//! and where a reading goes through to the value.
//!
//! Time: forming one costs the binders of its former, and packing and
//! going through cost the fields of the tuple.

use luminus_kernel::{Asked, BinderPart, DefaultPart, Expected, Fresh, Shape, Typed, Value};
use luminus_syntax::{Children, Expression, Node, Postfix};
use luminus_terms::{Class, Unknown};

use crate::call::{Callee, Entries, One, read_entries};
use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{check_against, checked, infer, unknown_at};
use crate::unknowns::Purpose;

/// How many fields a type has where it is a some-type: a tuple type
/// whose last field is `self`.
pub(crate) fn fields(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<usize>> {
    let weak = check.weak_head(type_)?;
    let (Shape::TupleType, weak) = check.shape(weak)? else {
        return Ok(None);
    };
    let telescope = check.open(weak)?;
    let signs = check.signature(&telescope)?;
    Ok(signs
        .last()
        .is_some_and(|last| last.name.as_deref() == Some("self"))
        .then_some(signs.len()))
}

/// What the walk of a some-type keeps between the steps of its rule.
struct Forming {
    /// The former and the subject its walk was, until the field that
    /// applies it.
    head: Option<(luminus_kernel::Walked<Unknown>, luminus_kernel::KeptSubject)>,
    /// The binders of the former, those before `next` given.
    telescope: luminus_kernel::Telescope,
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
    Walked(luminus_kernel::Walked<Unknown>),
    /// A parameter left out: the field that stands for it.
    Field(luminus_kernel::Local<Unknown>),
}

/// The some-type an expression is, where it stands as a type: the former
/// of a `type`, bare or applied, that leaves a value parameter out. None
/// for any other expression, which is then read as it is written.
pub(crate) fn formed<'s>(
    check: &mut Ck<'s>,
    node: Node,
) -> Elab<Option<luminus_kernel::Typed<Unknown>>> {
    let statement = check.run().statement;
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
        let run = check.run();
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
    if !matches!(check.shape(weak)?, (Shape::Rigid(_, None), _)) || !check.has_constructors(weak)? {
        return Ok(None);
    }
    let weak_type = check.weak_head(head_type)?;
    let (Shape::FunctionType, _) = check.shape(weak_type)? else {
        return Ok(None);
    };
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
    let mut probe = telescope;
    let mut left = Vec::new();
    for (position, sign) in signs.iter().enumerate() {
        let binder = check.parameter(&probe)?;
        let weak = check.weak_head(binder)?;
        let of_a_sort = matches!(check.shape(weak)?, (Shape::Sort(..), _));
        match filled[position] {
            Some(_) => {}
            None if sign.asked == Asked::Written && !of_a_sort => left.push(position),
            // A parameter with a default takes it, where the fields are
            // formed.
            None if sign.asked != Asked::Written => {}
            // A type parameter is written: one left out is found as a
            // call finds it.
            None => return Ok(None),
        }
        check.bind(&mut probe)?;
    }
    if left.is_empty() {
        // A bare former whose parameters each have a default is the type
        // at them: with no parameter left out it is the type itself.
        if entries.is_none() && !signs.is_empty() {
            return crate::expression::call_with(check, node, head, subject, Vec::new(), None)
                .map(Some);
        }
        return Ok(None);
    }

    let depth = check.run().scope.len();
    let mut forming = Forming {
        head: Some((
            head.walked()
                .map_err(|_| luminus_kernel::Wrong::Misplaced)?,
            subject.kept(),
        )),
        telescope,
        next: 0,
        fields: 0,
        arguments: Vec::new(),
    };
    let count = left.len() + 1;
    let type_ = crate::signatures::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            // Each field bound since stands for the parameter it was
            // made for: its binder is the entry of the scope it made.
            while forming.fields < position.min(left.len()) {
                let local = check.run().scope[depth + forming.fields].local;
                forming.fields += 1;
                if let Value::Local(field) = local
                    && crate::unify::give_fitted(check, &mut forming.telescope, local).is_ok()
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
                        luminus_kernel::DefaultShape::Given(default) => {
                            crate::unify::written_back(check, default, expected)?
                        }
                        _ => unknown_at(check, expected, at_node(node), Purpose::Made)?.1,
                    },
                };
                let value = check.value(&typed)?;
                crate::unify::give_fitted(check, &mut forming.telescope, value)?;
                let walked = typed
                    .walked()
                    .map_err(|_| luminus_kernel::Wrong::Misplaced)?;
                forming.arguments.push(Argument::Walked(walked));
                forming.next += 1;
            }
            if position < left.len() {
                let type_ = check.parameter(&forming.telescope)?;
                let name = signs[upto].name.clone();
                let name = name.map(|name| check.run_mut().writer.name(&name));
                return Ok::<_, Stop>(BinderPart {
                    name,
                    mark: Some(Class::Ghost),
                    constant: false,
                    type_: check.written_typed(type_)?,
                });
            }
            // The value: the former at what was written and at the
            // fields, by the rule of a call.
            let (head, subject) = forming
                .head
                .take()
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            let (head, subject) = (head.part(), subject.subject());
            let mut arguments = std::mem::take(&mut forming.arguments).into_iter();
            let count = signs.len();
            let applied = crate::call::called(check, head, &subject, count, |check, parameter| {
                let typed = match arguments.next() {
                    Some(Argument::Walked(walked)) => walked.part(),
                    Some(Argument::Field(local)) => check.variable(Fresh::NEW, local)?,
                    None => return Err(luminus_kernel::Wrong::ArgumentCount.into()),
                };
                checked(check, node, typed, parameter.expected)
            })?;
            let name = Some(check.run_mut().writer.name("self"));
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
            check.run_mut().enter_marked(None, local, mark);
        },
    );
    check.run_mut().leave(depth);
    let type_ = type_?;
    Ok(Some(type_))
}

/// Whether a value of a type found is packed where a type is expected:
/// the type expected is a some-type, and the type found is a former at
/// its arguments.
pub(crate) fn packs(
    check: &mut Ck<'_>,
    found: Value<Unknown>,
    expected: Value<Unknown>,
) -> Elab<bool> {
    if fields(check, expected)?.is_none() {
        return Ok(false);
    }
    let weak = check.weak_head(found)?;
    Ok(matches!(check.shape(weak)?, (Shape::Rigid(..), _)))
}

/// A value of the full type, packed where a some-type is expected: the
/// tuple of the parameters it leaves out, each found from the type of
/// the value, and the value.
pub(crate) fn packed(
    check: &mut Ck<'_>,
    node: Node,
    walked: luminus_kernel::Walked<Unknown>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let count = fields(check, expected.type_())?.ok_or(luminus_kernel::Wrong::Malformed)?;
    through(check, node, expected, count, |check, asked| {
        checked(check, node, walked.part(), asked)
    })
}

/// The tuple of a some-type whose value `value` writes, given the type
/// the value has there: each parameter left out is found from it.
pub(crate) fn through<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Expected<Unknown>,
    count: usize,
    value: impl FnOnce(&mut Ck<'s>, Expected<Unknown>) -> Elab<Typed<Unknown>> + Send,
) -> Elab<Typed<Unknown>> {
    let mut value = Some(value);
    crate::call::tupled(check, expected, count, |check, parameter| {
        if parameter.position + 1 < count {
            return Ok::<_, Stop>(
                unknown_at(check, parameter.expected, at_node(node), Purpose::Made)?.1,
            );
        }
        let value = value.take().ok_or(luminus_kernel::Wrong::FieldCount)?;
        let typed = value(check, parameter.expected)?;
        checked(check, node, typed, parameter.expected)
    })
}
