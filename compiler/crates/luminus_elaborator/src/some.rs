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

use std::cell::RefCell;

use luminus_kernel::{Asked, BinderPart, DefaultPart, Expected, Fresh, Shape, Typed, Value};
use luminus_syntax::{Children, Expression, Node, Postfix};
use luminus_terms::{Class, Term, Unknown};

use crate::call::{Callee, Entries, read_entries};
use crate::elaboration::Role;
use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{check_against, checked, infer, parts, unknown_at, write_back};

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
    /// The binders of the former, those before `next` given.
    telescope: luminus_kernel::Telescope,
    next: usize,
    /// The argument for each binder given: a term and the depth it was
    /// written at, or the level of the field that stands for it.
    arguments: Vec<Result<(Term, u32), u32>>,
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
    let head_depth = check.run().writer.depth();
    let (head, head_type) = parts(&infer(check, primary)?);
    let environment = check.run().writer.environment_now();
    let value = check.evaluate(head, environment)?;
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
            false,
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
        return Ok(None);
    }

    let depth = check.run().scope.len();
    let forming = RefCell::new(Forming {
        telescope,
        next: 0,
        arguments: Vec::new(),
    });
    let count = left.len() + 1;
    let type_ = check.tuple_type(
        Fresh::NEW,
        count,
        |check, position, inside| {
            let mut forming = forming.borrow_mut();
            // The parameters written before this field are walked where
            // they stand, under the fields before it.
            let upto = left.get(position).copied().unwrap_or(signs.len());
            while forming.next < upto {
                let expected = check.parameter(&forming.telescope)?;
                let made = check.run().writer.depth();
                let term = match filled[forming.next] {
                    Some(entry) => check_against(check, entry, check.expecting(expected))?.term(),
                    // A parameter left out that has a default takes it,
                    // read at the parameters before it; one that writes
                    // `= _` is found as a binder left out is.
                    None => match check.binder_shape(&forming.telescope)?.default {
                        luminus_kernel::DefaultShape::Given(default) => write_back(check, default)?,
                        _ => {
                            let asked = check.expecting(expected);
                            unknown_at(check, asked, at_node(node), Role::Made)?
                                .1
                                .term()
                        }
                    },
                };
                let value = check.argument(term, inside)?;
                check.give(&mut forming.telescope, value)?;
                forming.arguments.push(Ok((term, made)));
                forming.next += 1;
            }
            if position < left.len() {
                let type_ = check.parameter(&forming.telescope)?;
                let name = signs[upto].name.clone();
                let name = name.map(|name| check.run_mut().writer.name(&name));
                return Ok::<_, Stop>(BinderPart {
                    name,
                    mark: Some(Class::Ghost),
                    type_: check.written_typed(type_)?,
                });
            }
            // The value: the former at what was written and at the
            // fields.
            let run = check.run_mut();
            let mut terms = Vec::with_capacity(forming.arguments.len());
            for argument in &forming.arguments {
                terms.push(match *argument {
                    Ok((term, made)) => run.raised(term, made),
                    Err(level) => run.writer.raw().at(level),
                });
            }
            let head = run.raised(head, head_depth);
            let applied = run.writer.raw().application(head, &terms);
            let name = Some(check.run_mut().writer.name("self"));
            Ok(BinderPart {
                name,
                mark: None,
                type_: check.infer(applied, inside)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| {
            let mut forming = forming.borrow_mut();
            let mark = (position < left.len()).then_some(Class::Ghost);
            let run = check.run_mut();
            let level = run.scope.len() as u32;
            run.enter_marked(None, local, mark);
            if position < left.len() && check.give(&mut forming.telescope, local).is_ok() {
                forming.arguments.push(Err(level));
                forming.next += 1;
            }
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
    typed: Typed<Unknown>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let count = fields(check, expected.type_())?.ok_or(luminus_kernel::Wrong::Malformed)?;
    through(check, node, expected, count, |check, asked| {
        checked(check, node, typed, asked)
    })
}

/// The tuple of a some-type whose value `value` writes, given the type
/// the value has there: each parameter left out is found from it.
pub(crate) fn through<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Expected<Unknown>,
    count: usize,
    value: impl FnOnce(&mut Ck<'s>, Expected<Unknown>) -> Elab<Typed<Unknown>>,
) -> Elab<Typed<Unknown>> {
    let mut value = Some(value);
    check.tuple(Fresh::NEW, expected, count, |check, parameter| {
        if parameter.position + 1 < count {
            return Ok::<_, Stop>(
                unknown_at(check, parameter.expected, at_node(node), Role::Made)?.1,
            );
        }
        let value = value.take().ok_or(luminus_kernel::Wrong::FieldCount)?;
        let typed = value(check, parameter.expected)?;
        checked(check, node, typed, parameter.expected)
    })
}
