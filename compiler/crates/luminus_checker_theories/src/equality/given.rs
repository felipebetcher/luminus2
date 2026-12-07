//! The hypotheses decided equality is given: an equation, a difference,
//! a record of them by its fields, and the constructors a default branch
//! excludes (`exclusion`), each read into the closure as what it states.
//! And whether the closure holds a node equal to a value already
//! (`holds_equal`), which the rules with a condition ask.
//!
//! Time: O(the hypotheses and the fields of their records), each read
//! as `reading.rs` says; `holds_equal` O(the arguments of the call).
//! Space: the facts read.

use super::*;

/// Whether the closure holds a node equal to a value already, read
/// without making a node: the value of a node, or a call of a head the
/// reader read whose arguments are values of nodes, found by its
/// signature (`Closure::congruent_call`). No where the value is none of
/// those, which says nothing: what is not read here is no node yet.
/// O(the arguments of the call).
// tidy(decides shape): decided equality: a call as written, rigid or waiting
pub(crate) fn holds_equal(
    rules: &mut luminus_rules::Check<'_>,
    reader: &Reader,
    node: Node,
    value: Value,
    nodes: &Map<Value, Node>,
) -> Stopping<bool> {
    let value = rules.converting().force(value)?;
    if let Some(&other) = nodes.get(&value) {
        return Ok(reader.closure.equal(node, other));
    }
    let (shape, _) = rules.typing().shape(value)?;
    let applied = match shape.member_applied() {
        Some((mentioned, arguments)) => Some((mentioned.block, mentioned.member, arguments)),
        None => match shape {
            Shape::Neutral(neutral) => called(&*rules, neutral)
                .map(|(block, member, arguments)| (block, member, Some(arguments))),
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..) => None,
        },
    };
    let Some((block, member, Some(arguments))) = applied else {
        return Ok(false);
    };
    let key = (
        block.map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        member,
    );
    let Some(heads) = reader.heads.get(&key) else {
        return Ok(false);
    };
    let mut argument_nodes = Vec::with_capacity(arguments.count() as usize);
    for position in 0..arguments.count() {
        let argument = rules.converting().argument_at(arguments, position)?;
        let argument = rules.converting().force(argument)?;
        let Some(&argument) = nodes.get(&argument) else {
            return Ok(false);
        };
        argument_nodes.push(argument);
    }
    // A constructor of a `type` with an index has a head for each run of
    // indices: a call of any of them at those arguments is the value.
    Ok(heads.iter().any(|&(_, head)| {
        head.and_then(|head| reader.closure.congruent_call(head, &argument_nodes))
            .is_some_and(|other| reader.closure.equal(node, other))
    }))
}

/// Gives the closure a hypothesis that is an equation or a difference.
pub(crate) fn given(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    proof: Value,
    type_: Value,
) -> Stopping<()> {
    given_after(check, reader, (proof, type_), false)
}

/// Gives the closure an instance of a rule with a condition, an
/// equation whose proof names the steps that prove its conditions.
pub(crate) fn instance_given(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    proof: Value,
    type_: Value,
) -> Stopping<()> {
    given_after(check, reader, (proof, type_), true)
}

/// Gives the closure a hypothesis, saying whether its proof names a step
/// of the proof of the goal (`Given::after_steps`).
// tidy(ends): the fields of a record of facts, where a record met again on the way down is not
// entered
fn given_after(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    (proof, type_): (Value, Value),
    after_steps: bool,
) -> Stopping<()> {
    // A record of facts is read by its fields, each a record met once on
    // the way down: a hypothesis that is a proposition is in scope whole,
    // and a lemma of several facts gives one.
    let mut work = vec![(proof, type_, Vec::new())];
    while let Some((proof, type_, inside)) = work.pop() {
        if check
            .checker
            .rules
            .converting()
            .unknown_read(type_, &[])?
            .is_some()
        {
            continue;
        }
        if let Some([of, left, right]) = check.checker.rules.converting().equal_sides(type_)? {
            let left = intern(check, reader, left, of)?;
            let right = intern(check, reader, right, of)?;
            if left != right {
                reader.closure.equation(left, right);
                reader.equations.push(Given {
                    proof,
                    type_,
                    after_steps,
                });
            }
            continue;
        }
        if let Some(equation) = check.checker.rules.converting().negated(type_)? {
            if let Some([of, left, right]) =
                check.checker.rules.converting().equal_sides(equation)?
            {
                let left = intern(check, reader, left, of)?;
                let right = intern(check, reader, right, of)?;
                reader.closure.difference(left, right);
                reader.differences.push(Given {
                    proof,
                    type_,
                    after_steps,
                });
            }
            continue;
        }
        if let Some([of, scrutinee, call]) = exclusion(check, type_)? {
            let scrutinee = intern(check, reader, scrutinee, of)?;
            let call = intern(check, reader, call, of)?;
            let excluded = reader.closure.applied(call).and_then(|(head, _)| {
                let form = reader.closure.head_form(head).constructor.as_ref()?;
                Some((form.of, form.number))
            });
            if let Some((of, number)) = excluded {
                reader.closure.excluded(scrutinee, of, number);
                reader.exclusions.push(Given {
                    proof,
                    type_,
                    after_steps,
                });
            }
            continue;
        }
        let Some((fields, _)) = luminus_checker_report::printer::field_signs(check.checker, type_)
            .refused_as_none()?
            .flatten()
        else {
            continue;
        };
        let head = luminus_checker_asking::unify::head_of(&mut check.asking(), type_)?;
        if head.is_some() && inside.contains(&head) {
            continue;
        }
        let mut inside = inside;
        inside.push(head);
        let Some(mut telescope) = fields.telescope else {
            continue;
        };
        for field in 0..fields.count {
            let field_type = check.checker.rules.converting().parameter(&telescope)?;
            let field_value = check.checker.rules.field_of(proof, field as u32)?;
            luminus_checker_asking::unify::give_fitted(
                &mut check.asking(),
                &mut telescope,
                field_value,
            )?;
            work.push((field_value, field_type, inside.clone()));
        }
    }
    Ok(())
}

/// A hypothesis of a default branch, `function (fields, Equal(s,
/// .C(fields))) -> Empty` with a field or more: the type of `s`, `s`, and
/// `.C` at new variables for its fields. With no field it is a
/// difference, read as one.
fn exclusion(check: &mut Searching<'_, '_>, type_: Value) -> Stopping<Option<[Value; 3]>> {
    if check
        .checker
        .rules
        .converting()
        .settled_head(type_)?
        .function_type()
        .is_none()
    {
        return Ok(None);
    }
    let mut telescope = check.checker.rules.converting().telescope(type_)?;
    let count = telescope.count() as usize;
    if count < 2 {
        return Ok(None);
    }
    let mut fields = Vec::with_capacity(count - 1);
    for _ in 1..count {
        fields.push(check.checker.rules.converting().bind(&mut telescope)?);
    }
    let equation = check.checker.rules.converting().parameter(&telescope)?;
    let Some([of, scrutinee, call]) = check.checker.rules.converting().equal_sides(equation)?
    else {
        return Ok(None);
    };
    // Of a `type` with an index, the equation is of the tuples of the
    // indices and the value: the scrutinee and the constructor are the
    // last fields.
    let [of, scrutinee, call] = match check
        .checker
        .rules
        .converting()
        .settled_head(of)?
        .tuple_type()
    {
        Some(_) => match indexed_last(check, [of, scrutinee, call])? {
            Some(last) => last,
            None => return Ok(None),
        },
        None => [of, scrutinee, call],
    };
    check.checker.rules.converting().bind(&mut telescope)?;
    let result = check.checker.rules.converting().result(&telescope)?;
    if !matches!(
        check.checker.rules.converting().known_head(result)?,
        Some(luminus_rules::terms::Known::Empty)
    ) {
        return Ok(None);
    }
    // The constructor at its parameters, then at the fields in order.
    let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        call,
    )?
    else {
        return Ok(None);
    };
    let Some(parameters) = (arguments.count() as usize).checked_sub(fields.len()) else {
        return Ok(None);
    };
    for (position, field) in fields.iter().enumerate() {
        if check
            .checker
            .rules
            .converting()
            .argument_at(arguments, (parameters + position) as u32)?
            != Value::from(*field)
        {
            return Ok(None);
        }
    }
    Ok(Some([of, scrutinee, call]))
}

/// Of an equation of two tuples, the type of the last field and the last
/// field of each; none where the type has no field.
fn indexed_last(
    check: &mut Searching<'_, '_>,
    [of, left, right]: [Value; 3],
) -> Stopping<Option<[Value; 3]>> {
    let Some((fields, _)) = luminus_checker_report::printer::field_signs(check.checker, of)? else {
        return Ok(None);
    };
    let (Some(mut telescope), Some(last)) = (fields.telescope, fields.count.checked_sub(1)) else {
        return Ok(None);
    };
    for field in 0..last {
        let value = check.checker.rules.field_of(left, field as u32)?;
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, value)?;
    }
    let type_ = check.checker.rules.converting().parameter(&telescope)?;
    let last = last as u32;
    Ok(Some([
        type_,
        check.checker.rules.field_of(left, last)?,
        check.checker.rules.field_of(right, last)?,
    ]))
}
