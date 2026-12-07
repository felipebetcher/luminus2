//! The refutations of decided equality: a contradiction of the
//! hypotheses, and the message of two terms not proved equal (`NotEqual`).
//!
//! A goal `Empty` is a contradiction of the hypotheses, which the driver
//! asks of any goal not proved (`deciders.rs`): two constructors that
//! meet, a value its own part, or a difference whose sides meet.
//! LUS3002 where the goal is not proved. A goal that waits on a `match`
//! is split by the driver (`cases.rs`), and each case asked here again.
//!
//! Time: O(the depth of the tuples around the value refuted) for a value
//! in scope no constructor of which is built, and O(the steps of the
//! explanation) for a contradiction the closure finds. Space: the steps.

use super::*;

/// The refutation of the innermost value in scope whose type no
/// constructor of which can be built (rule 5 of `language/theory.md`,
/// Rules), at the type `motive`: the `match` with no branch on the
/// value, which coverage accepts since each constructor that fits is
/// never built (`language/syntax.md`, `match`), or, of a tuple type,
/// which no `match` takes apart, the refutation of its field of such a
/// type. None where no value in scope is of such a type. O(the depth of
/// the tuples around the value refuted, each field's type asked once).
pub(crate) fn refuted_by_scope(
    check: &mut Searching<'_, '_>,
    motive: Value,
) -> Stopping<Option<Part>> {
    let Some((value, type_)) =
        luminus_checker_asking::unify::never_built_here(&mut check.asking())?
    else {
        return Ok(None);
    };
    let motive = Box::new(Part::Value(motive));
    check.nested(|check| {
        let (mut value, mut part, mut type_) = (value, Part::Value(value), type_);
        'tuples: loop {
            let weak = check.checker.rules.converting().weak_head(type_)?;
            let called = luminus_checker_asking::shapes::called(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                weak,
            )?;
            if let Some((mentioned, _)) = called
                && check
                    .checker
                    .members
                    .constructors(mentioned.block, mentioned.member)
                    .is_some()
            {
                return Ok(Some(Part::NoBranch {
                    scrutinee: Box::new(part),
                    motive,
                }));
            }
            let Some((fields, _)) =
                luminus_checker_report::printer::field_signs(check.checker, type_)?
            else {
                return Ok(None);
            };
            let Some(mut telescope) = fields.telescope else {
                return Ok(None);
            };
            for field in 0..fields.count as u32 {
                let field_type = check.checker.rules.converting().parameter(&telescope)?;
                let field_value = check.checker.rules.field_of(value, field)?;
                luminus_checker_asking::unify::give_fitted(
                    &mut check.asking(),
                    &mut telescope,
                    field_value,
                )?;
                let never = matches!(
                    check
                        .checker
                        .rules
                        .converting()
                        .built(field_type)
                        .refused_as_none()?,
                    Some(luminus_rules::Built::Never)
                );
                if never {
                    (value, part, type_) =
                        (field_value, Part::Field(Box::new(part), field), field_type);
                    continue 'tuples;
                }
            }
            return Ok(None);
        }
    })
}

/// The proof of `Empty` from a contradiction the closure found.
pub(super) fn refuted(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    conflict: &Conflict,
) -> Stopping<Part> {
    match conflict {
        Conflict::Disjoint(one, other) => {
            let place = proof_of(check, reader, lemmas, writing, *one, *other)?;
            Ok(Part::NoBranch {
                scrutinee: Box::new(Part::Step(place)),
                motive: Box::new(Part::Value(lemmas.empty)),
            })
        }
        Conflict::Differs(place) => {
            let (left, right) = reader.closure.difference_given(*place);
            let difference = reader.differences[*place as usize];
            let proof = proof_of(check, reader, lemmas, writing, left, right)?;
            Ok(Part::Apply(
                Box::new(Part::Value(difference.proof)),
                vec![Part::Step(proof)],
            ))
        }
        Conflict::Excluded(place, call) => {
            let scrutinee = reader.closure.exclusion_given(*place);
            let exclusion = reader.exclusions[*place as usize];
            let proof = proof_of(check, reader, lemmas, writing, scrutinee, *call)?;
            // The hypothesis at the fields of the call and the proof that
            // the scrutinee is it.
            let (head, arguments) = reader
                .closure
                .applied(*call)
                .ok_or(luminus_rules::Wrong::malformed())?;
            let constructor = reader
                .closure
                .head_form(head)
                .constructor
                .as_ref()
                .ok_or(luminus_rules::Wrong::malformed())?;
            let fields: Vec<Value> = arguments
                .iter()
                .zip(&constructor.fields)
                .filter(|(_, field)| **field)
                .map(|(node, _)| reader.nodes[node.0 as usize].value)
                .collect();
            let equality =
                excluded_equality(check, reader, lemmas, writing, exclusion, &fields, proof)?;
            let mut parts: Vec<Part> = fields.into_iter().map(Part::Value).collect();
            parts.push(equality);
            Ok(Part::Apply(Box::new(Part::Value(exclusion.proof)), parts))
        }
        Conflict::Cycle(cycle) => cycle_refuted(check, reader, lemmas, writing, cycle),
    }
}

/// The proof of the equation an exclusion takes at the fields of a value
/// of its constructor, given the step that proves the scrutinee that
/// value: that step itself, or of a `type` with an index the tuple of
/// the equalities of the indices and that step, the value cast along
/// indices that convert being the value. Each index is proved as the
/// closure proves its two sides equal, or by `.Reflexivity` where they
/// convert.
fn excluded_equality(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    exclusion: Given,
    fields: &[Value],
    proof: usize,
) -> Stopping<Part> {
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(exclusion.type_)?;
    for &field in fields {
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, field)?;
    }
    let equation = check.checker.rules.converting().parameter(&telescope)?;
    let Some([of, left, right]) = check.checker.rules.converting().equal_sides(equation)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    if check
        .checker
        .rules
        .converting()
        .settled_head(of)?
        .tuple_type()
        .is_none()
    {
        return Ok(Part::Step(proof));
    }
    let Some((signs, _)) = luminus_checker_report::printer::field_signs(check.checker, of)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let mut tuple = signs.telescope.ok_or(luminus_rules::Wrong::malformed())?;
    let mut equalities = Vec::with_capacity(signs.count);
    for field in 0..signs.count.saturating_sub(1) as u32 {
        let type_ = check.checker.rules.converting().parameter(&tuple)?;
        let (one, other) = (
            check.checker.rules.field_of(left, field)?,
            check.checker.rules.field_of(right, field)?,
        );
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut tuple, one)?;
        let (one_node, other_node) = (
            intern(check, reader, one, type_)?,
            intern(check, reader, other, type_)?,
        );
        if reader.closure.equal(one_node, other_node) {
            let step = proof_of(check, reader, lemmas, writing, one_node, other_node)?;
            equalities.push(Part::Step(step));
        } else {
            let reflexive = luminus_checker_asking::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(lemmas.equal),
                &[type_, one, one],
            )?
            .0;
            let reflexivity = luminus_checker_asking::unify::constructor_fields(
                &mut check.asking(),
                reflexive,
                ConstructorNumber::ONLY,
                &[],
            )?
            .and_then(|at| at.value)
            .ok_or(luminus_rules::Wrong::malformed())?;
            equalities.push(Part::Value(reflexivity));
        }
    }
    equalities.push(Part::Step(proof));
    Ok(Part::Tuple(equalities))
}

/// The step that proves two nodes of one class equal, written with the
/// steps it needs.
pub(super) fn proof_of(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
) -> Stopping<usize> {
    if left == right {
        // One node: `.Reflexivity`.
        let node = &reader.nodes[left.0 as usize];
        let (of, value) = (node.type_, node.value);
        let type_ = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(lemmas.equal),
            &[of, value, value],
        )?
        .0;
        let proof = luminus_checker_asking::unify::constructor_fields(
            &mut check.asking(),
            type_,
            ConstructorNumber::ONLY,
            &[],
        )?
        .and_then(|at| at.value)
        .ok_or(luminus_rules::Wrong::malformed())?;
        return Ok(writing.push(type_, Part::Value(proof)));
    }
    let (steps, last) = reader.closure.explain(left, right).expect("one class");
    // A fresh explanation numbers its steps from zero.
    writing.placed.clear();
    written(check, reader, lemmas, writing, &steps, last)
}

/// A cycle refuted: with `x` the field the last constructor of the cycle
/// leads back by, and `t` the first constructor with each field of the
/// cycle replaced by the next constructor, down to `x`, the steps prove
/// `x == t`; `t` holds `x` under constructors only, and the function
/// `function (z, same: Equal(z, t[z])) -> Empty { match same { } }`,
/// whose `z` is a variable, is applied to `x` and that proof.
fn cycle_refuted(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    cycle: &[(Node, u32)],
) -> Stopping<Part> {
    let value_of = |reader: &Reader, at: Node| reader.nodes[at.0 as usize].value;
    let &(last, last_position) = cycle.last().expect("a cycle of one constructor or more");
    let x = reader.closure.applied(last).expect("a constructor").1[last_position as usize];
    let of = reader.nodes[x.0 as usize].type_;
    // The term over `x`, built from the last constructor inwards: each
    // constructor's value with its field replaced by the term so far.
    let variable = check.checker.rules.writing().proof_binder(of);
    let (mut over_x, mut over_z) = (value_of(reader, x), Value::Local(variable));
    let mut terms = Vec::with_capacity(cycle.len());
    for &(constructor, position) in cycle.iter().rev() {
        let (head, arguments) = reader.closure.applied(constructor).expect("a constructor");
        let (Calls::Member(import) | Calls::Constructor { import, .. }) =
            reader.callees[head.0 as usize].kind
        else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let mut values: Vec<Value> = arguments.iter().map(|&at| value_of(reader, at)).collect();
        values[position as usize] = over_x;
        over_x = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(import),
            &values,
        )?
        .0;
        values[position as usize] = over_z;
        over_z = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(import),
            &values,
        )?
        .0;
        terms.push(over_x);
    }
    terms.reverse();
    // `x == c0`, then `c_k == t_k` by congruence at the field of the
    // cycle, from `arg == c_(k+1)` and `c_(k+1) == t_(k+1)`.
    let first = cycle[0].0;
    let mut proof = if x == first {
        None
    } else {
        Some(proof_of(check, reader, lemmas, writing, x, first)?)
    };
    let mut inner: Option<usize> = None;
    for at in (0..cycle.len()).rev() {
        let (constructor, position) = cycle[at];
        let (head, arguments) = reader.closure.applied(constructor).expect("a constructor");
        let field = arguments[position as usize];
        let next_term = if at + 1 == cycle.len() {
            None
        } else {
            Some((cycle[at + 1].0, terms[at + 1]))
        };
        let Some((next_constructor, next_term)) = next_term else {
            // The last constructor is its own term: `t_last` is `c_last`.
            continue;
        };
        // `field == next_term`: `field == c_(k+1)`, then `c_(k+1) ==
        // t_(k+1)` where that is no one node.
        let to_constructor = if field == next_constructor {
            None
        } else {
            Some(proof_of(
                check,
                reader,
                lemmas,
                writing,
                field,
                next_constructor,
            )?)
        };
        let field_type = reader.nodes[field.0 as usize].type_;
        let field_proof = match (to_constructor, inner) {
            (Some(one), Some(two)) => {
                let type_ = luminus_checker_asking::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(lemmas.equal),
                    &[field_type, value_of(reader, field), next_term],
                )?
                .0;
                let value = Part::Apply(
                    Box::new(Part::Value(lemmas.transitivity)),
                    vec![
                        Part::Value(field_type),
                        Part::Value(value_of(reader, field)),
                        Part::Value(value_of(reader, next_constructor)),
                        Part::Value(next_term),
                        Part::Step(one),
                        Part::Step(two),
                    ],
                );
                writing.push(type_, value)
            }
            (Some(one), None) => one,
            (None, Some(two)) => two,
            (None, None) => {
                // The field is the next constructor, which is its own
                // term: so is this constructor.
                inner = None;
                continue;
            }
        };
        // `c_k == t_k`, by congruence at the field.
        let (Calls::Member(import) | Calls::Constructor { import, .. }) =
            reader.callees[head.0 as usize].kind
        else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let callee_type = reader.nodes[constructor.0 as usize]
            .callee
            .ok_or(luminus_rules::Wrong::malformed())?;
        let values: Vec<Value> = arguments
            .iter()
            .map(|&node| value_of(reader, node))
            .collect();
        let head_value = head_alone(check, value_of(reader, constructor), import)?;
        let result_type = reader.nodes[constructor.0 as usize].type_;
        let type_ = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(lemmas.equal),
            &[result_type, value_of(reader, constructor), terms[at]],
        )?
        .0;
        let value = congruence_of_call(
            &mut check.asking(),
            lemmas,
            (head_value, callee_type),
            &values,
            &[position as usize],
            [
                Part::Value(value_of(reader, field)),
                Part::Value(next_term),
                Part::Step(field_proof),
            ],
        )?;
        inner = Some(writing.push(type_, value));
    }
    // `x == t0`.
    let t0 = terms[0];
    let to_term = match (proof.take(), inner) {
        (Some(one), Some(two)) => {
            let type_ = luminus_checker_asking::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(lemmas.equal),
                &[of, value_of(reader, x), t0],
            )?
            .0;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.transitivity)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(reader, x)),
                    Part::Value(value_of(reader, first)),
                    Part::Value(t0),
                    Part::Step(one),
                    Part::Step(two),
                ],
            );
            writing.push(type_, value)
        }
        (Some(one), None) => one,
        (None, Some(two)) => two,
        (None, None) => unreachable!("a node is not its own constructor"),
    };
    // The refutation, over `z`.
    let same_type = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, Value::Local(variable), over_z],
    )?
    .0;
    let same = check.checker.rules.writing().proof_binder(same_type);
    let function = Part::Function {
        kind: luminus_rules::terms::Kind::Erased,
        binders: vec![
            (variable, Part::Value(of), None),
            (same, Part::Value(same_type), None),
        ],
        body: Box::new(Part::NoBranch {
            scrutinee: Box::new(Part::Value(Value::Local(same))),
            motive: Box::new(Part::Value(lemmas.empty)),
        }),
    };
    let function_type = Part::FunctionType {
        binders: vec![
            (variable, Part::Value(of), None),
            (same, Part::Value(same_type), None),
        ],
        result: Box::new(Part::Value(lemmas.empty)),
    };
    writing.steps.push(ProofStep {
        type_: function_type,
        value: function,
        names: None,
    });
    let refutation = writing.steps.len() - 1;
    Ok(Part::Apply(
        Box::new(Part::Step(refutation)),
        vec![Part::Value(value_of(reader, x)), Part::Step(to_term)],
    ))
}

/// What the message of two terms not proved equal is made from
/// (`deciders::Said`): the two, printed only when the message is made,
/// and where they differ (`differ_at`).
pub(crate) struct NotEqual {
    pub(super) left: Value,
    pub(super) right: Value,
    pub(super) place: Place,
}

impl NotEqual {
    /// The message, the two sides printed where the walk stands.
    pub(crate) fn message(&self, check: &mut Checker<'_>) -> Message {
        let left = luminus_checker_report::printer::printed(check, self.left);
        let right = luminus_checker_report::printer::printed(check, self.right);
        Message::new(
            "`{left}` and `{right}` are not proved equal by the equations in scope: they differ {place}",
        )
        .with("left", luminus_diagnostics::Value::Text(left))
        .with("right", luminus_diagnostics::Value::Text(right))
        .with("place", luminus_diagnostics::Value::Text(self.place.said()))
    }
}

/// Where the two sides of a goal not proved differ: the argument taken
/// at each head, outermost first, empty where they differ at their
/// heads; or nothing said of where.
pub(super) struct Place(pub(super) Option<Vec<usize>>);

impl Place {
    /// As a message says it.
    fn said(&self) -> String {
        let Some(path) = &self.0 else {
            return String::new();
        };
        if path.is_empty() {
            return "at their heads".to_string();
        }
        let places: Vec<String> = path
            .iter()
            .rev()
            .map(|at| format!("argument {at}"))
            .collect();
        format!("at {}", places.join(" of "))
    }
}

/// Where the two sides of a goal not proved differ: down the arguments
/// of one head while all but one are equal.
pub(super) fn differ_at(reader: &Reader, left: Node, right: Node) -> Place {
    let mut path = Vec::new();
    let (mut one, mut other) = (left, right);
    while let (Some((head, one_arguments)), Some((other_head, other_arguments))) =
        (reader.closure.applied(one), reader.closure.applied(other))
    {
        if head != other_head {
            break;
        }
        let form = reader.closure.head_form(head);
        let differing: Vec<usize> = (0..one_arguments.len())
            .filter(|&at| {
                !matches!(form.positions[at], Position::Skipped)
                    && !reader.closure.equal(one_arguments[at], other_arguments[at])
            })
            .collect();
        let [at] = differing.as_slice() else {
            break;
        };
        path.push(*at + 1);
        one = one_arguments[*at];
        other = other_arguments[*at];
    }
    Place(Some(path))
}
