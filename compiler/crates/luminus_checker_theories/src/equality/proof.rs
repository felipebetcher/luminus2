//! The proof of decided equality: the closure's explanation written as
//! steps, each named once.
//!
//! **The proof** is a sequence of statements, one for each step of the
//! explanation, written by the rules (`luminus_rules`, `proof.rs`): a
//! hypothesis is its proof, `symmetry` and `transitivity` are calls of the
//! lemmas, a congruence of two calls of a member is over the function of
//! one argument that differs, in turn where several do
//! (`congruence_of_call`, below), a congruence of two values of one
//! constructor or two tuples is the row of their equality, the tuple of
//! the equalities of their fields, and a field of an equation of two
//! constructors is that field of its proof:
//! the row is what `Equal` at a constructor is, read both ways. At a
//! `type` with an index it is the one congruence that types: the
//! constructor over a variable would be of the type at another index. A
//! contradiction is the `match` with no branch on a proof of `Empty`: an
//! equation of two constructors of one type, a difference applied to the
//! proof of its sides, or the equation of a node with a term built over it
//! under constructors, refuted inside a function of that node, where it
//! is a variable, as the rules' unification refutes a cycle.
//! The proof is a term and not a certificate of steps checked by
//! lookups (Z3's proof DAG): injectivity and disjointness are already
//! the rows of `Equal` at constructors, so a checker of steps would
//! state them a second time. Each step is named once and mentioned
//! after, so a step two paths reach is written once.
//! **The function of a congruence names nothing of the scope**
//! (`language/syntax.md`, What no lambda captures): the arguments of the
//! call that do not differ are passed first in a tuple, `function (held:
//! H, x: A(held)) { .. }`, by `congruence_with` of the prelude, and the
//! function reads each as a field of `held`; the types of the fields are
//! the callee's binders, and what differs and the result are typed over
//! them (`congruence_of_call`). So a proof the checker writes captures
//! nothing, and a hole decided inside a lambda mentions only what its
//! goal and its hypotheses mention. Where every argument differs, nothing
//! is held, and it is `congruence`. Lean's grind writes the same
//! congruence as `congrArg` of the call applied to the arguments before
//! (`Grind/Proof.lean`, `mkCongrDefaultProof`) or a lemma over every
//! argument (`CongrTheorems.lean`, `mkHCongrWithArity`), never a lambda
//! over the local context; a call here takes its arguments together, so
//! the arguments held are one tuple.
//!
//! Time: O(the steps of the explanation), each a quote of the values it
//! names, a row O(its fields). Space: the steps.

use super::*;

/// The steps written so far, and the place each step of the closure's
/// explanation was written at.
pub(super) struct Writing {
    pub(super) steps: Vec<ProofStep>,
    // tidy(table): no answer: the place each step of the closure's explanation was written at
    pub(super) placed: Map<u32, usize>,
}

impl Writing {
    pub(super) fn push(&mut self, type_: Value, value: Part) -> usize {
        self.steps.push(ProofStep {
            type_: Part::Value(type_),
            value,
            names: None,
        });
        self.steps.len() - 1
    }
}

/// Writes the steps of an explanation up to `last`, each once, and gives
/// the place of the last.
pub(super) fn written(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    steps: &[Step],
    last: u32,
) -> Stopping<usize> {
    for place in 0..=last {
        if writing.placed.contains_key(&place) {
            continue;
        }
        let at = written_step(check, reader, lemmas, writing, steps, place)?;
        writing.placed.insert(place, at);
    }
    Ok(writing.placed[&last])
}

/// The type of an equation of two nodes, at the type of the first.
pub(super) fn equation_of(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    left: Node,
    right: Node,
) -> Stopping<Value> {
    let node = |at: Node| &reader.nodes[at.0 as usize];
    let (of, left, right) = (node(left).type_, node(left).value, node(right).value);
    Ok(luminus_checker_unification::unify::applied(
        check,
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, left, right],
    )?
    .0)
}

/// Writes one step of an explanation, every step it names written.
fn written_step(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    steps: &[Step],
    place: u32,
) -> Stopping<usize> {
    let step = &steps[place as usize];
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let of = reader.nodes[step.left.0 as usize].type_;
    Ok(match &step.by {
        By::Given(given) => {
            let given = reader.equations[*given as usize];
            writing.push(given.type_, Part::Value(given.proof))
        }
        By::Symmetry(before) => {
            let type_ = equation_of(&mut check.asking(), reader, lemmas, step.left, step.right)?;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.symmetry)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(step.right)),
                    Part::Value(value_of(step.left)),
                    Part::Step(writing.placed[before]),
                ],
            );
            writing.push(type_, value)
        }
        By::Transitivity(first, second) => {
            let middle = steps[*first as usize].right;
            let type_ = equation_of(&mut check.asking(), reader, lemmas, step.left, step.right)?;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.transitivity)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(step.left)),
                    Part::Value(value_of(middle)),
                    Part::Value(value_of(step.right)),
                    Part::Step(writing.placed[first]),
                    Part::Step(writing.placed[second]),
                ],
            );
            writing.push(type_, value)
        }
        By::Congruence(proofs) => {
            let proofs: Vec<(u32, usize)> = proofs
                .iter()
                .map(|(position, at)| (*position, writing.placed[at]))
                .collect();
            congruence(
                check, reader, lemmas, writing, step.left, step.right, &proofs,
            )?
        }
        By::Converts => {
            // `.Reflexivity` at the left side, of the type of the step:
            // the two sides convert.
            let type_ = equation_of(&mut check.asking(), reader, lemmas, step.left, step.right)?;
            let reflexive = luminus_checker_unification::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(lemmas.equal),
                &[of, value_of(step.left), value_of(step.left)],
            )?
            .0;
            let reflexivity = luminus_checker_unification::unify::constructor_fields(
                &mut check.asking(),
                reflexive,
                ConstructorNumber::ONLY,
                &[],
            )?
            .and_then(|at| at.value)
            .ok_or(luminus_rules::Wrong::malformed())?;
            writing.push(type_, Part::Value(reflexivity))
        }
        By::Field {
            step: before,
            position,
        } => {
            let calls = steps[*before as usize].left;
            let (constructor, _) = reader.closure.applied(calls).expect("a call");
            let parameters = reader.callees[constructor.0 as usize].parameters as u32;
            let type_ = equation_of(&mut check.asking(), reader, lemmas, step.left, step.right)?;
            writing.push(
                type_,
                Part::Field(
                    Box::new(Part::Step(writing.placed[before])),
                    position - parameters,
                ),
            )
        }
    })
}

/// The congruence of two calls of one head whose arguments differ at the
/// positions of `proofs`, each with the place of the step that proves
/// its two arguments equal: of two values of one constructor or two
/// tuples, the row of their equality (`congruence_of_fields`); of a call
/// of a member, `congruence` over the function of one argument, in turn
/// for each, joined by `transitivity`.
fn congruence(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let import = match reader.callees[head.0 as usize].kind {
        Calls::Member(import) => import,
        Calls::Constructor { .. } | Calls::Tuple => {
            return congruence_of_fields(
                &mut check.asking(),
                reader,
                lemmas,
                writing,
                (left, right),
                proofs,
            );
        }
        Calls::Seen { element, count } => {
            return congruence_of_seen(
                &mut check.asking(),
                reader,
                lemmas,
                writing,
                (left, right),
                [element, count],
                proofs,
            );
        }
        Calls::Field(field) => {
            return congruence_of_field(
                &mut check.asking(),
                reader,
                lemmas,
                writing,
                (left, right),
                field,
                proofs,
            );
        }
    };
    let dependents = &reader.callees[head.0 as usize].dependents;
    if proofs
        .iter()
        .any(|&(position, _)| !dependents[position as usize].is_empty())
    {
        return congruence_of_tuple(check, reader, lemmas, writing, left, right, proofs);
    }
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let called = Called {
        import,
        callee: reader.nodes[left.0 as usize]
            .callee
            .ok_or(luminus_rules::Wrong::malformed())?,
        result: reader.nodes[left.0 as usize].type_,
    };
    let left_values: Vec<Value> = left_arguments.iter().map(|&at| value_of(at)).collect();
    let right_values: Vec<Value> = right_arguments.iter().map(|&at| value_of(at)).collect();
    congruence_over(
        check,
        lemmas,
        writing,
        &called,
        (left_values, value_of(left)),
        (&right_values, value_of(right)),
        proofs,
    )
}

/// The congruence of two lists seen as arrays of one type, from the
/// equation of the lists: `equal_contents_give_equal_arrays` at them.
fn congruence_of_seen(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    (left, right): (Node, Node),
    [element, count]: [Value; 2],
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (Some(lemma), [(_, proof)]) = (lemmas.equal_arrays, proofs) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let type_ = equation_of(check, reader, lemmas, left, right)?;
    let value = Part::Apply(
        Box::new(Part::Value(lemma)),
        vec![
            Part::Value(element),
            Part::Value(count),
            Part::Value(value_of(left)),
            Part::Value(value_of(right)),
            Part::Step(*proof),
        ],
    );
    Ok(writing.push(type_, value))
}

/// The congruence of two calls of one member where a proposition among
/// its arguments reads an argument that differs (`language/proofs.md`,
/// Decided equality: `nth(items, i, p)` and `nth(items, j, q)` are equal
/// where `i` and `j` are): `congruence` over the function of the tuple
/// of the arguments that differ and the propositions that read them, the
/// equality of the tuples being the proof of each argument that differs
/// and the value of `Unit` for each proposition, whose equality it is.
fn congruence_of_tuple(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let callee = &reader.callees[head.0 as usize];
    let Calls::Member(import) = callee.kind else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let callee_type = reader.nodes[left.0 as usize]
        .callee
        .ok_or(luminus_rules::Wrong::malformed())?;
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let result_type = reader.nodes[left.0 as usize].type_;
    let mut fields: Vec<usize> = proofs.iter().map(|&(at, _)| at as usize).collect();
    for &(position, _) in proofs {
        fields.extend(callee.dependents[position as usize].iter().copied());
    }
    fields.sort_unstable();
    fields.dedup();
    let left_values: Vec<Value> = left_arguments.iter().map(|&at| value_of(at)).collect();
    let head_value = head_alone(check, value_of(left), import)?;
    // The equality of each field: the proof of an argument that differs,
    // and of a proposition `.Reflexivity` at the right side's, since two
    // proofs of one proposition are one.
    let right_values: Vec<Value> = right_arguments.iter().map(|&at| value_of(at)).collect();
    let mut right_types = Vec::with_capacity(right_values.len());
    let mut telescope = check.checker.rules.converting().telescope(callee_type)?;
    for &argument in &right_values {
        right_types.push(check.checker.rules.converting().parameter(&telescope)?);
        luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            argument,
        )?;
    }
    let mut equalities = Vec::with_capacity(fields.len());
    for &position in &fields {
        match proofs.iter().find(|&&(at, _)| at as usize == position) {
            Some(&(_, proof)) => equalities.push(Part::Step(proof)),
            None => {
                let (of, proof) = (right_types[position], right_values[position]);
                let type_ = luminus_checker_unification::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(lemmas.equal),
                    &[of, proof, proof],
                )?
                .0;
                let reflexivity = luminus_checker_unification::unify::constructor_fields(
                    &mut check.asking(),
                    type_,
                    ConstructorNumber::ONLY,
                    &[],
                )?
                .and_then(|at| at.value)
                .ok_or(luminus_rules::Wrong::malformed())?;
                equalities.push(Part::Value(reflexivity));
            }
        }
    }
    let left_tuple = Part::Tuple(
        fields
            .iter()
            .map(|&position| Part::Value(left_values[position]))
            .collect(),
    );
    let right_tuple = Part::Tuple(
        fields
            .iter()
            .map(|&position| Part::Value(right_values[position]))
            .collect(),
    );
    let type_ = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[result_type, value_of(left), value_of(right)],
    )?
    .0;
    let value = congruence_of_call(
        &mut check.asking(),
        lemmas,
        (head_value, callee_type),
        &left_values,
        &fields,
        [left_tuple, right_tuple, Part::Tuple(equalities)],
    )?;
    Ok(writing.push(type_, value))
}

/// The congruence of two values of one constructor, or of two tuples of
/// one tuple type: the row of their equality, the tuple of the
/// equalities of their fields, each under the fields before it
/// (`language/theory.md`, Equality). Each is the proof of two fields that
/// differ, or `.Reflexivity` at the right side's field: the same field,
/// or two proofs of one proposition, whose equality is `Unit`. The
/// parameters of a constructor are its type's, and no field. This is the
/// one congruence that types at a `type` with an index: the constructor
/// over a variable would be a value of the type at another index. A side
/// that is not written with the constructor is read by its fields; where
/// neither is and the type reaches itself the row stays closed, so the
/// left side of a `type` with no index is stated as its constructor at
/// its fields, which it converts with (Eta). O(the fields).
fn congruence_of_fields(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    (left, right): (Node, Node),
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let callee = &reader.callees[head.0 as usize];
    let parameters = callee.parameters;
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let mut fields = Vec::with_capacity(left_arguments.len() - parameters);
    for position in parameters..left_arguments.len() {
        match proofs.iter().find(|&&(at, _)| at as usize == position) {
            Some(&(_, proof)) => fields.push(Part::Step(proof)),
            None => {
                let read = &reader.nodes[right_arguments[position].0 as usize];
                let (of, value) = (read.type_, read.value);
                fields.push(Part::Value(reflexivity_at(check, lemmas, of, value)?));
            }
        }
    }
    // The type the row is of: where the left side is written, the type its
    // constructor gives at its arguments, since the type a node is read at
    // may wait on an unknown that the proof is to fix, as where a cast is
    // proposed; a value read by its fields was read at a type known.
    let mut left_value = value_of(left);
    let written = written_with_constructor(&mut check.checker.rules, left_value)?;
    let of = match (callee.kind, reader.nodes[left.0 as usize].callee) {
        (Calls::Constructor { .. }, Some(constructor)) if written => {
            let mut telescope = check.checker.rules.converting().telescope(constructor)?;
            for &argument in left_arguments {
                luminus_checker_unification::unify::give_fitted(
                    check,
                    &mut telescope,
                    value_of(argument),
                )?;
            }
            check.checker.rules.converting().result(&telescope)?
        }
        _ => reader.nodes[left.0 as usize].type_,
    };
    if let Calls::Constructor { indexed: false, .. } = callee.kind
        && !written
    {
        let number = reader
            .closure
            .head_form(head)
            .constructor
            .as_ref()
            .ok_or(luminus_rules::Wrong::malformed())?
            .number;
        let field_values: Vec<Value> = left_arguments[parameters..]
            .iter()
            .map(|&at| value_of(at))
            .collect();
        left_value = luminus_checker_unification::unify::constructor_fields(
            check,
            of,
            number,
            &field_values,
        )?
        .and_then(|at| at.value)
        .ok_or(luminus_rules::Wrong::malformed())?;
    }
    let type_ = luminus_checker_unification::unify::applied(
        check,
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, left_value, value_of(right)],
    )?
    .0;
    Ok(writing.push(type_, Part::Tuple(fields)))
}

/// `.Reflexivity` of a value at its type.
fn reflexivity_at(
    check: &mut Asking<'_, '_>,
    lemmas: &Lemmas,
    of: Value,
    value: Value,
) -> Stopping<Value> {
    let type_ = luminus_checker_unification::unify::applied(
        check,
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, value, value],
    )?
    .0;
    Ok(luminus_checker_unification::unify::constructor_fields(
        check,
        type_,
        ConstructorNumber::ONLY,
        &[],
    )?
    .and_then(|at| at.value)
    .ok_or(luminus_rules::Wrong::malformed())?)
}

/// The congruence of a field of two values: `congruence` over the
/// function that takes the field.
fn congruence_of_field(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    (left, right): (Node, Node),
    field: u32,
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let [(_, proof)] = proofs else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let (_, left_subject) = reader.closure.applied(left).expect("a field");
    let (_, right_subject) = reader.closure.applied(right).expect("a field");
    let read = &reader.nodes[left.0 as usize];
    let (result_type, record) = (
        read.type_,
        read.callee.ok_or(luminus_rules::Wrong::malformed())?,
    );
    let variable = check.checker.rules.writing().proof_binder(record);
    let type_ = equation_of(check, reader, lemmas, left, right)?;
    let value = Part::Apply(
        Box::new(Part::Value(lemmas.congruence)),
        vec![
            Part::Value(record),
            Part::Value(result_type),
            Part::Function {
                kind: luminus_rules::terms::Kind::Erased,
                binders: vec![(variable, Part::Value(record), None)],
                body: Box::new(Part::Field(
                    Box::new(Part::Value(Value::local(variable))),
                    field,
                )),
            },
            Part::Value(reader.nodes[left_subject[0].0 as usize].value),
            Part::Value(reader.nodes[right_subject[0].0 as usize].value),
            Part::Step(*proof),
        ],
    );
    Ok(writing.push(type_, value))
}

/// The head of a call alone, unapplied: for a call of a definition the
/// mention the call holds, which is no new mention; for any other head
/// the closure reads as a member, its mention: a member that never
/// unfolds at its arguments, and a constructor of a proposition or of a
/// quotient.
pub(super) fn head_alone(
    check: &mut Searching<'_, '_>,
    call: Value,
    import: Import,
) -> Stopping<Value> {
    if let Some(neutral) = check
        .checker
        .rules
        .converting()
        .settled_forced(call)?
        .neutral()
        && let Some(of) = check.checker.rules.neutral(neutral).of
    {
        return Ok(Value::neutral(of));
    }
    Ok(luminus_checker_unification::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(import),
        &[],
    )?
    .0)
}

/// A call as a congruence reads it: its member, the type of its head at
/// its mention, and the type of its result.
pub(super) struct Called {
    pub(super) import: Import,
    pub(super) callee: Value,
    pub(super) result: Value,
}

/// The congruence of a call of `head`, of type `callee`, at `arguments`,
/// over the function of those at `differing`: of the one argument where
/// one differs, of the tuple of them where several do. `ends` are the two
/// values of what differs and the proof that they are equal. The
/// function names nothing of the scope a lambda does not capture
/// (`language/syntax.md`, What no lambda captures): the arguments that do
/// not differ are passed first in a tuple, by `congruence_with`, and the
/// function reads each as a field of it, its binder `held`. The types of
/// the tuple's fields are those of the callee's binders, each under the
/// fields before it; what differs and the call's result are typed over
/// them, as a function of `held` too. Where every argument differs,
/// nothing is held and it is `congruence`. O(the arguments), each type
/// written three times.
pub(super) fn congruence_of_call(
    check: &mut Asking<'_, '_>,
    lemmas: &Lemmas,
    (head, callee): (Value, Value),
    arguments: &[Value],
    differing: &[usize],
    ends: [Part; 3],
) -> Stopping<Part> {
    let held = check.checker.rules.writing().proof_name();
    let whole = (differing.len() > 1).then(|| check.checker.rules.writing().proof_name());
    let mut telescope = check.checker.rules.converting().telescope(callee)?;
    // The binders of the tuple held, and of what differs; each kept
    // argument named in a function by a step that reads its field.
    let mut kept: Vec<luminus_rules::PartBinder> = Vec::new();
    let mut kept_values = Vec::new();
    let mut fields = Vec::new();
    let mut apart: Vec<luminus_rules::PartBinder> = Vec::new();
    let mut call = Vec::with_capacity(arguments.len());
    for (position, &argument) in arguments.iter().enumerate() {
        let type_ = check.checker.rules.converting().parameter(&telescope)?;
        let variable = check.checker.rules.writing().proof_binder(type_);
        luminus_checker_unification::unify::give_fitted(
            check,
            &mut telescope,
            Value::local(variable),
        )?;
        match differing.iter().position(|&at| at == position) {
            Some(field) => {
                apart.push((variable, Part::Value(type_), None));
                call.push(match whole {
                    Some(whole) => {
                        Part::Field(Box::new(Part::Value(Value::local(whole))), field as u32)
                    }
                    None => Part::Value(Value::local(variable)),
                });
            }
            None => {
                fields.push(ProofStep {
                    type_: Part::Value(type_),
                    value: Part::Field(
                        Box::new(Part::Value(Value::local(held))),
                        kept.len() as u32,
                    ),
                    names: Some(variable),
                });
                kept.push((variable, Part::Value(type_), None));
                kept_values.push(Part::Value(argument));
                call.push(Part::Value(Value::local(variable)));
            }
        }
    }
    let result = Part::Value(check.checker.rules.converting().result(&telescope)?);
    let over = match (whole, apart.as_slice()) {
        (None, [(_, type_, _)]) => type_.clone(),
        (None | Some(_), _) => Part::TupleType {
            binders: apart.clone(),
        },
    };
    let argument = match (whole, apart.as_slice()) {
        (None, [(variable, _, _)]) => *variable,
        (Some(whole), _) => whole,
        (None, _) => return Err(luminus_rules::Wrong::malformed().into()),
    };
    let body = Part::Apply(Box::new(Part::Value(head)), call);
    let erased = luminus_rules::terms::Kind::Erased;
    let [left, right, equal] = ends;
    if kept.is_empty() {
        return Ok(Part::Apply(
            Box::new(Part::Value(lemmas.congruence)),
            vec![
                over.clone(),
                result,
                Part::Function {
                    kind: erased,
                    binders: vec![(argument, over, None)],
                    body: Box::new(body),
                },
                left,
                right,
                equal,
            ],
        ));
    }
    // A part read under the fields of `held`, each named as its binder.
    let under_held = |part: Part| Part::Sequence {
        steps: fields.clone(),
        result: Box::new(part),
    };
    let tuple_type = Part::TupleType { binders: kept };
    let of_held = |part: Part| Part::Function {
        kind: erased,
        binders: vec![(held, tuple_type.clone(), None)],
        body: Box::new(under_held(part)),
    };
    Ok(Part::Apply(
        Box::new(Part::Value(lemmas.congruence_with)),
        vec![
            tuple_type.clone(),
            of_held(over.clone()),
            of_held(result),
            Part::Function {
                kind: erased,
                binders: vec![
                    (held, tuple_type.clone(), None),
                    (argument, under_held(over), None),
                ],
                body: Box::new(under_held(body)),
            },
            Part::Tuple(kept_values),
            left,
            right,
            equal,
        ],
    ))
}

/// The congruence of a call at the arguments `left`, whose value it is,
/// and the same call at `right`, whose arguments differ at the positions
/// of `proofs`.
pub(super) fn congruence_over(
    check: &mut Searching<'_, '_>,
    lemmas: &Lemmas,
    writing: &mut Writing,
    called: &Called,
    (left_arguments, left_value): (Vec<Value>, Value),
    (right_arguments, right_value): (&[Value], Value),
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (import, callee_type, result_type) = (called.import, called.callee, called.result);
    let head = head_alone(check, left_value, import)?;
    let mut current = left_arguments;
    let mut current_value = left_value;
    let mut chain: Option<usize> = None;
    for (turn, &(position, proof)) in proofs.iter().enumerate() {
        let position = position as usize;
        let mut next = current.clone();
        next[position] = right_arguments[position];
        let next_value = if turn + 1 == proofs.len() {
            right_value
        } else {
            luminus_checker_unification::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(import),
                &next,
            )?
            .0
        };
        let type_ = luminus_checker_unification::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(lemmas.equal),
            &[result_type, current_value, next_value],
        )?
        .0;
        let value = congruence_of_call(
            &mut check.asking(),
            lemmas,
            (head, callee_type),
            &current,
            &[position],
            [
                Part::Value(current[position]),
                Part::Value(next[position]),
                Part::Step(proof),
            ],
        )?;
        let step = writing.push(type_, value);
        chain = Some(match chain {
            None => step,
            Some(before) => {
                let start = left_value;
                let type_ = luminus_checker_unification::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(lemmas.equal),
                    &[result_type, start, next_value],
                )?
                .0;
                let value = Part::Apply(
                    Box::new(Part::Value(lemmas.transitivity)),
                    vec![
                        Part::Value(result_type),
                        Part::Value(start),
                        Part::Value(current_value),
                        Part::Value(next_value),
                        Part::Step(before),
                        Part::Step(step),
                    ],
                );
                writing.push(type_, value)
            }
        });
        current = next;
        current_value = next_value;
    }
    Ok(chain.expect("a congruence where an argument differs"))
}
