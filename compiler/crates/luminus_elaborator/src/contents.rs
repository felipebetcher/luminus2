//! `Full(content)`, `Filled(value)` and `FilledCells(cells)`: what a read
//! asks of the cell it reads (`language/proofs.md`, `Full` and `Filled`;
//! `language/memory.md`, `Access`).
//!
//! Each is a goal with its decider (`deciders.rs`), which reads the type,
//! then the value, and asks every question as a part of its goal
//! (`Goal::named_part`), under the goal's hypotheses: a branch of cases
//! and a binder opened among them. What a decider does not prove, the
//! driver asks of the rules the library states of the goal's head
//! (`Gives`, `conditional.rs`): `content_at` of filled cells below their
//! length, and `append`, `replicate`, `take`, `drop`, `update` and
//! `contents` of cells, each with its conditions.
//!
//! - `Full(content)`: a content `.Initialized(v)` is the one constructor
//!   of `Full` at `v`, with `Filled(v)` a part.
//! - `Filled(v)`: a fact in scope, or `Solid` of the type at `v`; a type
//!   whose layout holds no array, `has_array(layout(T)) == .No` a part,
//!   by `value_without_array_is_filled`; an array, whose `Filled`
//!   computes to `FilledCells` of its cells (`luminus_kernel`, `rep.rs`),
//!   that a part; a value in hand by `held`, which the kernel takes of a
//!   value in hand alone (`Check::in_hand`).
//! - `FilledCells(cells)`: a fact; the cells of an array in hand by
//!   `held`; a list written out, read in a loop to the first rest that is
//!   no constructor, each cell `.Initialized(x)` with `Filled(x)` a part
//!   and the rest a part, folded by `prepend_keeps_cells_filled`.
//!
//! A content `.Uninitialized`, and one not shown full, is LUS4005. The
//! kernel checks the term written as any term.
//!
//! **The length of an array** (`language/memory.md`, The length of a
//! content). Each `length` that decided arithmetic reads as an atom, of
//! a list whose type is an `Array(T, n)`, is `n` by `array_length`, a
//! hypothesis the checker states. The length of a list a function of
//! the library gives is read by the rules of computation the library
//! states (`conditional.rs`, and conversion for those with no
//! condition).
//!
//! Time: O(the hypotheses) for a fact, beside the weak heads of the type
//! and of the content; a list written out, O(its cells) parts in a loop;
//! a step of a length, O(1) beside the reading of `array_length`.

use luminus_kernel::{ProofPart, ProofStep, Reading, Shape, StandsFor, Value};
use luminus_terms::Unknown;

use luminus_diagnostics::{Code, Message};

use crate::deciders::{Answer, Failure, Goal, Proof};
use crate::elaboration::{Ck, Elab};
use crate::roles::Role;

/// What the elaborator writes of memory: the goals of what a cell holds
/// and of the bytes of a value.
pub(crate) struct Memory;

impl crate::deciders::Extension for Memory {
    fn rules() -> &'static [crate::deciders::Writes] {
        use crate::deciders::Writes;
        &[
            Writes::Proves {
                goal: Role::Full,
                by: full,
            },
            Writes::Proves {
                goal: Role::Filled,
                by: filled_goal,
            },
            Writes::Proves {
                goal: Role::FilledCells,
                by: filled_cells,
            },
            Writes::Proves {
                goal: Role::Valid,
                by: crate::valid::valid,
            },
            Writes::Proves {
                goal: Role::Kept,
                by: crate::valid::kept,
            },
            Writes::Translates {
                form: crate::deciders::SourceForm::List,
                by: |check, node, expected| {
                    let statement = check.run().statement;
                    let luminus_syntax::Expression::List { items } = statement.expression(node)
                    else {
                        return Ok(None);
                    };
                    crate::arrays::list(check, node, items, expected)
                },
            },
            Writes::Translates {
                form: crate::deciders::SourceForm::Repeated,
                by: |check, node, expected| {
                    let statement = check.run().statement;
                    let luminus_syntax::Expression::Array { item, count } =
                        statement.expression(node)
                    else {
                        return Ok(None);
                    };
                    crate::arrays::repeated(check, node, item, count, expected)
                },
            },
        ]
    }
}

/// The decider of `Full(content)` (`deciders.rs`): a content
/// `.Initialized(v)` is the constructor of `Full` at `v` with `Filled(v)`
/// a part. Any other content is the rules' (`Gives`).
pub(crate) fn full(check: &mut Ck<'_>, goal: &Goal<'_>) -> Elab<Answer> {
    let Some((full_block, full)) = check.run_mut().role(Role::Full) else {
        return Ok(Answer::NotMine);
    };
    let weak = check.weak_head(goal.type_())?;
    let (Shape::Rigid(asked, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(Answer::NotMine);
    };
    if asked.member != full
        || !asked
            .block
            .is_some_and(|block| std::sync::Arc::ptr_eq(block, full_block))
        || arguments.count() != 2
    {
        return Ok(Answer::NotMine);
    }
    let held = check.argument_at(arguments, 0)?;
    let content = check.argument_at(arguments, 1)?;
    // A content that waits is decided when what fixes it is found.
    if let Some(on) = check.waits_on(content)? {
        return Ok(Answer::Waits(on));
    }
    let Some(value) = initialized_value(check, content)? else {
        return Ok(not_full());
    };
    let Some(asked) = library_value(check, Role::Filled, &[held, value])? else {
        return Ok(Answer::NotMine);
    };
    let mut steps = Vec::new();
    let filled = match goal.named_part(check, asked, &[], &mut steps)? {
        Ok(filled) => filled,
        Err(answer) => return Ok(failed(answer)),
    };
    let Some(constructor) = check
        .run()
        .constructors(Some(full_block), full)
        .and_then(|constructors| constructors.first())
        .map(|constructor| constructor.member)
    else {
        return Ok(Answer::NotMine);
    };
    let constructor = check.run_mut().import(full_block, constructor);
    let proof = check
        .applied(
            luminus_kernel::Callee::Member(constructor),
            &[held, value, filled],
        )?
        .0;
    Ok(proved(steps, proof))
}

/// The decider of `Filled(value)` (`deciders.rs`): a fact, `Solid` of the
/// type, a type that holds no array, the cells of an array, a value in
/// hand.
pub(crate) fn filled_goal(check: &mut Ck<'_>, goal: &Goal<'_>) -> Elab<Answer> {
    let Some(read) = library_call(check, goal.type_(), &[Role::Filled])? else {
        return Ok(Answer::NotMine);
    };
    let [held, value] = read.arguments[..] else {
        return Ok(Answer::NotMine);
    };
    for part in [held, value] {
        if let Some(on) = check.waits_on(part)? {
            return Ok(Answer::Waits(on));
        }
    }
    let asked = goal.type_();
    if let Some(fact) = fact(check, goal, asked)? {
        return Ok(Answer::Proved(Proof::value(fact)));
    }
    if let Some(solid) = library_value(check, Role::Solid, &[held])?
        && let Some(every) = fact(check, goal, solid)?
    {
        return Ok(Answer::Proved(Proof::value(
            check.instance(every, &[value])?,
        )));
    }
    if let Ok(Some(found)) = check.one_value(asked) {
        return Ok(Answer::Proved(Proof::value(found)));
    }
    let mut steps = Vec::new();
    // By the type: a layout that holds no array, `has_array(layout(T))
    // == .No` a part.
    if let Ok(proof) = by_lemma(
        check,
        goal,
        Role::ValueWithoutArrayIsFilled,
        &[held, value],
        &mut steps,
    )? {
        return Ok(proved(steps, proof));
    }
    steps.clear();
    // An array: its cells, which `Filled` at the array computes to.
    if let Some(element) = array_element(check, held)?
        && let Some(cells) = library_value(check, Role::FilledCells, &[element, value])?
    {
        match goal.named_part(check, cells, &[], &mut steps)? {
            Ok(proof) => return Ok(proved(steps, proof)),
            Err(Answer::Waits(on)) => return Ok(Answer::Waits(on)),
            Err(_) => steps.clear(),
        }
    }
    if let Some(proof) = held_value(check, held, value, asked)? {
        return Ok(Answer::Proved(Proof::value(proof)));
    }
    Ok(not_full())
}

/// The decider of `FilledCells(cells)` (`deciders.rs`): a fact, the cells
/// of an array in hand, a list written out.
pub(crate) fn filled_cells(check: &mut Ck<'_>, goal: &Goal<'_>) -> Elab<Answer> {
    let Some(read) = library_call(check, goal.type_(), &[Role::FilledCells])? else {
        return Ok(Answer::NotMine);
    };
    let [held, cells] = read.arguments[..] else {
        return Ok(Answer::NotMine);
    };
    for part in [held, cells] {
        if let Some(on) = check.waits_on(part)? {
            return Ok(Answer::Waits(on));
        }
    }
    let asked = goal.type_();
    if let Some(fact) = fact(check, goal, asked)? {
        return Ok(Answer::Proved(Proof::value(fact)));
    }
    // An array the program has in hand: `held` of it is `Filled` at the
    // array, which is `FilledCells` of its cells by `rep`.
    let cells = check.force(cells)?;
    if let Some(type_) = check.type_of_waiting(cells)?
        && let Some(proof) = held_value(check, type_, cells, asked)?
    {
        return Ok(Answer::Proved(Proof::value(proof)));
    }
    // A list written out: each cell `.Initialized` of a filled value,
    // the rest after the last constructor a part, the proofs folded from
    // the end.
    let mut written = Vec::new();
    let mut rest = cells;
    let mut nil = false;
    loop {
        let weak = check.constructor_written(rest)?;
        let (Shape::Rigid(_, Some(fields)), _) = check.shape(weak)? else {
            break;
        };
        match fields.count() {
            // `.Nil` at its parameter.
            1 => {
                nil = true;
                break;
            }
            3 => {
                let cell = check.argument_at(fields, 1)?;
                let Some(value) = initialized_value(check, cell)? else {
                    return Ok(not_full());
                };
                let after = check.argument_at(fields, 2)?;
                written.push((value, after));
                rest = after;
            }
            _ => break,
        }
    }
    if written.is_empty() && !nil {
        return Ok(not_full());
    }
    let mut steps = Vec::new();
    let empty = goal_at(check, held, rest)?;
    let mut proof = if nil {
        match check.one_value(empty).ok().flatten() {
            Some(proof) => proof,
            None => return Ok(not_full()),
        }
    } else {
        match goal.named_part(check, empty, &[], &mut steps)? {
            Ok(proof) => proof,
            Err(answer) => return Ok(failed(answer)),
        }
    };
    for (value, after) in written.into_iter().rev() {
        let Some(asked) = library_value(check, Role::Filled, &[held, value])? else {
            return Ok(Answer::NotMine);
        };
        let here = match goal.named_part(check, asked, &[], &mut steps)? {
            Ok(here) => here,
            Err(answer) => return Ok(failed(answer)),
        };
        let Some((made, _)) = lemma(
            check,
            Role::PrependKeepsCellsFilled,
            &[held, value, after, here, proof],
        )?
        else {
            return Ok(Answer::NotMine);
        };
        proof = made;
    }
    Ok(proved(steps, proof))
}

/// A proof of its steps and a value.
fn proved(steps: Vec<ProofStep>, value: Value<Unknown>) -> Answer {
    Answer::Proved(Proof {
        steps,
        result: ProofPart::Value(value),
    })
}

/// What a part answered, as the goal's answer: a wait stays one, and any
/// other failure is the content not shown full, with the splits the part
/// named.
fn failed(answer: Answer) -> Answer {
    match answer {
        Answer::Waits(on) => Answer::Waits(on),
        Answer::Fails(failure @ Failure::Stopped(_)) => Answer::Fails(failure),
        Answer::Fails(Failure::Refuted(part)) => match not_full() {
            Answer::Fails(said) => Answer::Fails(part.restated(said)),
            other => other,
        },
        Answer::Proved(_) | Answer::NotMine => not_full(),
    }
}

/// LUS4005: a content not shown full.
fn not_full() -> Answer {
    Answer::Fails(Failure::refuted(
        Code::ReadOfCellNotFull,
        Message::new(
            "the cell is read and its content is not full: write it first, or give `Filled` of its value",
        ),
    ))
}

/// A lemma of the library at the values `given` for its first binders,
/// each binder after them a part of the goal: the lemma applied, or what
/// the first part not proved answered.
fn by_lemma(
    check: &mut Ck<'_>,
    goal: &Goal<'_>,
    name: Role,
    given: &[Value<Unknown>],
    steps: &mut Vec<ProofStep>,
) -> Elab<Result<Value<Unknown>, Answer>> {
    let Some((block, member)) = check.run_mut().role(name) else {
        return Ok(Err(Answer::NotMine));
    };
    let target = check.run_mut().import(block, member);
    let (lemma, type_) = check.applied(luminus_kernel::Callee::Member(target), &[])?;
    let mut telescope = check.telescope(type_)?;
    let mut arguments = Vec::with_capacity(telescope.count() as usize);
    while telescope.given() < telescope.count() {
        let argument = match given.get(arguments.len()) {
            Some(value) => *value,
            None => {
                let part = check.parameter(&telescope)?;
                match goal.named_part(check, part, &[], steps)? {
                    Ok(proof) => proof,
                    Err(answer) => return Ok(Err(answer)),
                }
            }
        };
        check.give_fitted(&mut telescope, argument)?;
        arguments.push(argument);
    }
    Ok(Ok(check
        .applied(luminus_kernel::Callee::Value(lemma), &arguments)?
        .0))
}

/// `held` of a value the program has in hand, where `Filled` of it at
/// `type_` is `asked`: compared here, so that the block states the words
/// of `rep` the kernel reads to see the two as one.
fn held_value(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    value: Value<Unknown>,
    asked: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    if !matches!(check.in_hand_value(value, type_), Ok(true)) {
        return Ok(None);
    }
    let Some((proof, filled)) = lemma(check, Role::Held, &[type_, value])? else {
        return Ok(None);
    };
    Ok(check.converts_as_it_stands(filled, asked)?.then_some(proof))
}

/// The value of a content written `.Initialized(v)`; none for any other.
pub(crate) fn initialized_value(
    check: &mut Ck<'_>,
    content: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    let Some((content_block, content_member)) = check.run_mut().role(Role::Content) else {
        return Ok(None);
    };
    let initialized = check
        .run()
        .constructors(Some(content_block), content_member)
        .and_then(|constructors| constructors.get(1))
        .map(|constructor| constructor.member);
    let weak = check.weak_head(content)?;
    Ok(match check.shape(weak)? {
        (Shape::Rigid(written, Some(fields)), _)
            if Some(written.member) == initialized
                && written
                    .block
                    .is_some_and(|block| std::sync::Arc::ptr_eq(block, content_block))
                && fields.count() == 2 =>
        {
            Some(check.argument_at(fields, 1)?)
        }
        _ => None,
    })
}

/// The type of the cells of an `Array(T, n)`; none for any other type.
fn array_element(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
    let Some((block, array)) = check.run_mut().role(Role::Array) else {
        return Ok(None);
    };
    let weak = check.weak_head(type_)?;
    Ok(match check.shape(weak)? {
        (Shape::Rigid(mentioned, Some(arguments)), _)
            if mentioned.member == array
                && mentioned
                    .block
                    .is_some_and(|of| std::sync::Arc::ptr_eq(of, block))
                && arguments.count() == 2 =>
        {
            Some(check.argument_at(arguments, 0)?)
        }
        _ => None,
    })
}

/// `FilledCells(cells)` of a `held`.
fn goal_at(
    check: &mut Ck<'_>,
    held: Value<Unknown>,
    cells: Value<Unknown>,
) -> Elab<Value<Unknown>> {
    library_value(check, Role::FilledCells, &[held, cells])?
        .ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// A hypothesis of the goal whose type is `asked` as it stands, the
/// innermost first.
pub(crate) fn fact(
    check: &mut Ck<'_>,
    goal: &Goal<'_>,
    asked: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    for (value, type_) in goal.hypotheses(check)?.into_iter().rev() {
        if check.converts_as_it_stands(type_, asked)? {
            return Ok(Some(value));
        }
    }
    Ok(None)
}

/// A member of the library applied, as a value; none where the run has
/// no such member before the statement in work.
pub(crate) fn library_value(
    check: &mut Ck<'_>,
    name: Role,
    arguments: &[Value<Unknown>],
) -> Elab<Option<Value<Unknown>>> {
    let Some((block, member)) = check.run_mut().role(name) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    Ok(Some(
        check
            .applied(luminus_kernel::Callee::Member(target), arguments)?
            .0,
    ))
}

/// The equations that step each `length` read as an atom, one step each,
/// skipping the atoms of `done`, which it adds them to.
pub(crate) fn length_steps(
    check: &mut Ck<'_>,
    reading: &Reading<Unknown>,
    done: &mut Vec<Value<Unknown>>,
) -> Elab<Vec<(Value<Unknown>, Value<Unknown>)>> {
    let mut made = Vec::new();
    for stands in &reading.unknowns {
        let (StandsFor::Natural(atom) | StandsFor::Above(atom)) = stands else {
            continue;
        };
        let mut seen = false;
        for before in done.iter() {
            if check.converts_as_it_stands(*before, *atom)? {
                seen = true;
                break;
            }
        }
        if seen {
            continue;
        }
        done.push(*atom);
        if let Some(step) = length_step(check, *atom)? {
            made.push(step);
        }
    }
    Ok(made)
}

/// The equation that steps `length(list)` of a list that is an array,
/// `array_length`.
fn length_step(
    check: &mut Ck<'_>,
    atom: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let Some(length) = library_call(check, atom, &[Role::Length])? else {
        return Ok(None);
    };
    let [_, list] = length.arguments[..] else {
        return Ok(None);
    };
    let list = check.force(list)?;
    if matches!(list, Value::Local(_) | Value::Neutral(_))
        && let Some(type_) = check.type_of_waiting(list)?
        && let Some(array) = crate::arrays::array_type(check, type_)?
    {
        return lemma(check, Role::ArrayLength, &[array.held, array.length, list]);
    }
    Ok(None)
}

/// A call of one of the members of the library named, as it stands.
pub(crate) struct LibraryCall {
    pub(crate) arguments: Vec<Value<Unknown>>,
}

/// The member of the library among `names` a value is a call of, with
/// its arguments; none for any other value.
pub(crate) fn library_call(
    check: &mut Ck<'_>,
    value: Value<Unknown>,
    names: &[Role],
) -> Elab<Option<LibraryCall>> {
    let value = check.read_through(value)?;
    let Value::Neutral(neutral) = value else {
        return Ok(None);
    };
    let Some((block, member, arguments)) = crate::equality::called(check, neutral) else {
        return Ok(None);
    };
    let Some(block) = block else {
        return Ok(None);
    };
    for &name in names {
        let Some((home, named)) = check.run_mut().role(name) else {
            continue;
        };
        if named != member || !std::sync::Arc::ptr_eq(home, block) {
            continue;
        }
        let mut values = Vec::with_capacity(arguments.count());
        for position in 0..arguments.count() {
            values.push(check.argument_at(arguments, position)?);
        }
        return Ok(Some(LibraryCall { arguments: values }));
    }
    Ok(None)
}

/// A lemma of the library at its arguments, as a hypothesis: the call
/// and its type. Only a lemma declared before the statement in work: a
/// lemma's own proof never steps by itself.
pub(crate) fn lemma(
    check: &mut Ck<'_>,
    name: Role,
    arguments: &[Value<Unknown>],
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let Some((block, member)) = check.run_mut().role(name) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    Ok(check
        .applied(luminus_kernel::Callee::Member(target), arguments)
        .ok())
}

/// `.Reflexivity` as a proof of `Equal(of, one, other)`, two values that
/// convert, as a hypothesis.
pub(crate) fn reflexive(
    check: &mut Ck<'_>,
    of: Value<Unknown>,
    one: Value<Unknown>,
    other: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let Some(equal) = crate::expression::role_mention(check, Role::Equal)? else {
        return Ok(None);
    };
    let former = check.value(&equal)?;
    let type_ = check
        .applied(luminus_kernel::Callee::Value(former), &[of, one, other])?
        .0;
    let (Shape::Rigid(mentioned, _), _) = check.shape(former)? else {
        return Ok(None);
    };
    let Some(constructor) = check
        .run()
        .constructors(mentioned.block, mentioned.member)
        .and_then(|constructors| constructors.first())
        .map(|constructor| constructor.member)
    else {
        return Ok(None);
    };
    let target = match mentioned.block {
        None => luminus_terms::Target::Own(constructor),
        Some(block) => check.run_mut().import(block, constructor),
    };
    let proof = check
        .applied(luminus_kernel::Callee::Member(target), &[of, one])?
        .0;
    Ok(Some((proof, type_)))
}
