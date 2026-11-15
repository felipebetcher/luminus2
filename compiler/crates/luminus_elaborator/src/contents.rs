//! `Full(content)`: what a read asks of the cell it reads
//! (`language/proofs.md`, `Full`; `language/memory.md`, `Access`).
//!
//! A hole of `Full(content)` is decided by its decider (`deciders.rs`),
//! from the hypotheses of its scope. Where the
//! content, read at its weak head, is `.Initialized(v)`, the hole is the
//! one constructor of `Full` at `v` and a proof that `v` is filled; where
//! it is the cell `content_at(cells, i)`,
//! `content_of_filled_cells_is_full` of a proof that the cells are filled
//! and of `i` below their length, decided. A content `.Uninitialized`,
//! and one not shown full, is LUS4005. The kernel checks the term
//! written as any term.
//!
//! **Filled** (`language/proofs.md`, `Filled`). A value is filled by a
//! fact `Filled(v)` in scope, by a fact `Solid(T)` at it, or by the one
//! value `Filled(v)` has where the layout of its type computes and holds
//! no array. Cells are filled by a fact `FilledCells(cells)`, or read as
//! written by the lemmas of the prelude: a list written out of
//! `.Initialized` of filled values, `append`, `replicate`, `take`,
//! `drop` and `update` of filled cells, and `contents` of items of a type
//! `Solid` holds of, and the cells of an array in hand
//! by `held`: `Filled` at an array computes to `FilledCells` of its cells
//! (`luminus_kernel`, `rep.rs`).
//!
//! Not read yet: `held` of an array that is a parameter of a function that
//! runs. The parameter is read through its cell, so it is no name held in
//! the program (`Check::in_hand`).
//!
//! **The steps of the lengths** (`language/proofs.md`, Contents). Each
//! `length` of a content that decided arithmetic reads as an atom is
//! brought one step nearer a number by an equation the checker states,
//! a hypothesis whose proof is a lemma of the prelude at the arguments
//! of the list: of `append`, `replicate`, `take`, `drop`, `update` and
//! `contents`, each equation with no condition, and of a list whose type
//! is an `Array(T, n)`, `array_length`, the one equation of an array
//! taken on trust. The arithmetic reads the equations, and the atoms they
//! bring in are stepped in turn, so each step is a part of the list
//! before it and the steps end.
//!
//! Time: O(1) beside the weak heads of the type and of the content, and
//! the value of `Filled`, O(its fields); a step of a length, O(1) beside
//! the reading of its lemma.

use luminus_kernel::{Reading, Shape, StandsFor, Value};
use luminus_terms::Unknown;

use luminus_diagnostics::{Code, Message};

use crate::deciders::{Answer, Failure, Goal, Proof};
use crate::elaboration::{Ck, Elab};
use crate::names::At;
use crate::roles::Role;
use crate::unify::Own;

/// The decider of `Full(content)` (`deciders.rs`), from the hypotheses
/// of the goal's scope: a content `.Initialized(v)` with `v` filled, or
/// the cell `content_at(cells, i)` of filled cells with `i` below their
/// length (`content_of_filled_cells_is_full`).
pub(crate) fn full(check: &mut Ck<'_>, goal: &Goal<'_>) -> Elab<Answer> {
    let (own, at) = (goal.own(), goal.at());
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
    let proof = match initialized_value(check, content)? {
        Some(value) => {
            let Some(filled) = filled(check, own, held, value, at)? else {
                return Ok(not_full());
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
            check.member_at(constructor, &[held, value, filled])?
        }
        None => match cell_full(check, own, held, content, at)? {
            Some(proof) => proof,
            None => return Ok(not_full()),
        },
    };
    Ok(Answer::Proved(Proof::value(proof)))
}

/// The decider of `Filled(value)` (`deciders.rs`), by `filled`.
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
    Ok(match filled(check, goal.own(), held, value, goal.at())? {
        Some(proof) => Answer::Proved(Proof::value(proof)),
        None => not_full(),
    })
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

/// `Full(content_at(cells, i))` of cells shown filled, with `i` decided
/// below their length.
fn cell_full(
    check: &mut Ck<'_>,
    own: &Own,
    held: Value<Unknown>,
    content: Value<Unknown>,
    at: At,
) -> Elab<Option<Value<Unknown>>> {
    let Some(read) = library_call(check, content, &[Role::ContentAt])? else {
        return Ok(None);
    };
    let [_, cells, index] = read.arguments[..] else {
        return Ok(None);
    };
    let Some(all) = cells_filled(check, own, held, cells, at)? else {
        return Ok(None);
    };
    let Some(content) = library_value(check, Role::Content, &[held])? else {
        return Ok(None);
    };
    let Some(length) = library_value(check, Role::Length, &[content, cells])? else {
        return Ok(None);
    };
    let Some(below) = library_value(check, Role::NaturalLess, &[index, length])? else {
        return Ok(None);
    };
    let Some(inside) = proved(check, below, at)? else {
        return Ok(None);
    };
    Ok(lemma(
        check,
        Role::ContentOfFilledCellsIsFull,
        &[held, cells, index, all, inside],
    )?
    .map(|(proof, _)| proof))
}

/// A proof of `Filled(value)` of a `held`: a fact in scope, `Solid` of the
/// type in scope at the value, or the one value `Filled` has where the
/// layout of the type computes and holds no array. None where none is
/// shown.
pub(crate) fn filled(
    check: &mut Ck<'_>,
    own: &Own,
    held: Value<Unknown>,
    value: Value<Unknown>,
    at: At,
) -> Elab<Option<Value<Unknown>>> {
    let Some(goal) = library_value(check, Role::Filled, &[held, value])? else {
        return Ok(None);
    };
    if let Some(fact) = fact(check, own, goal)? {
        return Ok(Some(fact));
    }
    if let Some(solid) = library_value(check, Role::Solid, &[held])?
        && let Some(every) = fact(check, own, solid)?
    {
        return Ok(Some(check.instance(every, &[value])?));
    }
    if let Ok(Some(found)) = check.one_value(goal) {
        return Ok(Some(found));
    }
    // An array: its cells read as written, which `Filled` at the array
    // computes to (`luminus_kernel`, `rep.rs`).
    // An array inside a value nests a level: of the stack, for each.
    if let Some(element) = array_element(check, held)?
        && let Some(proof) = check.nested(|check| cells_filled(check, own, element, value, at))?
    {
        return Ok(Some(proof));
    }
    // A value the program has in hand: a name held in the program.
    if let Value::Local(local) = check.force(value)?
        && matches!(check.in_hand(local), Ok(true))
    {
        return Ok(lemma(check, Role::Held, &[held, value])?.map(|(proof, _)| proof));
    }
    Ok(None)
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

/// A proof of `FilledCells(cells)` of a `held`: a fact in scope, or the
/// cells read as written, each a lemma of the prelude: a list written out
/// of `.Initialized` of filled values, and `append`, `replicate`, `take`,
/// `drop` and `update` of filled cells. Nests once for each list inside
/// another; a list written out is read in a loop.
pub(crate) fn cells_filled(
    check: &mut Ck<'_>,
    own: &Own,
    held: Value<Unknown>,
    cells: Value<Unknown>,
    at: At,
) -> Elab<Option<Value<Unknown>>> {
    let Some(goal) = library_value(check, Role::FilledCells, &[held, cells])? else {
        return Ok(None);
    };
    if let Some(fact) = fact(check, own, goal)? {
        return Ok(Some(fact));
    }
    // An array the program has in hand: `held` of it is `Filled` at the
    // array, which is `FilledCells` of its cells by `rep`.
    if let Value::Local(local) = check.force(cells)?
        && matches!(check.in_hand(local), Ok(true))
    {
        let array = check.local_type(local);
        // Compared here, so that the block states the words of `rep` the
        // kernel reads to see the two as one.
        if let Some((proof, filled)) = lemma(check, Role::Held, &[array, cells])?
            && check.converts_as_it_stands(filled, goal)?
        {
            return Ok(Some(proof));
        }
    }
    let heads = [
        Role::Append,
        Role::Replicate,
        Role::Take,
        Role::Drop,
        Role::Update,
        Role::Contents,
    ];
    if let Some(call) = library_call(check, cells, &heads)? {
        let given = call.arguments.clone();
        let inner = |check: &mut Ck<'_>, list: Value<Unknown>| {
            check.nested(|check| cells_filled(check, own, held, list, at))
        };
        let arguments = match (call.name, &given[..]) {
            (Role::Append, [_, left, right]) => {
                let (Some(first), Some(second)) = (inner(check, *left)?, inner(check, *right)?)
                else {
                    return Ok(None);
                };
                (
                    Role::AppendKeepsCellsFilled,
                    vec![held, *left, *right, first, second],
                )
            }
            (Role::Replicate, [_, count, item]) => {
                let Some(value) = initialized_value(check, *item)? else {
                    return Ok(None);
                };
                let Some(here) = filled(check, own, held, value, at)? else {
                    return Ok(None);
                };
                (
                    Role::ReplicateOfFilledIsFilled,
                    vec![held, *count, value, here],
                )
            }
            (Role::Take | Role::Drop, [_, count, list]) => {
                let Some(all) = inner(check, *list)? else {
                    return Ok(None);
                };
                let name = if call.name == Role::Take {
                    Role::TakeKeepsCellsFilled
                } else {
                    Role::DropKeepsCellsFilled
                };
                (name, vec![held, *count, *list, all])
            }
            (Role::Update, [_, list, index, item]) => {
                let Some(value) = initialized_value(check, *item)? else {
                    return Ok(None);
                };
                let (Some(all), Some(here)) =
                    (inner(check, *list)?, filled(check, own, held, value, at)?)
                else {
                    return Ok(None);
                };
                (
                    Role::UpdateWithFilledKeepsCellsFilled,
                    vec![held, *list, *index, value, all, here],
                )
            }
            // The contents of items of a type every value of which is
            // filled: `Solid` of the type, decided.
            (Role::Contents, [_, items]) => {
                let Some(solid) = library_value(check, Role::Solid, &[held])? else {
                    return Ok(None);
                };
                let crate::deciders::Quietly::Proved(every) =
                    crate::deciders::quietly(check, solid, Some(at), None)?
                else {
                    return Ok(None);
                };
                (
                    Role::ContentsOfSolidTypeAreFilled,
                    vec![held, *items, every],
                )
            }
            _ => return Ok(None),
        };
        return Ok(lemma(check, arguments.0, &arguments.1)?.map(|(proof, _)| proof));
    }
    // A list written out: each cell `.Initialized` of a filled value, the
    // proofs folded from the end.
    let mut written = Vec::new();
    let mut rest = cells;
    loop {
        let weak = check.constructor_written(rest)?;
        let (Shape::Rigid(_, Some(fields)), _) = check.shape(weak)? else {
            return Ok(None);
        };
        match fields.count() {
            // `.Nil` at its parameter.
            1 => break,
            3 => {
                let cell = check.argument_at(fields, 1)?;
                let Some(value) = initialized_value(check, cell)? else {
                    return Ok(None);
                };
                written.push((value, check.argument_at(fields, 2)?));
                rest = check.argument_at(fields, 2)?;
            }
            _ => return Ok(None),
        }
    }
    let empty = goal_at(check, held, rest)?;
    let Some(mut proof) = check.one_value(empty).ok().flatten() else {
        return Ok(None);
    };
    for (value, after) in written.into_iter().rev() {
        let Some(here) = filled(check, own, held, value, at)? else {
            return Ok(None);
        };
        let Some((made, _)) = lemma(
            check,
            Role::PrependKeepsCellsFilled,
            &[held, value, after, here, proof],
        )?
        else {
            return Ok(None);
        };
        proof = made;
    }
    Ok(Some(proof))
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

/// A hypothesis in scope whose type is `goal` as it stands.
pub(crate) fn fact(
    check: &mut Ck<'_>,
    own: &Own,
    goal: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    let hypotheses = crate::unify::hypotheses_in_scope(check, own)?;
    for (value, type_) in hypotheses.into_iter().rev() {
        if check.converts_as_it_stands(type_, goal)? {
            return Ok(Some(value));
        }
    }
    Ok(None)
}

/// A proof of a goal of decided arithmetic, decided quietly where the
/// walk stands; none where it does not hold.
pub(crate) fn proved(
    check: &mut Ck<'_>,
    goal: Value<Unknown>,
    at: At,
) -> Elab<Option<Value<Unknown>>> {
    Ok(
        match crate::deciders::quietly(check, goal, Some(at), None)? {
            crate::deciders::Quietly::Proved(proof) => Some(proof),
            _ => None,
        },
    )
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
    Ok(Some(check.member_at(target, arguments)?))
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

/// The equation that steps `length(list)`: the lemma of the head of the
/// list at its arguments, or `array_length` of a list that is an array.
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
    let heads = [
        Role::Append,
        Role::Replicate,
        Role::Take,
        Role::Drop,
        Role::Update,
        Role::Contents,
    ];
    let Some(inner) = library_call(check, list, &heads)? else {
        return Ok(None);
    };
    let given = &inner.arguments;
    let (name, at): (Role, Vec<Value<Unknown>>) = match (inner.name, &given[..]) {
        (Role::Append, [_, _, _]) => (Role::LengthOfAppend, given.clone()),
        (Role::Replicate, [_, _, _]) => (Role::LengthOfReplicate, given.clone()),
        (Role::Take, [held, count, items]) => (Role::LengthOfTake, vec![*held, *items, *count]),
        (Role::Drop, [held, count, items]) => (Role::LengthOfDrop, vec![*held, *items, *count]),
        (Role::Update, [_, _, _, _]) => (Role::UpdateKeepsLength, given.clone()),
        (Role::Contents, [_, _]) => (Role::ContentsKeepLength, given.clone()),
        _ => return Ok(None),
    };
    lemma(check, name, &at)
}

/// A call of one of the members of the library named, as it stands.
pub(crate) struct LibraryCall {
    pub(crate) name: Role,
    pub(crate) arguments: Vec<Value<Unknown>>,
    /// The call, once bindings and lists seen as arrays are opened.
    value: Value<Unknown>,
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
        return Ok(Some(LibraryCall {
            name,
            arguments: values,
            value,
        }));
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
    Ok(check.member_applied(target, arguments).ok())
}

/// The equations that step each `content_at` among `values` to the
/// content it reads (`language/proofs.md`, Contents), in turn while a
/// step gives another: each a lemma of the prelude at the arguments of
/// the list, its condition decided by the arithmetic, and where a step
/// asks two indices equal, the proof that they are, for the closure to
/// read. A step whose condition is not decided either way is not taken.
pub(crate) fn content_steps(
    check: &mut Ck<'_>,
    values: &[Value<Unknown>],
    at: At,
) -> Elab<Vec<(Value<Unknown>, Value<Unknown>)>> {
    let mut made = Vec::new();
    let mut work: Vec<Value<Unknown>> = values.to_vec();
    // Each step reads a part of the list before it, so the work ends.
    while let Some(value) = work.pop() {
        let Some(read) = library_call(check, value, &[Role::ContentAt])? else {
            continue;
        };
        let [held, list, index] = read.arguments[..] else {
            continue;
        };
        let heads = [
            Role::Update,
            Role::Append,
            Role::Replicate,
            Role::Take,
            Role::Drop,
            Role::Contents,
        ];
        let Some(inner) = library_call(check, list, &heads)? else {
            continue;
        };
        // The list as the goal reads it, a binding or an array, is the
        // call the lemma names: an equation by conversion, for the
        // closure.
        if check.force(list)? != inner.value
            && let Some(content) = library_value(check, Role::Content, &[held])?
            && let Some(cells) = library_value(check, Role::List, &[content])?
            && let Some(same) = reflexive(check, cells, list, inner.value)?
        {
            made.push(same);
        }
        let given = inner.arguments.clone();
        let step = match (inner.name, &given[..]) {
            (Role::Update, [_, cells, written, item]) => {
                if let Some(same) = indices_equal(check, *written, index, at)? {
                    let length = length_of(check, held, *cells)?;
                    let Some(in_range) = below(check, *written, length, at)? else {
                        continue;
                    };
                    made.push(same);
                    lemma(
                        check,
                        Role::UpdateWritesItsIndex,
                        &[held, *cells, *written, *item, in_range],
                    )?
                } else if let Some(other) = indices_differ(check, *written, index, at)? {
                    let step = lemma(
                        check,
                        Role::UpdateKeepsOtherIndices,
                        &[held, *cells, *written, index, *item, other],
                    )?;
                    if let Some(next) =
                        library_value(check, Role::ContentAt, &[held, *cells, index])?
                    {
                        work.push(next);
                    }
                    step
                } else {
                    continue;
                }
            }
            (Role::Append, [_, left, right]) => {
                let length = length_of(check, held, *left)?;
                if let Some(in_left) = below(check, index, length, at)? {
                    if let Some(next) =
                        library_value(check, Role::ContentAt, &[held, *left, index])?
                    {
                        work.push(next);
                    }
                    lemma(
                        check,
                        Role::AppendKeepsLeftContents,
                        &[held, *left, *right, index, in_left],
                    )?
                } else {
                    let Some(goal) =
                        library_value(check, Role::NaturalLessOrEqual, &[length, index])?
                    else {
                        continue;
                    };
                    let Some(past) = proved(check, goal, at)? else {
                        continue;
                    };
                    lemma(
                        check,
                        Role::AppendShiftsRightContents,
                        &[held, *left, *right, index, past],
                    )?
                }
            }
            (Role::Replicate, [_, count, item]) => {
                let Some(in_range) = below(check, index, *count, at)? else {
                    continue;
                };
                lemma(
                    check,
                    Role::EveryContentOfReplicateIsValue,
                    &[held, *count, *item, index, in_range],
                )?
            }
            (Role::Take, [_, count, cells]) => {
                let Some(in_range) = below(check, index, *count, at)? else {
                    continue;
                };
                if let Some(next) = library_value(check, Role::ContentAt, &[held, *cells, index])? {
                    work.push(next);
                }
                lemma(
                    check,
                    Role::TakeKeepsContentsBelowCount,
                    &[held, *cells, *count, index, in_range],
                )?
            }
            (Role::Drop, [_, count, cells]) => lemma(
                check,
                Role::DropShiftsContentsByCount,
                &[held, *cells, *count, index],
            )?,
            (Role::Contents, [_, items]) => {
                let Some(content) = library_value(check, Role::Content, &[held])? else {
                    continue;
                };
                let _ = content;
                let Some(length) = library_value(check, Role::Length, &[held, *items])? else {
                    continue;
                };
                let Some(in_bounds) = below(check, index, length, at)? else {
                    continue;
                };
                lemma(
                    check,
                    Role::ContentsHoldInitializedElements,
                    &[held, *items, index, in_bounds],
                )?
            }
            _ => continue,
        };
        made.extend(step);
    }
    Ok(made)
}

/// `length(cells)` of cells of `held`.
fn length_of(
    check: &mut Ck<'_>,
    held: Value<Unknown>,
    cells: Value<Unknown>,
) -> Elab<Value<Unknown>> {
    let content =
        library_value(check, Role::Content, &[held])?.ok_or(luminus_kernel::Wrong::Malformed)?;
    Ok(library_value(check, Role::Length, &[content, cells])?
        .ok_or(luminus_kernel::Wrong::Malformed)?)
}

/// A proof of `NaturalLess(index, bound)`, decided; none where it is not.
fn below(
    check: &mut Ck<'_>,
    index: Value<Unknown>,
    bound: Value<Unknown>,
    at: At,
) -> Elab<Option<Value<Unknown>>> {
    let Some(goal) = library_value(check, Role::NaturalLess, &[index, bound])? else {
        return Ok(None);
    };
    proved(check, goal, at)
}

/// The proof that two indices are equal, decided, as a hypothesis; none
/// where it is not.
fn indices_equal(
    check: &mut Ck<'_>,
    one: Value<Unknown>,
    other: Value<Unknown>,
    at: At,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let Some(goal) = natural_equal(check, one, other)? else {
        return Ok(None);
    };
    Ok(proved(check, goal, at)?.map(|proof| (proof, goal)))
}

/// A proof that two indices differ, decided; none where it is not.
fn indices_differ(
    check: &mut Ck<'_>,
    one: Value<Unknown>,
    other: Value<Unknown>,
    at: At,
) -> Elab<Option<Value<Unknown>>> {
    let Some(equal) = natural_equal(check, one, other)? else {
        return Ok(None);
    };
    let Some(goal) = library_value(check, Role::Not, &[equal])? else {
        return Ok(None);
    };
    proved(check, goal, at)
}

/// `Equal(one, other)` at the `Natural`.
fn natural_equal(
    check: &mut Ck<'_>,
    one: Value<Unknown>,
    other: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    let Some(natural) = library_value(check, Role::Natural, &[])? else {
        return Ok(None);
    };
    let Some(equal) = crate::expression::role_mention(check, Role::Equal)? else {
        return Ok(None);
    };
    let equal = check.value(&equal)?;
    Ok(check.equal(equal, [natural, one, other])?)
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
    let Some(type_) = check.equal(former, [of, one, other])? else {
        return Ok(None);
    };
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
    let proof = check.member_at(target, &[of, one])?;
    Ok(Some((proof, type_)))
}
