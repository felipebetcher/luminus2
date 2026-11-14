//! `Full(content)`: what a read asks of the cell it reads
//! (`language/proofs.md`, `Full`; `language/memory.md`, `Access`).
//!
//! A hole of `Full(content)` is decided at the end of its statement, a
//! stage of `unify.rs`, from the hypotheses of its scope. Where the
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
//! `.Initialized` of filled values, and `append`, `replicate`, `take`,
//! `drop` and `update` of filled cells. A whole array is filled where
//! `Filled` at it computes to `FilledCells`, which reads `rep` (phase
//! 23a).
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

use crate::elaboration::{Ck, Elab};
use crate::library::Name;
use crate::names::At;
use crate::unify::Own;

/// What a hole of `Full` comes to.
pub(crate) enum Decided {
    /// The type is no `Full`.
    Other,
    /// Solved.
    Full,
    /// The content is not full, or not shown full.
    NotFull,
}

/// Decides an unknown whose type is `Full(content)`, from the hypotheses
/// of its scope: a content `.Initialized(v)` with `v` filled, or the cell
/// `content_at(cells, i)` of filled cells with `i` below their length
/// (`content_of_filled_cells_is_full`).
pub(crate) fn full(check: &mut Ck<'_>, own: &Own, type_: Value<Unknown>, at: At) -> Elab<Decided> {
    let unknown = own.unknown();
    let now = check.run().statement_index;
    let Some((full_block, full)) = check.run_mut().library_member(Name::Full, Some(now)) else {
        return Ok(Decided::Other);
    };
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(asked, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(Decided::Other);
    };
    if asked.member != full
        || !asked
            .block
            .is_some_and(|block| std::sync::Arc::ptr_eq(block, full_block))
    {
        return Ok(Decided::Other);
    }
    if arguments.count() != 2 {
        return Ok(Decided::Other);
    }
    let held = check.argument_at(arguments, 0)?;
    let content = check.argument_at(arguments, 1)?;
    // A content that waits is decided when what fixes it is found.
    if check.waits_on(content)?.is_some() {
        return Ok(Decided::Other);
    }
    let proof = match initialized_value(check, content)? {
        Some(value) => {
            let Some(filled) = filled(check, own, held, value, at)? else {
                return Ok(Decided::NotFull);
            };
            let Some(constructor) = check
                .run()
                .constructors(Some(full_block), full)
                .and_then(|constructors| constructors.first())
                .map(|constructor| constructor.member)
            else {
                return Ok(Decided::Other);
            };
            let constructor = check.run_mut().import(full_block, constructor);
            check.member_at(constructor, &[held, value, filled])?
        }
        None => match cell_full(check, own, held, content, at)? {
            Some(proof) => proof,
            None => return Ok(Decided::NotFull),
        },
    };
    Ok(match check.solve_to(unknown, proof, None)? {
        Ok(()) => Decided::Full,
        Err(_) => Decided::NotFull,
    })
}

/// The value of a content written `.Initialized(v)`; none for any other.
fn initialized_value(check: &mut Ck<'_>, content: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
    let now = check.run().statement_index;
    let Some((content_block, content_member)) =
        check.run_mut().library_member(Name::Content, Some(now))
    else {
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
    let Some(read) = library_call(check, content, &[Name::ContentAt])? else {
        return Ok(None);
    };
    let [_, cells, index] = read.arguments[..] else {
        return Ok(None);
    };
    let Some(all) = cells_filled(check, own, held, cells, at)? else {
        return Ok(None);
    };
    let Some(content) = library_value(check, Name::Content, &[held])? else {
        return Ok(None);
    };
    let Some(length) = library_value(check, Name::Length, &[content, cells])? else {
        return Ok(None);
    };
    let Some(below) = library_value(check, Name::NaturalLess, &[index, length])? else {
        return Ok(None);
    };
    let Some(inside) = proved(check, below, at)? else {
        return Ok(None);
    };
    Ok(lemma(
        check,
        Name::ContentOfFilledCellsIsFull,
        &[held, cells, index, all, inside],
    )?
    .map(|(proof, _)| proof))
}

/// A proof of `Filled(value)` of a `held`: a fact in scope, `Solid` of the
/// type in scope at the value, or the one value `Filled` has where the
/// layout of the type computes and holds no array. None where none is
/// shown.
fn filled(
    check: &mut Ck<'_>,
    own: &Own,
    held: Value<Unknown>,
    value: Value<Unknown>,
    at: At,
) -> Elab<Option<Value<Unknown>>> {
    let Some(goal) = library_value(check, Name::Filled, &[held, value])? else {
        return Ok(None);
    };
    if let Some(fact) = fact(check, own, goal)? {
        return Ok(Some(fact));
    }
    if let Some(solid) = library_value(check, Name::Solid, &[held])?
        && let Some(every) = fact(check, own, solid)?
    {
        return Ok(Some(check.instance(every, &[value])?));
    }
    let _ = at;
    match check.one_value(goal) {
        Ok(found) => Ok(found),
        Err(_) => Ok(None),
    }
}

/// A proof of `FilledCells(cells)` of a `held`: a fact in scope, or the
/// cells read as written, each a lemma of the prelude: a list written out
/// of `.Initialized` of filled values, and `append`, `replicate`, `take`,
/// `drop` and `update` of filled cells. Nests once for each list inside
/// another; a list written out is read in a loop.
fn cells_filled(
    check: &mut Ck<'_>,
    own: &Own,
    held: Value<Unknown>,
    cells: Value<Unknown>,
    at: At,
) -> Elab<Option<Value<Unknown>>> {
    let Some(goal) = library_value(check, Name::FilledCells, &[held, cells])? else {
        return Ok(None);
    };
    if let Some(fact) = fact(check, own, goal)? {
        return Ok(Some(fact));
    }
    let heads = [
        Name::Append,
        Name::Replicate,
        Name::Take,
        Name::Drop,
        Name::Update,
    ];
    if let Some(call) = library_call(check, cells, &heads)? {
        let given = call.arguments.clone();
        let inner = |check: &mut Ck<'_>, list: Value<Unknown>| {
            check.nested(|check| cells_filled(check, own, held, list, at))
        };
        let arguments = match (call.name, &given[..]) {
            (Name::Append, [_, left, right]) => {
                let (Some(first), Some(second)) = (inner(check, *left)?, inner(check, *right)?)
                else {
                    return Ok(None);
                };
                (
                    Name::AppendKeepsCellsFilled,
                    vec![held, *left, *right, first, second],
                )
            }
            (Name::Replicate, [_, count, item]) => {
                let Some(value) = initialized_value(check, *item)? else {
                    return Ok(None);
                };
                let Some(here) = filled(check, own, held, value, at)? else {
                    return Ok(None);
                };
                (
                    Name::ReplicateOfFilledIsFilled,
                    vec![held, *count, value, here],
                )
            }
            (Name::Take | Name::Drop, [_, count, list]) => {
                let Some(all) = inner(check, *list)? else {
                    return Ok(None);
                };
                let name = if call.name == Name::Take {
                    Name::TakeKeepsCellsFilled
                } else {
                    Name::DropKeepsCellsFilled
                };
                (name, vec![held, *count, *list, all])
            }
            (Name::Update, [_, list, index, item]) => {
                let Some(value) = initialized_value(check, *item)? else {
                    return Ok(None);
                };
                let (Some(all), Some(here)) =
                    (inner(check, *list)?, filled(check, own, held, value, at)?)
                else {
                    return Ok(None);
                };
                (
                    Name::UpdateWithFilledKeepsCellsFilled,
                    vec![held, *list, *index, value, all, here],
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
            Name::PrependKeepsCellsFilled,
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
    library_value(check, Name::FilledCells, &[held, cells])?
        .ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// A hypothesis in scope whose type is `goal` as it stands.
fn fact(check: &mut Ck<'_>, own: &Own, goal: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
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
fn proved(check: &mut Ck<'_>, goal: Value<Unknown>, at: At) -> Elab<Option<Value<Unknown>>> {
    let trial = crate::elaboration::attempt(check);
    let made = (|| {
        let typed = check.written_typed(goal)?;
        let expected = check.as_expected(&typed)?;
        let (unknown, hole) =
            crate::expression::unknown_at(check, expected, at, crate::elaboration::Role::Made)?;
        let decided = crate::unify::in_own_scope(check, unknown, |check, own| {
            crate::decided::decided(check, own, goal, at, crate::decided::Asked::Quietly)
        })?;
        Ok::<_, crate::elaboration::Stop>((decided, hole))
    })();
    match made {
        Ok((crate::decided::Decided::Filled, hole)) => {
            crate::elaboration::keep(check, trial);
            Ok(Some(check.value(&hole)?))
        }
        Ok(_) | Err(crate::elaboration::Stop::Refusal(_)) => {
            crate::elaboration::give_up(check, trial);
            Ok(None)
        }
        Err(stop) => {
            crate::elaboration::give_up(check, trial);
            Err(stop)
        }
    }
}

/// A member of the library applied, as a value; none where the run has
/// no such member before the statement in work.
fn library_value(
    check: &mut Ck<'_>,
    name: Name,
    arguments: &[Value<Unknown>],
) -> Elab<Option<Value<Unknown>>> {
    let now = check.run().statement_index;
    let Some((block, member)) = check.run_mut().library_member(name, Some(now)) else {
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
    let Some(length) = library_call(check, atom, &[Name::Length])? else {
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
        return lemma(check, Name::ArrayLength, &[array.held, array.length, list]);
    }
    let heads = [
        Name::Append,
        Name::Replicate,
        Name::Take,
        Name::Drop,
        Name::Update,
        Name::Contents,
    ];
    let Some(inner) = library_call(check, list, &heads)? else {
        return Ok(None);
    };
    let given = &inner.arguments;
    let (name, at): (Name, Vec<Value<Unknown>>) = match (inner.name, &given[..]) {
        (Name::Append, [_, _, _]) => (Name::LengthOfAppend, given.clone()),
        (Name::Replicate, [_, _, _]) => (Name::LengthOfReplicate, given.clone()),
        (Name::Take, [held, count, items]) => (Name::LengthOfTake, vec![*held, *items, *count]),
        (Name::Drop, [held, count, items]) => (Name::LengthOfDrop, vec![*held, *items, *count]),
        (Name::Update, [_, _, _, _]) => (Name::UpdateKeepsLength, given.clone()),
        (Name::Contents, [_, _]) => (Name::ContentsKeepLength, given.clone()),
        _ => return Ok(None),
    };
    lemma(check, name, &at)
}

/// A call of one of the members of the library named, as it stands.
struct LibraryCall {
    name: Name,
    arguments: Vec<Value<Unknown>>,
}

/// The member of the library among `names` a value is a call of, with
/// its arguments; none for any other value.
fn library_call(
    check: &mut Ck<'_>,
    value: Value<Unknown>,
    names: &[Name],
) -> Elab<Option<LibraryCall>> {
    let Value::Neutral(neutral) = check.force(value)? else {
        return Ok(None);
    };
    let Some((block, member, arguments)) = crate::equality::called(check, neutral) else {
        return Ok(None);
    };
    let Some(block) = block else {
        return Ok(None);
    };
    let now = check.run().statement_index;
    for &name in names {
        let Some((home, named)) = check.run_mut().library_member(name, Some(now)) else {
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
        }));
    }
    Ok(None)
}

/// A lemma of the library at its arguments, as a hypothesis: the call
/// and its type. Only a lemma declared before the statement in work: a
/// lemma's own proof never steps by itself.
fn lemma(
    check: &mut Ck<'_>,
    name: Name,
    arguments: &[Value<Unknown>],
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let now = check.run().statement_index;
    let Some((block, member)) = check.run_mut().library_member(name, Some(now)) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    Ok(check.member_applied(target, arguments).ok())
}
