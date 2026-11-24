//! Decided equality (`language/proofs.md`, Decided equality, Decided
//! holes: Under parameters, Contradiction): a goal decided by the
//! congruence closure of the equations and the differences in scope, its
//! explanation written as the proof, which the checker checks as any term.
//!
//! - **The goal.** A goal of function type is decided under its binders,
//!   each a hypothesis there, and its proof is the function of them. Then
//!   `Equal(a, b)` at any type is proved by the chain the closure finds
//!   between its sides, `Empty` by a contradiction of the hypotheses, and
//!   any other proposition by a contradiction too, as the `match` with no
//!   branch on the proof of `Empty`.
//! - **The hypotheses** are those in scope (`hypothesis.rs`, `in_scope`)
//!   and the binders opened: an `Equal` is an equation; a function of one
//!   `Equal` to `Empty` a difference; a function of the fields of a
//!   constructor and of an `Equal` of a value with the constructor at them
//!   to `Empty`, a hypothesis of a default branch, says the value is no
//!   value of it; an `Empty` is the contradiction itself.
//! - **The reading.** Each side is read at its weak head and interned as
//!   nodes of the closure (`luminus_decide`, `closure.rs`): a `type`, a
//!   constructor or a stuck call of a member given all its arguments is
//!   its head applied to the nodes of its arguments, each read at the type
//!   its binder gives; anything else is a leaf, one for each value at each
//!   type. What congruence does at each argument of a head is read off the
//!   head's type: a binder the result or a later binder reads is fixed, a
//!   proposition is skipped, any other compared. A constructor states its
//!   `type` and its number, and takes apart each field whose type reads no
//!   other field. The reading waits on each hole it meets
//!   (`luminus_checker::Reader`), so what it reads stays as read, and a
//!   proof found stays found.
//! - **The proof.** Each step of the explanation is a term: an equation
//!   given is its hypothesis, a symmetry and a transitivity are calls of
//!   the lemmas the library plays those roles with, a congruence is a call
//!   of `congruence` over the function of one argument that differs, in
//!   turn where several do, and a field of an equation of two calls of one
//!   constructor is that field of its proof, which the row of `Equal` at
//!   constructors gives. Two constructors of one type made equal are
//!   refuted by the `match` with no branch on the proof of their equation,
//!   a difference by applying it to the proof of its sides, and an
//!   exclusion by applying it to the fields of the call it excludes and to
//!   the proof of its value equal to that call. A goal of another form than
//!   `Empty` is the `match` with no branch on the refutation. Each value
//!   is written back at the hole's scope through the walks of `rename.rs`.
//! - **Not written yet**: a value its own part (`Conflict::Cycle`), an
//!   argument whose type a later argument reads (cast positions), and the
//!   equations the closure and the arithmetic share.
//! - **What the checker checks** is that term at the hole's type: the
//!   rules of a call, a projection, a function and a `match`. Nothing of
//!   the search is trusted.
//!
//! Time: the reading, O(the values read), each head's type read once; the
//! closure, O(n log n) in the nodes; the proof, O(its steps), each a call
//! over the values it names, written back. Space: the nodes and the proof.

use luminus_checker::{
    Closure as ValueClosure, Comparison, Elimination, Global, Head, Instance, Node, NumberType,
    Reader, Value, Wrong,
};
use luminus_decide::closure::{
    By, Closed, Closure, Conflict, Constructor, HeadForm, Node as ClosureNode, Position,
};
use luminus_elaborator::Role;
use luminus_rules::{Array, Dictionary, Refusal, indices, region, waits};
use luminus_structures::Identified;
use luminus_terms::{Binder, Declaration, Default, Form, Known, Target, Term};

use crate::Elaborating;
use crate::holes::Hole;
use crate::rename::{Inversion, Unifying};

/// The merges the closure of one goal makes: past them, it says nothing.
const MERGES: u64 = 1 << 20;

/// A node read: its value, the type it was read at, and where it is a
/// call, its head and the place of its arguments among the arguments read
/// (`Called`).
#[derive(Clone, Copy, Debug)]
struct Entry {
    /// The value and its type at their weak heads, which the closure reads.
    value: Value,
    type_: Value,
    /// The value and its type as they were met, which the proof writes:
    /// a variable a refinement decides is written as the variable.
    written: Value,
    written_type: Value,
    called: Option<Called>,
}

/// A call: its head, and the place of its arguments among those read.
#[derive(Clone, Copy, Debug)]
struct Called {
    head: u32,
    start: u32,
    count: u32,
}

/// A head read: the member, the value of its mention, the place of its
/// positions among those read, and where it is a constructor, its
/// `type`, its number and how many of its arguments are parameters.
#[derive(Clone, Copy, Debug)]
struct HeadRead {
    mention: Value,
    start: u32,
    count: u32,
    constructor: Option<(u32, u32, u32)>,
}

/// What congruence does at one argument of a head (`Position`), with
/// whether a compared one is taken apart where the head is a constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    Compared { apart: bool },
    Skipped,
    Fixed,
}

/// A hypothesis given to the closure: its proof, written at the base of
/// the proof, and the nodes it names.
#[derive(Clone, Copy, Debug)]
enum Given {
    /// An equation of the two nodes.
    Equation(Term, u32, u32),
    /// A function of an equation of the two nodes to `Empty`.
    Difference(Term, u32, u32),
    /// A function of the fields of a constructor, of that `type` and
    /// number, and of an equation of the node with the constructor at
    /// them, to `Empty`: the node is no value of the constructor.
    Exclusion(Term, u32, u32, u32),
}

/// What a hypothesis of function type to `Empty` says.
#[derive(Clone, Copy, Debug)]
enum Refuting {
    /// The two nodes differ.
    Difference(u32, u32),
    /// The node is no value of the constructor of that `type` and number.
    Exclusion(u32, u32, u32),
}

/// What a function type to `Empty` says to the closure: of one binder, an
/// `Equal`, a difference; of the fields of a constructor then an `Equal`
/// of a value with the constructor at them, an exclusion (`language/
/// syntax.md`, `match`, the hypotheses of a default branch). None where
/// it is neither.
#[waits]
fn refuting<'w, 'b>(
    world: &'w Elaborating<'b>,
    (reader, member): (Reader<'w, 'b>, luminus_terms::Member),
    mut reading: Reading,
    closure: ValueClosure,
) -> Result<(Reading, Option<Refuting>), Refusal> {
    let checker = &world.world;
    let fault = move |wrong| checker.member_fault(member, wrong);
    let store = reader.store();
    let count = reader.binders(closure);
    if count == 0 {
        return Ok((reading, None));
    }
    // The binders, each a new variable.
    let mut inside = reader;
    let mut variables: Array<Value> = Array::new();
    let mut last = None;
    for at in indices(0..count) {
        let before = reader.region.freeze(variables.read(world));
        let type_ = inside.binder_type(closure, before).await.map_err(fault)?;
        variables = variables.with(store.variable(inside.depth), world);
        inside = Reader {
            context: checker.bind(inside.context, type_, None),
            depth: inside.depth + 1,
            ..inside
        };
        if at + 1 == count {
            last = Some(type_);
        }
    }
    let all = reader.region.freeze(variables.read(world));
    let result = inside.result(closure, all).await.map_err(fault)?;
    let result = inside.weak_head(result).await.map_err(fault)?;
    if !matches!(known_of(inside, result), Some((Known::Empty, _))) {
        return Ok((reading, None));
    }
    let Some(equation) = last else {
        return Ok((reading, None));
    };
    let equation = inside.weak_head(equation).await.map_err(fault)?;
    let Some((Known::Equal { .. }, [of, left, right])) = known_of(inside, equation) else {
        return Ok((reading, None));
    };
    if count == 1 {
        let (next, left) = read(world, (reader, member), reading, (left, of)).await?;
        let (next, right) = read(world, (reader, member), next, (right, of)).await?;
        return Ok((next, Some(Refuting::Difference(left, right))));
    }
    // The constructor at the fields, each the variable of a binder in
    // order, of a value that names none of them.
    let right = inside.weak_head(right).await.map_err(fault)?;
    let Node::Rigid {
        global,
        instance,
        arguments,
    } = store.node(right)
    else {
        return Ok((reading, None));
    };
    let (next, head) = head_read(world, (reader, member), reading, (global, instance)).await?;
    reading = next;
    let Some((head, _)) = head else {
        return Ok((reading, None));
    };
    let Some((of_type, number, parameters)) = reading.heads.read(world)[head as usize].constructor
    else {
        return Ok((reading, None));
    };
    let arguments = reader.region.freeze(store.list(arguments));
    let fields = &arguments[(parameters as usize).min(arguments.len())..];
    if fields.len() + 1 != count {
        return Ok((reading, None));
    }
    for at in indices(0..fields.len()) {
        let field = inside.holes_read(fields[at]).await.map_err(fault)?;
        if store.variable_level(field) != Some(reader.depth + at as u32) {
            return Ok((reading, None));
        }
    }
    let left = inside.holes_read(left).await.map_err(fault)?;
    for at in indices(0..count - 1) {
        if inside
            .names_variable(left, reader.depth + at as u32)
            .await
            .map_err(fault)?
        {
            return Ok((reading, None));
        }
    }
    let (next, node) = read(world, (reader, member), reading, (left, of)).await?;
    Ok((next, Some(Refuting::Exclusion(node, of_type, number))))
}

/// What the goal asks, under the binders opened.
#[derive(Clone, Copy, Debug)]
enum Asks {
    /// Two nodes equal.
    Equal(u32, u32),
    /// `Empty`.
    Empty,
    /// Any other proposition: a contradiction.
    Other,
}

/// A step of the explanation, its nodes as entries read, and the place of
/// its congruence's pairs among those kept.
#[derive(Clone, Copy, Debug)]
struct Step {
    left: u32,
    right: u32,
    by: StepBy,
}

#[derive(Clone, Copy, Debug)]
enum StepBy {
    Given(u32),
    Symmetry(u32),
    Transitivity(u32, u32),
    Congruence { start: u32, count: u32 },
    Field { step: u32, position: u32 },
}

/// What the closure found: the steps, and what the last proves.
#[derive(Clone, Copy, Debug)]
enum Found {
    /// The goal's two sides, by the last step, or one node, by
    /// reflexivity.
    Equal {
        by_steps: bool,
    },
    /// A contradiction: two constructors of one type, by the last step;
    /// the difference given at that place, its sides by the last step or
    /// one node; or a hypothesis of `Empty`, written.
    Disjoint,
    Differs {
        given: u32,
        by_steps: bool,
    },
    /// The exclusion given at that place, of a node in one class with a
    /// call of the constructor it excludes, that entry: by the last step,
    /// or one node.
    Excluded {
        given: u32,
        call: u32,
        by_steps: bool,
    },
    Empty(Term),
}

/// What is read for the closure.
#[derive(Clone, Copy)]
struct Reading {
    entries: Array<Entry>,
    arguments: Array<u32>,
    heads: Array<HeadRead>,
    places: Array<Place>,
    leaves: Dictionary<(Identified<Value>, Identified<Value>), u32>,
    calls: Dictionary<(Identified<Value>, Identified<Value>), u32>,
    by_member: Dictionary<Global, u32>,
    /// The leaves, in order: a value is the leaf of one that converts
    /// with it at a type that converts.
    leaf_list: Array<u32>,
    formers: Dictionary<Global, u32>,
    given: Array<Given>,
}

/// The proof of the goal `goal` of `hole` by the closure of the equations
/// and differences in scope, written at the hole's scope; none where the
/// closure does not decide it.
#[waits]
pub(crate) fn proved<'w, 'b>(
    world: &'w Elaborating<'b>,
    (cell, hole): (luminus_rules::Cell, Hole),
    goal: Value,
    refined: Array<bool>,
) -> Result<Option<Term>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let depth = checker.scope_depth(hole.scope);
    let mut reader = Reader::of(checker, under).in_run(region().await);
    let store = reader.store();
    // The binders of a goal of function type, each a new variable.
    let mut opened: Array<(Value, luminus_terms::Kinded<luminus_rules::Cell>)> = Array::new();
    let mut proved = goal;
    loop {
        let head = reader.weak_head(proved).await.map_err(fault)?;
        let Node::FunctionType { kind, closure } = store.node(head) else {
            break;
        };
        let count = reader.binders(closure);
        let mut variables: Array<Value> = Array::new();
        for at in indices(0..count) {
            let before = reader.region.freeze(variables.read(world));
            let type_ = reader.binder_type(closure, before).await.map_err(fault)?;
            let variable = store.variable(reader.depth);
            reader = Reader {
                context: checker.bind(reader.context, type_, None),
                depth: reader.depth + 1,
                ..reader
            };
            variables = variables.with(variable, world);
            // Each binder's kind is the function type's, kept on the first.
            let kind = if at == 0 {
                kind.written()
            } else {
                luminus_terms::Kinded::Is(luminus_terms::Kind::Erased)
            };
            opened = opened.with((type_, kind), world);
        }
        let all = reader.region.freeze(variables.read(world));
        proved = reader.result(closure, all).await.map_err(fault)?;
    }
    let base = reader.depth;
    let mut reading = Reading {
        entries: Array::new(),
        arguments: Array::new(),
        heads: Array::new(),
        places: Array::new(),
        leaves: Dictionary::new(),
        calls: Dictionary::new(),
        by_member: Dictionary::new(),
        leaf_list: Array::new(),
        formers: Dictionary::new(),
        given: Array::new(),
    };
    let head = reader.weak_head(proved).await.map_err(fault)?;
    let asks = match known_of(reader, head) {
        Some((Known::Equal { .. }, [of, left, right])) => {
            let left = {
                let (next, node) = read(world, (reader, member), reading, (left, of)).await?;
                reading = next;
                node
            };
            let right = {
                let (next, node) = read(world, (reader, member), reading, (right, of)).await?;
                reading = next;
                node
            };
            Asks::Equal(left, right)
        }
        Some((Known::Empty, _)) => Asks::Empty,
        _ => Asks::Other,
    };
    // The hypotheses: those in scope, then the binders opened.
    let in_scope = crate::hypothesis::in_scope(world, hole).await?;
    let mut empty: Option<Term> = None;
    for at in indices(0..in_scope.len() + opened.len()) {
        let (term, type_) = match at.checked_sub(in_scope.len()) {
            None => {
                let (term, type_) = in_scope.read(world)[at];
                let Some(term) = deeper(world, term, base - depth) else {
                    continue;
                };
                (term, type_)
            }
            Some(binder) => {
                let level = depth + binder as u32;
                let Ok(term) = checker.growing().variable(base, base - 1 - level) else {
                    continue;
                };
                (term, opened.read(world)[binder].0)
            }
        };
        let head = reader.weak_head(type_).await.map_err(fault)?;
        match known_of(reader, head) {
            Some((Known::Equal { .. }, [of, left, right])) => {
                let left = {
                    let (next, node) = read(world, (reader, member), reading, (left, of)).await?;
                    reading = next;
                    node
                };
                let right = {
                    let (next, node) = read(world, (reader, member), reading, (right, of)).await?;
                    reading = next;
                    node
                };
                reading.given = reading
                    .given
                    .with(Given::Equation(term, left, right), world);
            }
            Some((Known::Empty, _)) => {
                empty.get_or_insert(term);
            }
            _ => {
                let Node::FunctionType { closure, .. } = store.node(head) else {
                    continue;
                };
                let (next, said) = refuting(world, (reader, member), reading, closure).await?;
                reading = next;
                if let Some(said) = said {
                    let given = match said {
                        Refuting::Difference(left, right) => Given::Difference(term, left, right),
                        Refuting::Exclusion(node, of, number) => {
                            Given::Exclusion(term, node, of, number)
                        }
                    };
                    reading.given = reading.given.with(given, world);
                }
            }
        }
    }
    let found = match empty {
        Some(term) => Some((Found::Empty(term), Array::new(), Array::new())),
        None => closed(world, reading, asks).map_err(|Stopped| fault(Wrong::Bound))?,
    };
    let Some((found, steps, pairs)) = found else {
        return Ok(None);
    };
    // The writing of the proof.
    let variables = reader.region.freeze(
        &(0..base)
            .map(|level| store.variable(level))
            .collect::<Vec<Value>>(),
    );
    let refined = reader.region.freeze(
        &(0..base as usize)
            .map(|place| refined.read(world).get(place).copied().unwrap_or(false))
            .collect::<Vec<bool>>(),
    );
    let writing = Unifying::writing(reader, world);
    let Some(inversion) = writing.invert((variables, refined), base, cell) else {
        return Ok(None);
    };
    let Some(lemmas) = Lemmas::of(world, hole) else {
        return Ok(None);
    };
    let writer = Writer {
        world,
        writing,
        inversion,
        reading,
        steps,
        pairs,
        lemmas,
        base,
    };
    let Some(written) = writer.steps().await.map_err(fault)? else {
        return Ok(None);
    };
    let last = |written: Array<Term>| written.read(world).last().copied();
    let body = match (found, asks) {
        (Found::Equal { by_steps: true }, _) => last(written),
        (Found::Equal { by_steps: false }, Asks::Equal(left, right)) => {
            writer.reflexivity([left, right]).await.map_err(fault)?
        }
        (Found::Equal { by_steps: false }, _) => None,
        (Found::Disjoint, _) => match last(written) {
            Some(proof) => writer.no_branch(proof, proved).await.map_err(fault)?,
            None => None,
        },
        (refuted, asks) => {
            let empty = match refuted {
                Found::Empty(term) => Some(term),
                Found::Differs { given, by_steps } => {
                    match reading.given.read(world)[given as usize] {
                        Given::Difference(difference, left, right) => {
                            let proof = match by_steps {
                                true => last(written),
                                false => writer.reflexivity([left, right]).await.map_err(fault)?,
                            };
                            proof.map(|proof| checker.growing().application(difference, &[proof]))
                        }
                        Given::Equation(..) | Given::Exclusion(..) => None,
                    }
                }
                Found::Excluded {
                    given,
                    call,
                    by_steps,
                } => match reading.given.read(world)[given as usize] {
                    Given::Exclusion(exclusion, node, ..) => {
                        let proof = match by_steps {
                            true => last(written),
                            false => writer.reflexivity([node, call]).await.map_err(fault)?,
                        };
                        match proof {
                            Some(proof) => writer
                                .excluded(exclusion, call, proof)
                                .await
                                .map_err(fault)?,
                            None => None,
                        }
                    }
                    Given::Equation(..) | Given::Difference(..) => None,
                },
                Found::Equal { .. } | Found::Disjoint => None,
            };
            match (empty, asks) {
                (Some(empty), Asks::Empty) => Some(empty),
                (Some(empty), _) => writer.no_branch(empty, proved).await.map_err(fault)?,
                (None, _) => None,
            }
        }
    };
    let Some(mut body) = body else {
        return Ok(None);
    };
    // The function of the binders opened, innermost last.
    if !opened.is_empty() {
        let mut binders: Array<Binder> = Array::new();
        for at in indices(0..opened.len()) {
            let (type_, _) = opened.read(world)[at];
            let Ok(type_) = writing
                .rename(type_, inversion.under(depth + at as u32))
                .await
                .map_err(fault)?
            else {
                return Ok(None);
            };
            binders = binders.with(binder(type_), world);
        }
        let kind = opened.read(world)[0].1;
        body = checker.growing().function(kind, binders.read(world), body);
    }
    Ok(Some(body))
}

/// A binder of `type_`, with no name.
fn binder(type_: Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        default: Default::Written,
    }
}

/// The known name a value at its weak head is, a `type` applied, with its
/// arguments where they are three.
fn known_of(reader: Reader<'_, '_>, head: Value) -> Option<(Known, [Value; 3])> {
    let Node::Rigid {
        global, arguments, ..
    } = reader.store().node(head)
    else {
        return None;
    };
    let known = reader.known(global)?;
    let arguments = reader.store().list(arguments);
    let three = match *arguments {
        [of, left, right] => [of, left, right],
        _ => [head, head, head],
    };
    Some((known, three))
}

/// A hypothesis written `depth` binders deep, a variable or a field of
/// one, written `by` binders deeper.
fn deeper(world: &Elaborating<'_>, term: Term, by: u32) -> Option<Term> {
    if by == 0 {
        return Some(term);
    }
    let written = world.world.growing();
    let mut fields = Vec::new();
    let mut at = term;
    loop {
        match written.form(at) {
            Form::Projection { value, field } => {
                fields.push(field);
                at = value;
            }
            Form::Variable(index) => {
                let free = written.free_range(at);
                let mut term = written.variable(free + by, index + by).ok()?;
                for &field in fields.iter().rev() {
                    term = written.projection(term, field);
                }
                return Some(term);
            }
            _ => return None,
        }
    }
}

/// The node of `value` read at `type_`, each part read before the call
/// that holds it, by a loop over a stack.
#[waits]
fn read<'w, 'b>(
    world: &'w Elaborating<'b>,
    (reader, member): (Reader<'w, 'b>, luminus_terms::Member),
    mut reading: Reading,
    (value, type_): (Value, Value),
) -> Result<(Reading, u32), Refusal> {
    let checker = &world.world;
    let fault = move |wrong| checker.member_fault(member, wrong);
    let store = reader.store();
    // Each frame: a value at a type, and once its arguments are pushed, its
    // head and how many they are.
    #[allow(clippy::type_complexity)]
    let mut stack: Array<((Value, Value), (Value, Value), Option<(u32, u32)>)> =
        Array::of([((value, type_), (value, type_), None)], world);
    let mut done: Array<u32> = Array::new();
    while let Some(&((written, written_type), (value, type_), pushed)) = stack.read(world).last() {
        stack = stack.prefix(stack.len() - 1);
        if let Some((head, count)) = pushed {
            let arguments = &done.read(world)[done.len() - count as usize..];
            let start = reading.arguments.len() as u32;
            for &argument in arguments {
                reading.arguments = reading.arguments.with(argument, world);
            }
            done = done.prefix(done.len() - count as usize);
            let entry = reading.entries.len() as u32;
            reading.entries = reading.entries.with(
                Entry {
                    value,
                    type_,
                    written,
                    written_type,
                    called: Some(Called { head, start, count }),
                },
                world,
            );
            reading.calls = reading
                .calls
                .insert((Identified(value), Identified(type_)), entry, world)
                .insert((Identified(written), Identified(type_)), entry, world);
            done = done.with(entry, world);
            continue;
        }
        let type_ = reader.weak_head(type_).await.map_err(fault)?;
        if let Some(entry) = reading
            .leaves
            .get(&(Identified(value), Identified(type_)), world)
            .or_else(|| {
                reading
                    .calls
                    .get(&(Identified(value), Identified(type_)), world)
            })
        {
            done = done.with(entry, world);
            continue;
        }
        // A number is one to the closure, which does not open it: the
        // arithmetic reads it.
        let number = matches!(
            reader.number_type(type_).await.map_err(fault)?,
            NumberType::Natural(_) | NumberType::Integer { .. }
        );
        let value = match number {
            true => reader.holes_read(value).await.map_err(fault)?,
            false => reader.weak_head(value).await.map_err(fault)?,
        };
        if let Some(entry) = reading
            .leaves
            .get(&(Identified(value), Identified(type_)), world)
            .or_else(|| {
                reading
                    .calls
                    .get(&(Identified(value), Identified(type_)), world)
            })
        {
            reading.calls =
                reading
                    .calls
                    .insert((Identified(written), Identified(type_)), entry, world);
            done = done.with(entry, world);
            continue;
        }
        let called = match store.node(value) {
            Node::Rigid {
                global,
                instance,
                arguments,
            } => Some((global, instance, arguments)),
            Node::Waits {
                head: Head::Global(global, instance),
                spine,
            } => match store.eliminations(spine)[..] {
                [Elimination::Apply(arguments)] => Some((global, instance, arguments)),
                _ => None,
            },
            _ => None,
        };
        let applied = match called.filter(|_| !number) {
            Some((global, instance, arguments)) => {
                let arguments = reader.region.freeze(store.list(arguments));
                let (next, read) =
                    head_read(world, (reader, member), reading, (global, instance)).await?;
                reading = next;
                match read {
                    Some((head, closure)) if !arguments.is_empty() => {
                        let HeadRead { count, .. } = reading.heads.read(world)[head as usize];
                        match count as usize == arguments.len() {
                            true => Some((head, closure, arguments)),
                            false => None,
                        }
                    }
                    _ => None,
                }
            }
            None => None,
        };
        let Some((head, closure, arguments)) = applied else {
            let mut met: Option<u32> = None;
            for at in indices(0..reading.leaf_list.len()) {
                let leaf = reading.leaf_list.read(world)[at];
                let other = reading.entries.read(world)[leaf as usize];
                let depth = reader.depth;
                // Two numbers are one where the arithmetic says so, which
                // the closure does not ask: by identity, or as one variable.
                let same = match number {
                    true => {
                        let level = |value| store.variable_level(value);
                        level(other.value).is_some()
                            && level(other.value) == level(value)
                            && reader
                                .compare(depth, other.type_, type_, Comparison::Same)
                                .await
                                .map_err(fault)?
                    }
                    false => {
                        reader
                            .compare(depth, other.type_, type_, Comparison::Same)
                            .await
                            .map_err(fault)?
                            && reader
                                .compare(depth, other.value, value, Comparison::Same)
                                .await
                                .map_err(fault)?
                    }
                };
                if same {
                    met = Some(leaf);
                    break;
                }
            }
            if let Some(leaf) = met {
                reading.leaves = reading
                    .leaves
                    .insert((Identified(value), Identified(type_)), leaf, world)
                    .insert((Identified(written), Identified(type_)), leaf, world);
                done = done.with(leaf, world);
                continue;
            }
            let entry = reading.entries.len() as u32;
            reading.leaf_list = reading.leaf_list.with(entry, world);
            reading.entries = reading.entries.with(
                Entry {
                    value,
                    type_,
                    written,
                    written_type,
                    called: None,
                },
                world,
            );
            reading.leaves = reading
                .leaves
                .insert((Identified(value), Identified(type_)), entry, world)
                .insert((Identified(written), Identified(type_)), entry, world);
            done = done.with(entry, world);
            continue;
        };
        stack = stack.with(
            (
                (written, written_type),
                (value, type_),
                Some((head, arguments.len() as u32)),
            ),
            world,
        );
        // Each argument at the type its binder gives at the arguments
        // before it; the first read first.
        let mut types: Array<Value> = Array::new();
        for at in indices(0..arguments.len()) {
            let before = &arguments[..at];
            let argument_type = reader.binder_type(closure, before).await.map_err(fault)?;
            types = types.with(argument_type, world);
        }
        for at in (0..arguments.len()).rev() {
            let argument = (arguments[at], types.read(world)[at]);
            stack = stack.with((argument, argument, None), world);
        }
    }
    Ok((reading, done.read(world)[0]))
}

/// The head of a member under an instance, read once: what congruence
/// does at each of its arguments, read off its type, and where it is a
/// constructor, its `type`, number and parameters; with the closure of
/// its function type. None where its type is no function type.
#[waits]
fn head_read<'w, 'b>(
    world: &'w Elaborating<'b>,
    (reader, member): (Reader<'w, 'b>, luminus_terms::Member),
    mut reading: Reading,
    (global, instance): (Global, Instance),
) -> Result<(Reading, Option<(u32, ValueClosure)>), Refusal> {
    let checker = &world.world;
    let fault = move |wrong| checker.member_fault(member, wrong);
    let store = reader.store();
    let declared = reader
        .declared_type(global, instance)
        .await
        .map_err(fault)?;
    let declared = reader.weak_head(declared).await.map_err(fault)?;
    let Node::FunctionType { closure, .. } = store.node(declared) else {
        return Ok((reading, None));
    };
    if let Some(head) = reading.by_member.get(&global, world) {
        return Ok((reading, Some((head, closure))));
    }
    let count = reader.binders(closure);
    // The binders, each a new variable, and their types.
    let mut inside = reader;
    let mut variables: Array<Value> = Array::new();
    let mut types: Array<Value> = Array::new();
    for at in indices(0..count) {
        let before = reader.region.freeze(&variables.read(world)[..at]);
        let type_ = inside.binder_type(closure, before).await.map_err(fault)?;
        types = types.with(type_, world);
        variables = variables.with(store.variable(inside.depth), world);
        inside = Reader {
            context: checker.bind(inside.context, type_, None),
            depth: inside.depth + 1,
            ..inside
        };
    }
    let all = reader.region.freeze(variables.read(world));
    let result = inside.result(closure, all).await.map_err(fault)?;
    let (constructor, quotient) = match reader.declaration(global).await.map_err(fault)? {
        Some((Declaration::Constructor { former, number, .. }, _)) => {
            let parameters = reader
                .parameters_of_constructor(global)
                .await
                .map_err(fault)?;
            let former = Global {
                source: global.source,
                member: former,
            };
            let next = reading.formers.len() as u32;
            let of = reading.formers.get(&former, world).unwrap_or(next);
            reading.formers = reading.formers.insert(former, of, world);
            // `.Class` of a quotient is taken apart by no equation
            // (`language/theory.md`, Conversion and equality).
            let quotient = matches!(reader.known(former), Some(Known::Quotient { .. }));
            (Some((of, number, parameters)), quotient)
        }
        _ => (None, false),
    };
    // A binder the result reads, or a later binder, is fixed; a
    // proposition is skipped; any other compared, and taken apart where
    // the head is a constructor, the binder is a field and its type reads
    // no other field.
    let start = reading.places.len() as u32;
    for at in indices(0..count) {
        let level = reader.depth + at as u32;
        let mut read_after = inside.names_variable(result, level).await.map_err(fault)?;
        for later in indices(at + 1..count) {
            if read_after {
                break;
            }
            let later_type = types.read(world)[later];
            read_after = inside
                .names_variable(later_type, level)
                .await
                .map_err(fault)?;
        }
        let proposition = inside
            .is_proposition(types.read(world)[at])
            .await
            .map_err(fault)?;
        let place = if read_after {
            Place::Fixed
        } else if proposition {
            Place::Skipped
        } else {
            let apart = match constructor {
                Some((_, _, parameters)) if !quotient && at as u32 >= parameters => {
                    let mut reads_field = false;
                    for field in indices(parameters as usize..at) {
                        if reads_field {
                            break;
                        }
                        reads_field = inside
                            .names_variable(types.read(world)[at], reader.depth + field as u32)
                            .await
                            .map_err(fault)?;
                    }
                    !reads_field
                }
                _ => false,
            };
            Place::Compared { apart }
        };
        reading.places = reading.places.with(place, world);
    }
    let mention = reader.mention(global, instance).await.map_err(fault)?;
    let head = reading.heads.len() as u32;
    reading.heads = reading.heads.with(
        HeadRead {
            mention,
            start,
            count: count as u32,
            constructor,
        },
        world,
    );
    reading.by_member = reading.by_member.insert(global, head, world);
    Ok((reading, Some((head, closure))))
}

/// The closure spent its merges: it says nothing, and the goal is refused
/// as stopped.
struct Stopped;

/// What the closure of what was read found of `asks`, with its steps and
/// the pairs of its congruences. None where it decides nothing.
#[allow(clippy::type_complexity)]
fn closed(
    world: &Elaborating<'_>,
    reading: Reading,
    asks: Asks,
) -> Result<Option<(Found, Array<Step>, Array<(u32, u32)>)>, Stopped> {
    let entries = reading.entries.read(world);
    let mut closure = Closure::new();
    let heads: Vec<luminus_decide::closure::Head> = reading
        .heads
        .read(world)
        .iter()
        .map(|head| {
            let places = &reading.places.read(world)
                [head.start as usize..(head.start + head.count) as usize];
            let positions = places
                .iter()
                .map(|place| match place {
                    Place::Compared { .. } => Position::Compared { number: false },
                    Place::Skipped => Position::Skipped,
                    Place::Fixed => Position::Fixed,
                })
                .collect();
            let constructor = head
                .constructor
                .map(|(of, number, parameters)| Constructor {
                    of,
                    number,
                    fields: (0..head.count).map(|at| at >= parameters).collect(),
                    taken_apart: places
                        .iter()
                        .map(|place| matches!(place, Place::Compared { apart: true }))
                        .collect(),
                });
            closure.head(HeadForm {
                positions,
                constructor,
            })
        })
        .collect();
    // The node of each entry, and the first entry of each node.
    let mut node_of: Vec<ClosureNode> = Vec::with_capacity(entries.len());
    let mut entry_of: Vec<u32> = Vec::new();
    for (at, entry) in entries.iter().enumerate() {
        let node = match entry.called {
            None => closure.leaf(),
            Some(Called { head, start, count }) => {
                let arguments: Vec<ClosureNode> = reading.arguments.read(world)
                    [start as usize..(start + count) as usize]
                    .iter()
                    .map(|&argument| node_of[argument as usize])
                    .collect();
                closure.apply(heads[head as usize], &arguments)
            }
        };
        node_of.push(node);
        // The closure numbers its nodes as they are made, and gives a call
        // met again the node it made first.
        if node.0 as usize == entry_of.len() {
            entry_of.push(at as u32);
        }
    }
    let given = reading.given.read(world);
    for item in given {
        match *item {
            Given::Equation(_, left, right) => {
                closure.equation(node_of[left as usize], node_of[right as usize]);
            }
            Given::Difference(_, left, right) => {
                closure.difference(node_of[left as usize], node_of[right as usize]);
            }
            Given::Exclusion(_, node, of, number) => {
                closure.excluded(node_of[node as usize], of, number);
            }
        }
    }
    // The places among the given of the equations and of the differences.
    let equations: Vec<u32> = given
        .iter()
        .enumerate()
        .filter(|(_, item)| matches!(item, Given::Equation(..)))
        .map(|(at, _)| at as u32)
        .collect();
    let differences: Vec<u32> = given
        .iter()
        .enumerate()
        .filter(|(_, item)| matches!(item, Given::Difference(..)))
        .map(|(at, _)| at as u32)
        .collect();
    let exclusions: Vec<u32> = given
        .iter()
        .enumerate()
        .filter(|(_, item)| matches!(item, Given::Exclusion(..)))
        .map(|(at, _)| at as u32)
        .collect();
    let closing = closure.close(MERGES);
    let explained = |left: ClosureNode, right: ClosureNode| closure.explain(left, right);
    let (found, explanation) = match closing {
        Closed::Stopped => return Err(Stopped),
        Closed::Contradiction(Conflict::Disjoint(left, right)) => {
            let Some((steps, _)) = explained(left, right) else {
                return Ok(None);
            };
            (Found::Disjoint, Some(steps))
        }
        Closed::Contradiction(Conflict::Differs(place)) => {
            let (left, right) = closure.difference_given(place);
            let given = differences[place as usize];
            match explained(left, right) {
                Some((steps, _)) => (
                    Found::Differs {
                        given,
                        by_steps: true,
                    },
                    Some(steps),
                ),
                None if left == right => (
                    Found::Differs {
                        given,
                        by_steps: false,
                    },
                    None,
                ),
                None => return Ok(None),
            }
        }
        Closed::Contradiction(Conflict::Excluded(place, call)) => {
            let node = closure.exclusion_given(place);
            let given = exclusions[place as usize];
            let call_entry = entry_of[call.0 as usize];
            match explained(node, call) {
                Some((steps, _)) => (
                    Found::Excluded {
                        given,
                        call: call_entry,
                        by_steps: true,
                    },
                    Some(steps),
                ),
                None if node == call => (
                    Found::Excluded {
                        given,
                        call: call_entry,
                        by_steps: false,
                    },
                    None,
                ),
                None => return Ok(None),
            }
        }
        Closed::Contradiction(Conflict::Cycle(_)) => return Ok(None),
        Closed::Consistent => match asks {
            Asks::Equal(left, right) => {
                let (left, right) = (node_of[left as usize], node_of[right as usize]);
                match explained(left, right) {
                    Some((steps, _)) => (Found::Equal { by_steps: true }, Some(steps)),
                    None if left == right => (Found::Equal { by_steps: false }, None),
                    None => return Ok(None),
                }
            }
            Asks::Empty | Asks::Other => return Ok(None),
        },
    };
    let mut steps: Array<Step> = Array::new();
    let mut pairs: Array<(u32, u32)> = Array::new();
    for step in explanation.unwrap_or_default() {
        let by = match step.by {
            By::Given(place) => StepBy::Given(equations[place as usize]),
            By::Symmetry(step) => StepBy::Symmetry(step),
            By::Transitivity(first, second) => StepBy::Transitivity(first, second),
            By::Congruence(ref proved) => {
                let start = pairs.len() as u32;
                for &pair in proved {
                    pairs = pairs.with(pair, world);
                }
                StepBy::Congruence {
                    start,
                    count: proved.len() as u32,
                }
            }
            By::Field { step, position } => StepBy::Field { step, position },
        };
        steps = steps.with(
            Step {
                left: entry_of[step.left.0 as usize],
                right: entry_of[step.right.0 as usize],
                by,
            },
            world,
        );
    }
    Ok(Some((found, steps, pairs)))
}

/// The lemmas a proof is written with, each a mention at the hole's node.
#[derive(Clone, Copy)]
struct Lemmas {
    symmetry: Term,
    transitivity: Term,
    congruence: Term,
    reflexivity: Term,
}

impl Lemmas {
    fn of(world: &Elaborating<'_>, hole: Hole) -> Option<Lemmas> {
        let place = world.made_at(hole.stands).1?;
        let (names, program) = (world.syntax.names, world.syntax.program);
        let written = world.world.growing();
        let mention = |role: Role| {
            let (block, member) = names.role_played(program, role)?;
            Some(written.mention(Target::Imported(written.import(block, member)), place))
        };
        let (equal_block, equal) = names.role_played(program, Role::Equal)?;
        let reflexivity = names
            .constructors_of(program, equal_block, equal)
            .first()?
            .member;
        Some(Lemmas {
            symmetry: mention(Role::Symmetry)?,
            transitivity: mention(Role::Transitivity)?,
            congruence: mention(Role::Congruence)?,
            reflexivity: written.mention(
                Target::Imported(written.import(equal_block, reflexivity)),
                place,
            ),
        })
    }
}

/// What writes a proof: the walks that write a value back, the inversion
/// of the scope with the binders opened, what was read, the steps, and
/// the lemmas.
#[derive(Clone, Copy)]
struct Writer<'w, 'b> {
    world: &'w Elaborating<'b>,
    writing: Unifying<'w, 'b>,
    inversion: Inversion<'w>,
    reading: Reading,
    steps: Array<Step>,
    pairs: Array<(u32, u32)>,
    lemmas: Lemmas,
    base: u32,
}

impl<'w, 'b> Writer<'w, 'b> {
    /// The value of an entry, or its type, written `inner` binders inside
    /// the base; none where the walks write no term of it.
    #[waits]
    fn value(self, value: Value, inner: u32) -> Result<Option<Term>, Wrong> {
        let renamed = self
            .writing
            .rename(value, self.inversion.under(self.base + inner))
            .await?;
        Ok(renamed.ok())
    }

    fn entry(self, entry: u32) -> Entry {
        self.reading.entries.read(self.world)[entry as usize]
    }

    /// The term of each step, in order; none where one is not written.
    #[waits]
    fn steps(self) -> Result<Option<Array<Term>>, Wrong> {
        let world = self.world;
        let written = world.world.growing();
        let mut terms: Array<Term> = Array::new();
        for at in indices(0..self.steps.len()) {
            let step = self.steps.read(world)[at];
            let term = match step.by {
                StepBy::Given(given) => match self.reading.given.read(world)[given as usize] {
                    Given::Equation(term, ..) => Some(term),
                    Given::Difference(..) | Given::Exclusion(..) => None,
                },
                StepBy::Symmetry(of) => {
                    let proved = self.steps.read(world)[of as usize];
                    let proof = terms.read(world)[of as usize];
                    self.lemma(self.lemmas.symmetry, [proved.left, proved.right], proof)
                        .await?
                }
                StepBy::Transitivity(first, second) => {
                    let (first_step, second_step) = (
                        self.steps.read(world)[first as usize],
                        self.steps.read(world)[second as usize],
                    );
                    let proofs = [
                        terms.read(world)[first as usize],
                        terms.read(world)[second as usize],
                    ];
                    self.transitive(
                        [first_step.left, first_step.right, second_step.right],
                        proofs,
                    )
                    .await?
                }
                StepBy::Congruence { start, count } => {
                    self.congruence(step, (start, count), terms).await?
                }
                StepBy::Field { step: of, position } => {
                    let proved = self.steps.read(world)[of as usize];
                    let constructor = self.entry(proved.left).called.and_then(|called| {
                        self.reading.heads.read(world)[called.head as usize].constructor
                    });
                    match constructor {
                        Some((_, _, parameters)) if position >= parameters => Some(
                            written
                                .projection(terms.read(world)[of as usize], position - parameters),
                        ),
                        _ => None,
                    }
                }
            };
            let Some(term) = term else {
                return Ok(None);
            };
            terms = terms.with(term, world);
        }
        Ok(Some(terms))
    }

    /// A lemma of symmetry applied: the type of the first side, the two
    /// sides and the proofs.
    #[waits]
    fn lemma(self, lemma: Term, sides: [u32; 2], proof: Term) -> Result<Option<Term>, Wrong> {
        let world = self.world;
        let type_ = self.entry(sides[0]).written_type;
        let (Some(type_), Some(left), Some(right)) = (
            self.value(type_, 0).await?,
            self.value(self.entry(sides[0]).written, 0).await?,
            self.value(self.entry(sides[1]).written, 0).await?,
        ) else {
            return Ok(None);
        };
        Ok(Some(
            world
                .world
                .growing()
                .application(lemma, &[type_, left, right, proof]),
        ))
    }

    /// `transitivity` of the three nodes, along the two proofs.
    #[waits]
    fn transitive(self, nodes: [u32; 3], proofs: [Term; 2]) -> Result<Option<Term>, Wrong> {
        let type_ = self.entry(nodes[0]).written_type;
        let (Some(type_), Some(first), Some(second), Some(third)) = (
            self.value(type_, 0).await?,
            self.value(self.entry(nodes[0]).written, 0).await?,
            self.value(self.entry(nodes[1]).written, 0).await?,
            self.value(self.entry(nodes[2]).written, 0).await?,
        ) else {
            return Ok(None);
        };
        Ok(Some(self.world.world.growing().application(
            self.lemmas.transitivity,
            &[type_, first, second, third, proofs[0], proofs[1]],
        )))
    }

    /// The congruence of the two calls of `step` along its pairs: for each
    /// argument that differs, in order, `congruence` over the function of
    /// that argument, with the arguments before it the right side's and
    /// those after it the left's, chained by transitivity.
    #[waits]
    fn congruence(
        self,
        step: Step,
        (start, count): (u32, u32),
        terms: Array<Term>,
    ) -> Result<Option<Term>, Wrong> {
        let world = self.world;
        let written = world.world.growing();
        let (Some(left), Some(right)) =
            (self.entry(step.left).called, self.entry(step.right).called)
        else {
            return Ok(None);
        };
        let left_entry = self.entry(step.left);
        let head = self.reading.heads.read(world)[left.head as usize];
        let Some(callee) = self.value(head.mention, 1).await? else {
            return Ok(None);
        };
        let Some(result_type) = self.value(left_entry.written_type, 0).await? else {
            return Ok(None);
        };
        let argument = move |entry: Called, at: u32| {
            self.reading.arguments.read(world)[(entry.start + at) as usize]
        };
        let Some(first) = self.value(left_entry.written, 0).await? else {
            return Ok(None);
        };
        // The proof that the left side equals the call reached so far, and
        // its arguments and its term.
        let mut proof: Option<Term> = None;
        let mut reached: Array<u32> =
            Array::of((0..left.count).map(|at| argument(left, at)), world);
        let mut reached_term = first;
        for pair in indices(0..count as usize) {
            let (position, by) = self.pairs.read(world)[start as usize + pair];
            let (from, to) = (argument(left, position), argument(right, position));
            // The body: the callee at each argument reached, the one that
            // differs a new variable.
            let mut arguments: Array<Term> = Array::new();
            for at in indices(0..left.count as usize) {
                let term = match at as u32 == position {
                    true => written.variable(self.base + 1, 0).ok(),
                    false => {
                        let entry = reached.read(world)[at];
                        self.value(self.entry(entry).written, 1).await?
                    }
                };
                let Some(term) = term else {
                    return Ok(None);
                };
                arguments = arguments.with(term, world);
            }
            let body = written.application(callee, arguments.read(world));
            let from_entry = self.entry(from);
            let (Some(argument_type), Some(from_term), Some(to_term)) = (
                self.value(from_entry.written_type, 0).await?,
                self.value(from_entry.written, 0).await?,
                self.value(self.entry(to).written, 0).await?,
            ) else {
                return Ok(None);
            };
            let function =
                written.function(luminus_terms::Kind::Erased, &[binder(argument_type)], body);
            let moved = written.application(
                self.lemmas.congruence,
                &[
                    argument_type,
                    result_type,
                    function,
                    from_term,
                    to_term,
                    terms.read(world)[by as usize],
                ],
            );
            reached = Array::of(
                reached
                    .read(world)
                    .iter()
                    .enumerate()
                    .map(|(at, &entry)| if at as u32 == position { to } else { entry }),
                world,
            );
            let now = written.application(function, &[to_term]);
            proof = Some(match proof {
                None => moved,
                Some(before) => written.application(
                    self.lemmas.transitivity,
                    &[result_type, first, reached_term, now, before, moved],
                ),
            });
            reached_term = now;
        }
        Ok(proof)
    }

    /// `.Reflexivity` of the value of one of two entries of one node, at
    /// its type: the first the walks write.
    #[waits]
    fn reflexivity(self, entries: [u32; 2]) -> Result<Option<Term>, Wrong> {
        for at in indices(0..2) {
            let entry = self.entry(entries[at]);
            if let (Some(type_), Some(value)) = (
                self.value(entry.written_type, 0).await?,
                self.value(entry.written, 0).await?,
            ) {
                return Ok(Some(
                    self.world
                        .world
                        .growing()
                        .application(self.lemmas.reflexivity, &[type_, value]),
                ));
            }
        }
        Ok(None)
    }

    /// The exclusion `exclusion` applied to the fields of the call `call`
    /// and to `proof`, the proof that its node is that call: `Empty`.
    #[waits]
    fn excluded(self, exclusion: Term, call: u32, proof: Term) -> Result<Option<Term>, Wrong> {
        let world = self.world;
        let Some(called) = self.entry(call).called else {
            return Ok(None);
        };
        let Some((_, _, parameters)) =
            self.reading.heads.read(world)[called.head as usize].constructor
        else {
            return Ok(None);
        };
        let mut arguments: Array<Term> = Array::new();
        for at in indices(parameters as usize..called.count as usize) {
            let field = self.reading.arguments.read(world)[called.start as usize + at];
            let Some(term) = self.value(self.entry(field).written, 0).await? else {
                return Ok(None);
            };
            arguments = arguments.with(term, world);
        }
        arguments = arguments.with(proof, world);
        Ok(Some(
            world
                .world
                .growing()
                .application(exclusion, arguments.read(world)),
        ))
    }

    /// The `match` with no branch on `proof`, at the type `motive`: a
    /// proof of `Empty` or of an equation no constructor fits.
    #[waits]
    fn no_branch(self, proof: Term, motive: Value) -> Result<Option<Term>, Wrong> {
        let written = self.world.world.growing();
        let Some(motive) = self.value(motive, 1).await? else {
            return Ok(None);
        };
        let motive = written.branch(&[None], &[], motive);
        Ok(Some(written.match_(proof, motive, &[], None, None)))
    }
}
