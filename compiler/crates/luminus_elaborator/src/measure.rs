//! The measure the checker finds where a `loop`, or a function written in
//! a body, calls itself and no list of its binders goes down at every
//! call (`language/values.md`, How it ends).
//!
//! **One walk.** The join point has one more binder, last, `fuel`, of the
//! type `Accessible(T, less, m)` with three unknowns (below), `m` the
//! measure, of the scope of its other binders. Whether its calls go down
//! by a list is known only once its body is walked, and walking the body
//! again with a fuel would bind and count each part twice (`walk.rs` says
//! why no walk is done again). So a call of the join point in its body
//! leaves the fuel out, and what it passes is an unknown that no stage of
//! a statement fills, kept with where the call stands (`Call`).
//!
//! **When the body is walked.** Where a list of the other binders goes
//! down, `m` is `0` and each call passes the fuel as it is: the list does
//! not name the fuel, so how the join point unfolds and what it computes
//! do not change. Otherwise each candidate is tried in order, under an
//! attempt: `m` is the candidate, and at each call, back where the call
//! stood and under its refinement, `m' < m` is decided as a hole from the
//! hypotheses there, and the call passes `fuel.below(m', hole)`. The
//! first candidate decided at every call is kept, and the list is the
//! fuel, a piece of which each call passes. Where none is, the loop is
//! LUS5005, with what was tried and the counterexample of the candidate
//! decided at the most calls. The entry passes `every_natural_is_accessible(n
//! = m)` at the values it calls with (`entry`). This is the well-founded
//! recursion of Lean (`Lean.Elab.WF`): the body over a fuel, the
//! decreasing proof at each call, the function called once with the fuel
//! of its measure; Lean writes the fuel in after elaboration, where here
//! the binder is there from the start and only its measure waits.
//!
//! **Inside the body.** A call of a join point from inside its own body,
//! or from the body of an inner loop, is kept with the calls of the join
//! point it names (`at_call`): under the refinement where it stands, it passes the
//! `below` of that join point's fuel, so an inner loop that calls an
//! outer one goes down by the outer measure.
//!
//! **The candidates** are read in the scope of the join point's type, in
//! the order of `values.md`: for each test `a < b` that a `match` or a
//! binding with `else` takes apart, with a side that does not call it,
//! `truncated_difference(b, a)`, of their numbers at an unsigned type,
//! where both operands walk where the fuel's type stands (a literal, a
//! binder of the head, a value over them; one that reads a local of the
//! body gives no candidate); then for each written variable or
//! binder of an unsigned type, `natural(x)`; of the `Natural`, `x`; of a
//! `List`, `length(x)`; of another inductive type, `nodes(x)`, which the
//! reading reads on a value written with a constructor (`luminus_kernel`,
//! `reading.rs`). Else an order of them, chosen greedily from the table of
//! what each candidate does at each call (`order`, after Lean's
//! `GuessLex`).
//!
//! **The fuel's type** is `Accessible(T, less, m)` with the three
//! unknown while the body is walked: one measure is `Less` at the
//! `Natural`, and an order the `Lexicographic` of it at nested pairs. Each
//! is solved to what the entry passes, `every_natural_is_accessible` or
//! `natural_first_pairs_are_accessible` over the rest, at the measure
//! (`fitted`).
//!
//! Time: for a join point whose calls go down by a list, O(1) for each
//! call. Otherwise, for C candidates and K calls, at most C · K decided
//! holes, each the cost of a decision (`decided.rs`). Space: one entry
//! for each call and each candidate.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{
    BinderPart, Budget, DefaultPart, DefaultShape, Local, Parameter, Passed, Shape, Typed, Value,
};
use luminus_terms::{Member, Unknown};

use crate::deciders::Failure;
use crate::elaboration::{Ck, Elab, Elaboration};
use crate::names::{At, Place};
use crate::roles::Role;
use crate::unknowns::Purpose;

/// A measure the checker may take, with how a reader would write it.
pub(crate) struct Candidate {
    text: String,
    /// The measure, in the scope of the join point's type.
    value: Value<Unknown>,
}

/// A call of the join point in its body. It stood where its fuel was
/// made.
struct Call {
    /// What it passes for the fuel.
    fuel: Unknown,
    at: At,
    refined: Option<luminus_kernel::Refinement<Unknown>>,
}

/// The fuel of a join point whose body is in work.
pub(crate) struct Fuel {
    join: Local<Unknown>,
    /// The position of the fuel among its binders.
    position: usize,
    /// Its type, `Accessible(T, less, m)` over three unknowns, in the
    /// scope of the join point's type, and `T`, an unknown of that scope.
    fuel_type: Value<Unknown>,
    scope: Unknown,
    candidates: Vec<Candidate>,
    /// The fuel binder of its function, once its body is walked.
    binder: Option<Local<Unknown>>,
    calls: Vec<Call>,
}

/// What the binder of the fuel is made of, in the scope of a join
/// point's type where the binders before it stand.
pub(crate) struct Made {
    /// An unknown of the scope of the fuel's type: `T`.
    scope: Unknown,
    /// The fuel's type, `Accessible(T, less, m)` over three unknowns, in
    /// their scope.
    fuel_type: Value<Unknown>,
    candidates: Vec<Candidate>,
}

/// Whether the library gives a fuel: a run with no prelude gives none,
/// and its loops go down by a list or are refused.
pub(crate) fn available(check: &mut Ck<'_>) -> bool {
    check
        .run_mut()
        .role(Role::EveryNaturalIsAccessible)
        .is_some()
}

/// The fuel binder of a join point's type: its type,
/// `Accessible(T, less, m)` with the three unknowns, solved when the body
/// is walked (`fitted`), and what the fuel is made of. `binders` are the
/// locals of the binders before it, each with its name, and `measured`
/// how many of them, the first, a measure may be read of. Called where
/// those binders stand; `node` is the loop or the function, where a
/// refusal is said.
pub(crate) fn binder<'s>(
    check: &mut Ck<'s>,
    node: luminus_syntax::Node,
    binders: &[(Option<&str>, Value<Unknown>)],
    measured: usize,
) -> Elab<(Typed<Unknown>, Made)> {
    let tests = tests_of(check, node);
    let accessible = role_member(check, Role::Accessible)?;
    let subject = check.subject();
    let function = crate::resolve::member(check, accessible.0, accessible.1)?;
    let type_ = check.call(
        luminus_kernel::Fresh::NEW,
        function,
        &subject,
        3,
        |check, parameter| {
            Ok::<_, crate::elaboration::Stop>(check.hole_of(parameter.expected.type_())?.1)
        },
    )?;
    let fuel_type = check.value(&type_)?;
    let fuel_type = check.weak_head(fuel_type)?;
    let mut parts = [None; 3];
    for (position, part) in parts.iter_mut().enumerate() {
        let value =
            type_argument(check, fuel_type, position)?.ok_or(luminus_kernel::Wrong::Malformed)?;
        *part = check.unknown_held(value)?;
    }
    let [Some(of), Some(less), Some(measure)] = parts else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let mut candidates = Vec::new();
    for (below, above) in tests {
        if let Some(candidate) = gap(check, below, above)? {
            candidates.push(candidate);
        }
    }
    for &(name, local) in binders.iter().take(measured) {
        if let Some(candidate) = candidate(check, name, local)? {
            candidates.push(candidate);
        }
    }
    let _ = (less, measure);
    Ok((
        type_,
        Made {
            scope: of,
            fuel_type,
            candidates,
        },
    ))
}

/// The type of the join point of a function written in a body that
/// calls itself: the function's type with the fuel after its binders,
/// each binder as the function's type writes it, its name, its mark and
/// its default. `names` are the names of the binders, under which the
/// tests of the body are read (`gap`). The answer is the type, what the
/// fuel is made of, and the position of the fuel. O(the binders).
pub(crate) fn fueled_type<'s>(
    check: &mut Ck<'s>,
    node: luminus_syntax::Node,
    type_: Value<Unknown>,
    names: &[Option<&'s str>],
) -> Elab<(Typed<Unknown>, Made, usize)> {
    let telescope = check.telescope(type_)?;
    let count = telescope.count() as usize;
    let kind = check.telescope_kind(&telescope).ok();
    let depth = check.run().scope.len();
    let telescope = std::sync::Mutex::new(telescope);
    let mut made = None;
    let typed = check.function_type(
        luminus_kernel::Fresh::NEW,
        count + 1,
        kind,
        None,
        |check, position, _| {
            if position == count {
                let binders: Vec<(Option<&str>, Value<Unknown>)> = check.run().scope[depth..]
                    .iter()
                    .map(|entry| (entry.name, entry.local))
                    .collect();
                let (type_, fuel) = binder(check, node, &binders, count)?;
                made = Some(fuel);
                return Ok(BinderPart {
                    name: None,
                    mark: None,
                    constant: false,
                    type_,
                });
            }
            let at = *telescope
                .lock()
                .map_err(|_| luminus_kernel::Wrong::Malformed)?;
            let shape = check.binder_shape(&at)?;
            let parameter = check.parameter(&at)?;
            let name = shape.name.map(|name| check.run_mut().writer.name(&name));
            Ok::<_, crate::elaboration::Stop>(BinderPart {
                name,
                mark: shape.mark,
                constant: shape.constant,
                type_: check.written_typed(parameter)?,
            })
        },
        |check, position, _, asked| {
            // The fuel is found, as `= _` is: no entry by position
            // reaches it, and a call leaves it out (`at_call`).
            if position == count {
                return Ok(DefaultPart::Found);
            }
            let at = *telescope
                .lock()
                .map_err(|_| luminus_kernel::Wrong::Malformed)?;
            Ok(match check.binder_shape(&at)?.default {
                DefaultShape::Written => DefaultPart::Written,
                DefaultShape::Found => DefaultPart::Found,
                DefaultShape::Given(default) => {
                    let typed = check.written_typed(default)?;
                    DefaultPart::Given(crate::expression::checked(check, node, typed, asked)?)
                }
            })
        },
        |check, position, local| {
            // A binder stands by its name, so that an operand of a test
            // reads it and not a local of the same name around the
            // function; its type is read off the function's type at it.
            let name = names.get(position).copied().flatten();
            check.run_mut().enter_marked(name, local, None);
            if let Ok(mut at) = telescope.lock() {
                let _ = check.give(&mut at, local);
            }
        },
        |check, _| {
            let at = *telescope
                .lock()
                .map_err(|_| luminus_kernel::Wrong::Malformed)?;
            let result = check.result(&at)?;
            Ok(check.written_typed(result)?)
        },
    );
    check.run_mut().leave(depth);
    let (typed, _) = typed?;
    let made = made.ok_or(luminus_kernel::Wrong::Malformed)?;
    Ok((typed, made, count))
}

/// The tests `a < b` of the body of a loop or of a function that a
/// `match` or a binding with `else` takes apart, with a side that does
/// not call it, in the order written: the operands of each, `a` and
/// `b`. A `loop`, a function or a lambda inside it has tests of its own.
/// O(the nodes of the body).
fn tests_of(
    check: &Ck<'_>,
    node: luminus_syntax::Node,
) -> Vec<(luminus_syntax::Node, luminus_syntax::Node)> {
    use luminus_syntax::{Expression, NodeKind, Postfix, StatementForm};
    let statement = check.run().statement;
    let (body, calls) = match statement.expression(node) {
        Expression::Loop { name, body, .. } => (body, vec![statement.token_text(name)]),
        Expression::Function {
            name,
            body: Some(body),
            ..
        } => {
            let mut calls = vec!["self"];
            calls.extend(name.map(|name| statement.token_text(name)));
            (body, calls)
        }
        _ => return Vec::new(),
    };
    // A call is the name followed by its arguments; `walk.break()` leaves.
    let calls_it = |part: luminus_syntax::Node| {
        let mut work = vec![part];
        while let Some(at) = work.pop() {
            if let Expression::Operand {
                primary,
                mut postfixes,
            } = statement.expression(at)
                && let Expression::Name(name) = statement.expression(primary)
                && calls.contains(&statement.token_text(name))
                && postfixes
                    .next()
                    .is_some_and(|first| matches!(statement.postfix(first), Postfix::Call(_)))
            {
                return true;
            }
            work.extend(statement.children(at));
        }
        false
    };
    let mut found = Vec::new();
    let mut work = vec![body];
    while let Some(at) = work.pop() {
        match statement.kind(at) {
            NodeKind::Function | NodeKind::Lambda | NodeKind::Loop => continue,
            NodeKind::Match => {
                if let Expression::Match {
                    scrutinee,
                    branches,
                } = statement.expression(at)
                    && let Some(test) = less(statement, scrutinee)
                    && branches.clone().any(|branch| !calls_it(branch))
                {
                    found.push(test);
                }
            }
            NodeKind::Block => {
                if let Expression::Block { items, .. } = statement.expression(at) {
                    let items: Vec<luminus_syntax::Node> = items.collect();
                    for (place, &item) in items.iter().enumerate() {
                        if let StatementForm::Binding {
                            value,
                            exits: Some(exits),
                            ..
                        } = statement.statement(item)
                            && let Some(test) = less(statement, value)
                            && (exits.clone().any(|exit| !calls_it(exit))
                                || !items[place + 1..].iter().any(|rest| calls_it(*rest)))
                        {
                            found.push(test);
                        }
                    }
                }
            }
            _ => {}
        }
        work.extend(statement.children(at));
    }
    found.sort_by_key(|(below, _)| statement.first_token(*below).index());
    found
}

/// The operands of `a < b`, or of `b > a`, where an expression is one.
fn less(
    statement: luminus_syntax::Statement<'_>,
    node: luminus_syntax::Node,
) -> Option<(luminus_syntax::Node, luminus_syntax::Node)> {
    let luminus_syntax::Expression::Operation {
        level: luminus_syntax::Level::Comparison,
        operands,
    } = statement.expression(node)
    else {
        return None;
    };
    let operands: Vec<_> = operands.collect();
    match operands[..] {
        [(None, a), (Some(luminus_syntax::TokenKind::Less), b)] => Some((a, b)),
        [(None, b), (Some(luminus_syntax::TokenKind::Greater), a)] => Some((a, b)),
        _ => None,
    }
}

/// What `b` is above `a` at the head, for a test `a < b`: the truncated
/// difference of the two, of their numbers at an unsigned type. None
/// where an operand does not walk where the fuel's type stands or the
/// two are of no number it reads.
fn gap(
    check: &mut Ck<'_>,
    below: luminus_syntax::Node,
    above: luminus_syntax::Node,
) -> Elab<Option<Candidate>> {
    let statement = check.run().statement;
    let text = |node: luminus_syntax::Node| {
        let tokens: Vec<&str> = statement
            .tokens(node)
            .map(|token| statement.token_text(token))
            .collect();
        tokens.join(" ")
    };
    let (a_text, b_text) = (text(below), text(above));
    // The type of the test is what an operand that is a name reads, which
    // for a local with a cell is its content; else of the first that
    // walks. The other operand is walked at it.
    let is_name = |node| {
        matches!(
            statement.expression(node),
            luminus_syntax::Expression::Name(_)
        )
    };
    let first_below = is_name(below) || !is_name(above);
    let (first, second) = if first_below {
        (below, above)
    } else {
        (above, below)
    };
    let Some((first, type_)) = operand(check, first, None)? else {
        return Ok(None);
    };
    let Some((second, _)) = operand(check, second, Some(type_))? else {
        return Ok(None);
    };
    let (a, b) = if first_below {
        (first, second)
    } else {
        (second, first)
    };
    let type_ = check.weak_head(type_)?;
    Ok(match check.numeric(type_) {
        Ok(luminus_kernel::Numeric::Natural) => Some(Candidate {
            text: format!("truncated_difference({b_text}, {a_text})"),
            value: library_value(check, Role::TruncatedDifference, &[b, a])?,
        }),
        Ok(luminus_kernel::Numeric::Fixed {
            signed: Some(false),
            ..
        }) => {
            let Some(width) = type_argument(check, type_, 1)? else {
                return Ok(None);
            };
            let a = library_value(check, Role::NaturalOf, &[width, a])?;
            let b = library_value(check, Role::NaturalOf, &[width, b])?;
            Some(Candidate {
                text: format!("truncated_difference(natural({b_text}), natural({a_text}))"),
                value: library_value(check, Role::TruncatedDifference, &[b, a])?,
            })
        }
        _ => None,
    })
}

/// The value of an operand of a test where the fuel's type stands, at
/// `type_` where it is known, and its type: none where it reads what the
/// head does not hold, a local of the body, which the attempt it is
/// walked under gives up.
fn operand(
    check: &mut Ck<'_>,
    node: luminus_syntax::Node,
    type_: Option<Value<Unknown>>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let trial = crate::elaboration::attempt(check);
    let walked = check.walked_apart(|check| match type_ {
        Some(type_) => {
            let written = check.written_typed(type_)?;
            let expected = check.as_expected(&written)?;
            crate::expression::check_against(check, node, expected)
        }
        None => crate::expression::infer(check, node),
    });
    let read = walked.and_then(|walked| {
        let typed = walked.part();
        let value = check.value(&typed)?;
        Ok((value, typed.type_()))
    });
    match read {
        Ok(read) => {
            crate::elaboration::keep(check, trial);
            Ok(Some(read))
        }
        Err(_) => {
            crate::elaboration::give_up(check, trial);
            Ok(None)
        }
    }
}

/// The measure a binder gives, where its type gives one: `natural(x)`
/// at an unsigned type, `x` at the `Natural`, `length(x)` at a `List`.
fn candidate(
    check: &mut Ck<'_>,
    name: Option<&str>,
    local: Value<Unknown>,
) -> Elab<Option<Candidate>> {
    let Value::Local(of) = local else {
        return Ok(None);
    };
    let name = name.unwrap_or("_");
    let type_ = check.weak_head(check.local_type(of))?;
    let numeric = match check.numeric(type_) {
        Ok(numeric) => numeric,
        Err(_) => return Ok(None),
    };
    Ok(match numeric {
        luminus_kernel::Numeric::Natural => Some(Candidate {
            text: name.to_string(),
            value: local,
        }),
        luminus_kernel::Numeric::Fixed {
            signed: Some(false),
            ..
        } => {
            let Some(width) = type_argument(check, type_, 1)? else {
                return Ok(None);
            };
            Some(Candidate {
                text: format!("natural({name})"),
                value: library_value(check, Role::NaturalOf, &[width, local])?,
            })
        }
        _ => {
            let list = check.run_mut().role(Role::List);
            let is_list = match (list, check.shape(type_)?) {
                (Some((block, member)), (Shape::Rigid(mentioned, Some(_)), _)) => {
                    mentioned.member == member
                        && mentioned
                            .block
                            .is_some_and(|of| std::sync::Arc::ptr_eq(of, block))
                }
                _ => false,
            };
            if is_list {
                let Some(item) = type_argument(check, type_, 0)? else {
                    return Ok(None);
                };
                return Ok(Some(Candidate {
                    text: format!("length({name})"),
                    value: library_value(check, Role::Length, &[item, local])?,
                }));
            }
            // Of another inductive type, the number of its constructors.
            if !check.counts_nodes(type_)? || check.run_mut().role(Role::Nodes).is_none() {
                return Ok(None);
            }
            Some(Candidate {
                text: format!("nodes({name})"),
                value: library_value(check, Role::Nodes, &[type_, local])?,
            })
        }
    })
}

/// An argument of a type that is a former at its arguments.
fn type_argument(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    position: usize,
) -> Elab<Option<Value<Unknown>>> {
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(type_)? else {
        return Ok(None);
    };
    if position >= arguments.count() {
        return Ok(None);
    }
    Ok(Some(check.argument_at(arguments, position)?))
}

/// The member that plays a role, which the run has where it gives a fuel.
fn role_member<'s>(
    check: &mut Ck<'s>,
    name: Role,
) -> Elab<(&'s std::sync::Arc<luminus_terms::Block>, Member)> {
    let found = check.run_mut().role(name);
    Ok(found.ok_or(luminus_kernel::Wrong::Malformed)?)
}

/// A member of the library at values.
fn library_value(
    check: &mut Ck<'_>,
    name: Role,
    values: &[Value<Unknown>],
) -> Elab<Value<Unknown>> {
    Ok(library_applied(check, name, values)?.0)
}

fn library_applied(
    check: &mut Ck<'_>,
    name: Role,
    values: &[Value<Unknown>],
) -> Elab<(Value<Unknown>, Value<Unknown>)> {
    let run = check.run_mut();
    let Some((block, member)) = run.role(name) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let target = run.import(block, member);
    Ok(check.member_applied(target, values)?)
}

/// The body of a join point with a fuel begins: its calls are kept from
/// here on.
pub(crate) fn begins(check: &mut Ck<'_>, join: Local<Unknown>, position: usize, made: Made) {
    let run = check.run_mut();
    run.logs.fueled.push((join, position));
    run.context.push(Fuel {
        join,
        position,
        fuel_type: made.fuel_type,
        scope: made.scope,
        candidates: made.candidates,
        binder: None,
        calls: Vec::new(),
    });
}

/// The fuel binder of the function of the join point whose body is
/// walked next.
pub(crate) fn binder_entered(check: &mut Ck<'_>, local: Value<Unknown>) {
    if let (Some(fuel), Value::Local(local)) = (check.run_mut().context.last_mut::<Fuel>(), local) {
        fuel.binder = Some(local);
    }
}

/// What a call passes for a binder it leaves out, where the binder is
/// the fuel of a join point: inside its body, an unknown kept with where
/// the call stands; anywhere else, `every_natural_is_accessible(n = m)`
/// at the measure the binder's type reads at the call. None for any other
/// binder.
pub(crate) fn at_call(
    check: &mut Ck<'_>,
    function: Value<Unknown>,
    parameter: &Parameter<Unknown>,
    at: At,
) -> Option<Elab<Typed<Unknown>>> {
    let Value::Local(join) = function else {
        return None;
    };
    let position = parameter.position;
    let run = check.run();
    if !run.logs.fueled.contains(&(join, position)) {
        return None;
    }
    let inside = run
        .context
        .iter::<Fuel>()
        .find(|(_, fuel)| fuel.join == join && fuel.position == position)
        .map(|(at, _)| at);
    Some(match inside {
        Some(inside) => inner_call(check, inside, parameter, at),
        None => entry(check, join, parameter, at),
    })
}

fn inner_call(
    check: &mut Ck<'_>,
    inside: usize,
    parameter: &Parameter<Unknown>,
    at: At,
) -> Elab<Typed<Unknown>> {
    let (fuel, typed) =
        crate::expression::unknown_at(check, parameter.expected, at, Purpose::Made)?;
    let run = check.run_mut();
    let call = Call {
        fuel,
        at,
        refined: run.refined,
    };
    run.context.get_mut::<Fuel>(inside).calls.push(call);
    Ok(typed)
}

/// The fuel a call from outside the body passes: the first, at the
/// measure of the values it calls with, of one measure or of the order
/// its body was found to go down by (`fuel_makers`).
fn entry(
    check: &mut Ck<'_>,
    join: Local<Unknown>,
    parameter: &Parameter<Unknown>,
    at: At,
) -> Elab<Typed<Unknown>> {
    let measure = measure_of(check, parameter.expected.type_())?;
    let maker = check
        .run()
        .logs
        .fuel_makers
        .iter()
        .rev()
        .find(|(of, _)| *of == join)
        .map(|(_, maker)| *maker);
    let value = match maker {
        Some(maker) => check.value_applied(maker, &[measure])?,
        None => library_value(check, Role::EveryNaturalIsAccessible, &[measure])?,
    };
    let typed = check.written_typed(value)?;
    crate::expression::checked(check, node_of(at)?, typed, parameter.expected)
}

fn node_of(at: At) -> Elab<luminus_syntax::Node> {
    match at {
        At::Node(node) => Ok(node),
        _ => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// The measure a fuel's type reads: `m` of `Accessible(less, m)`.
fn measure_of(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Value<Unknown>> {
    let weak = check.weak_head(type_)?;
    type_argument(check, weak, 2)?.ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// The body of a join point with a fuel is walked: the list its calls go
/// down by, its binders where they do, else the fuel of the first
/// candidate decided at every call. `calls` is what each call passes,
/// as the rules read it, and `place` where the loop is written.
pub(crate) fn ends(
    check: &mut Ck<'_>,
    calls: &[Box<[Passed]>],
    place: Place,
    what: &str,
) -> Elab<Vec<u32>> {
    let fuel = check.run_mut().context.pop::<Fuel>();
    let binder = fuel.binder.ok_or(luminus_kernel::Wrong::Malformed)?;
    let (every, every_type) = library_applied(check, Role::EveryNaturalIsAccessible, &[])?;
    if let Some(order) = crate::termination::join_order(calls, place) {
        // The list goes down: the fuel is passed as it is.
        let zero = zero(check)?;
        fitted(check, &fuel, every_type, zero)?;
        for call in &fuel.calls {
            solve(check, call.fuel, Value::Local(binder))?;
        }
        check.run_mut().logs.fuel_makers.push((fuel.join, every));
        return Ok(order);
    }
    let mut best: Option<(usize, String, String)> = None;
    let mut stopped = None;
    for candidate in &fuel.candidates {
        let trial = crate::elaboration::attempt(check);
        let decided = goes_down(check, &fuel, binder, every_type, candidate.value);
        match decided {
            Ok(Down::Every) => {
                crate::elaboration::keep(check, trial);
                check.run_mut().logs.fuel_makers.push((fuel.join, every));
                return Ok(vec![fuel.position as u32]);
            }
            Ok(Down::Until { decided, fails }) => {
                crate::elaboration::give_up(check, trial);
                if best.as_ref().is_none_or(|(most, ..)| decided > *most) {
                    best = Some((decided, candidate.text.clone(), fails));
                }
            }
            Ok(Down::Stopped(budget)) => {
                crate::elaboration::give_up(check, trial);
                stopped = stopped.or(Some((candidate.text.clone(), budget)));
            }
            Err(stop) => return Err(crate::elaboration::stopped(check, trial, stop)),
        }
    }
    // Else an order of the measures, the first counting most.
    if let Some(maker) = order(check, &fuel, binder, (every, every_type), place)? {
        check.run_mut().logs.fuel_makers.push((fuel.join, maker));
        return Ok(vec![fuel.position as u32]);
    }
    // A candidate a limit kept undecided is not ruled out.
    if let Some((measure, budget)) = stopped {
        let what = format!(
            "the search for whether `{measure}` goes down at each call, where no other measure goes down,"
        );
        return Err(check.run_mut().error(
            Code::BudgetPassed,
            place.at,
            crate::elaboration::passed(&what, budget),
        ));
    }
    let tried: Vec<String> = fuel
        .candidates
        .iter()
        .map(|candidate| format!("`{}`", candidate.text))
        .collect();
    let tried = match tried.is_empty() {
        true => "no measure is read of its binders".to_string(),
        false => format!("tried {}", tried.join(", ")),
    };
    let best = match best {
        Some((_, text, fails)) => format!(" `{text}` does not go down at a call{fails};"),
        None => String::new(),
    };
    Err(check.run_mut().error(
        Code::CannotProveItEnds,
        place.at,
        Message::new(
            "cannot prove that this {what} ends: no list of its binders goes down at every call, and no measure the checker reads, nor an order of them, is shown to ({tried});{best} write a `fuel`, or `unbounded`",
        )
        .with("what", Named::Text(what.to_string()))
        .with("tried", Named::Text(tried))
        .with("best", Named::Text(best)),
    ))
}

/// Whether a candidate goes down at every call.
enum Down {
    Every,
    /// It went down at the first `decided` calls and not at the next,
    /// under the values `fails` shows.
    Until {
        decided: usize,
        fails: String,
    },
    /// The search for whether it goes down at a call spent this budget.
    Stopped(Budget),
}

/// The measure is `measure`, the fuel's type what `maker_type` gives at
/// it, and each call passes `fuel.below(m', smaller)`, `smaller` decided
/// where the call stands: until one is not.
fn goes_down(
    check: &mut Ck<'_>,
    fuel: &Fuel,
    binder: Local<Unknown>,
    maker_type: Value<Unknown>,
    measure: Value<Unknown>,
) -> Elab<Down> {
    fitted(check, fuel, maker_type, measure)?;
    for (decided, call) in fuel.calls.iter().enumerate() {
        let there = crate::elaboration::Surroundings {
            standing: check.run().unknowns.entry(call.fuel).standing,
            depth: check.run().writer.unknown_depth(call.fuel),
            parts: crate::elaboration::Parts::Apart,
        };
        let below = crate::elaboration::elsewhere(check, there, |check| {
            let from = crate::elaboration::stand_under(check, call.refined);
            let below = below(check, binder, call);
            crate::elaboration::stand_under(check, from);
            below
        })?;
        match below {
            Ok(()) => {}
            Err(Err(fails)) => return Ok(Down::Until { decided, fails }),
            Err(Ok(budget)) => return Ok(Down::Stopped(budget)),
        }
    }
    Ok(Down::Every)
}

/// At a call, where it stood: `m' < m` decided, and the call's fuel
/// `fuel.below(m', smaller)`; the values the goal fails under otherwise,
/// and none where the search spent its budget.
fn below(
    check: &mut Ck<'_>,
    binder: Local<Unknown>,
    call: &Call,
) -> Elab<Result<(), Result<Budget, String>>> {
    let Some(asked) = check.run().unknowns.entry(call.fuel).type_ else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let smaller_measure = measure_of(check, asked)?;
    let fuel = Value::Local(binder);
    let fuel_type = check.local_type(binder);
    let Some((fields, _)) = crate::expression::field_signs(check, fuel_type)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Some(telescope) = fields.telescope else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let below_type = check.parameter(&telescope)?;
    let below = check.field_of(fuel, 0)?;
    let mut binders = check.telescope(below_type)?;
    check.give(&mut binders, smaller_measure)?;
    let goal = check.parameter(&binders)?;
    let (hole, typed) = check.hole_of(goal)?;
    match crate::deciders::hole_quietly(check, hole, goal, call.at)? {
        Ok(()) => {}
        Err(Some(Failure::Refuted { values, .. })) => return Ok(Err(Err(values))),
        Err(None) => return Ok(Err(Err(String::new()))),
        Err(Some(Failure::Stopped(budget))) => return Ok(Err(Ok(budget))),
    }
    let smaller = check.value(&typed)?;
    let passed = check.value_applied(below, &[smaller_measure, smaller])?;
    solve(check, call.fuel, passed)?;
    Ok(Ok(()))
}

/// Solves the unknowns of the fuel's type, `Accessible(T, less, m)`, to
/// what a maker of fuels gives at `measure`, by comparing the two types
/// in the scope of the join point's type, where the three were made: one
/// may have been solved since to an unknown of that scope
/// (`luminus_kernel`, `quote.rs`, `restrict`), which the comparison
/// solves through.
fn fitted(
    check: &mut Ck<'_>,
    fuel: &Fuel,
    maker_type: Value<Unknown>,
    measure: Value<Unknown>,
) -> Elab<()> {
    let given = made_at(check, maker_type, measure)?;
    match check.fits(given, fuel.fuel_type) {
        Ok(()) => crate::unify::drain(check),
        Err(refusal) => Err(refusal.into()),
    }
}

/// The type of what a maker of fuels gives at a measure:
/// `Accessible(T, less, m)`.
fn made_at(
    check: &mut Ck<'_>,
    maker_type: Value<Unknown>,
    measure: Value<Unknown>,
) -> Elab<Value<Unknown>> {
    let mut telescope = check.telescope(maker_type)?;
    check.give(&mut telescope, measure)?;
    Ok(check.result(&telescope)?)
}

/// What a measure does at a call: goes down, stays the same by
/// computation, or neither.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Step {
    Down,
    Stays,
    Other,
}

/// An order of the candidates, the first counting most, by which every
/// call goes down: at each call one goes down and each before it stays
/// the same (`language/values.md`, How it ends). The table of what each
/// candidate does at each call is filled first, then the order is chosen
/// greedily, as Lean's `GuessLex` does
/// (`Lean/Elab/PreDefinition/WF/GuessLex.lean`, after Bulwahn, Krauss and
/// Nipkow, "Finding lexicographic orders for termination proofs in
/// Isabelle/HOL", TPHOLs 2007): a candidate that goes down or stays at
/// every call left and goes down at one is taken, and the calls where it
/// goes down are left out; where any order of the candidates exists, this
/// finds one. The fuel is then nested pairs of the chosen measures,
/// `natural_first_pairs_are_accessible` over each, and each call passes
/// `fuel.below` with its `Lexicographic` decided. The maker of the
/// entry's fuel where one is found. Time: C · K decisions for C
/// candidates and K calls, then K for the order. Space: the table.
fn order(
    check: &mut Ck<'_>,
    fuel: &Fuel,
    binder: Local<Unknown>,
    every: (Value<Unknown>, Value<Unknown>),
    place: Place,
) -> Elab<Option<Value<Unknown>>> {
    let count = fuel.candidates.len();
    if count < 2 || fuel.calls.is_empty() {
        return Ok(None);
    }
    let mut table = Vec::with_capacity(count);
    for candidate in &fuel.candidates {
        let trial = crate::elaboration::attempt(check);
        let row = steps(check, fuel, binder, every.1, candidate.value);
        crate::elaboration::give_up(check, trial);
        table.push(row?);
    }
    let mut left: Vec<usize> = (0..fuel.calls.len()).collect();
    let mut chosen: Vec<usize> = Vec::new();
    while !left.is_empty() {
        let next = (0..count).find(|candidate| {
            let row: &[Step] = &table[*candidate];
            !chosen.contains(candidate)
                && left.iter().all(|&call| row[call] != Step::Other)
                && left.iter().any(|&call| row[call] == Step::Down)
        });
        let Some(next) = next else {
            return Ok(None);
        };
        chosen.push(next);
        left.retain(|&call| table[next][call] != Step::Down);
    }
    if chosen.len() < 2 {
        return Ok(None);
    }
    let trial = crate::elaboration::attempt(check);
    match ordered(check, fuel, binder, every, &chosen, place) {
        Ok(Some(maker)) => {
            crate::elaboration::keep(check, trial);
            Ok(Some(maker))
        }
        Ok(None) => {
            crate::elaboration::give_up(check, trial);
            Ok(None)
        }
        Err(stop) => Err(crate::elaboration::stopped(check, trial, stop)),
    }
}

/// What a candidate does at each call, with the fuel of it alone.
fn steps(
    check: &mut Ck<'_>,
    fuel: &Fuel,
    binder: Local<Unknown>,
    every_type: Value<Unknown>,
    measure: Value<Unknown>,
) -> Elab<Vec<Step>> {
    fitted(check, fuel, every_type, measure)?;
    // The measure at the head of the turn, over the binders of the
    // function, as each call's is over what it passes.
    let fuel_type = check.local_type(binder);
    let measure = measure_of(check, fuel_type)?;
    let mut steps = Vec::with_capacity(fuel.calls.len());
    for call in &fuel.calls {
        let there = crate::elaboration::Surroundings {
            standing: check.run().unknowns.entry(call.fuel).standing,
            depth: check.run().writer.unknown_depth(call.fuel),
            parts: crate::elaboration::Parts::Apart,
        };
        let step = crate::elaboration::elsewhere(check, there, |check| {
            let from = crate::elaboration::stand_under(check, call.refined);
            let step = step_at(check, binder, call, measure);
            crate::elaboration::stand_under(check, from);
            step
        })?;
        steps.push(step);
    }
    Ok(steps)
}

/// What the measure does at a call, where it stands: it stays where the
/// measure there converts with the measure at the head, and goes down
/// where `m' < m` is decided.
fn step_at(
    check: &mut Ck<'_>,
    binder: Local<Unknown>,
    call: &Call,
    measure: Value<Unknown>,
) -> Elab<Step> {
    let Some(asked) = check.run().unknowns.entry(call.fuel).type_ else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let smaller_measure = measure_of(check, asked)?;
    if check.converts_as_it_stands(smaller_measure, measure)? {
        return Ok(Step::Stays);
    }
    let goal = below_goal(check, binder, smaller_measure)?;
    let (hole, _) = check.hole_of(goal)?;
    Ok(
        match crate::deciders::hole_quietly(check, hole, goal, call.at)? {
            Ok(()) => Step::Down,
            Err(_) => Step::Other,
        },
    )
}

/// The goal of `fuel.below` at a smaller measure: `less(m', m)`.
fn below_goal(
    check: &mut Ck<'_>,
    binder: Local<Unknown>,
    smaller_measure: Value<Unknown>,
) -> Elab<Value<Unknown>> {
    let fuel_type = check.local_type(binder);
    let Some((fields, _)) = crate::expression::field_signs(check, fuel_type)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Some(telescope) = fields.telescope else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let below_type = check.parameter(&telescope)?;
    let mut binders = check.telescope(below_type)?;
    check.give(&mut binders, smaller_measure)?;
    Ok(check.parameter(&binders)?)
}

/// The fuel of an order of measures, nested pairs from the last: the
/// last a `Natural` with `every_natural_is_accessible`, and each before
/// it `natural_first_pairs_are_accessible` over the rest, its `Objective`
/// decided. Its maker where every call goes down by it.
fn ordered(
    check: &mut Ck<'_>,
    fuel: &Fuel,
    binder: Local<Unknown>,
    (every, every_type): (Value<Unknown>, Value<Unknown>),
    chosen: &[usize],
    place: Place,
) -> Elab<Option<Value<Unknown>>> {
    let values: Vec<Value<Unknown>> = chosen
        .iter()
        .map(|&candidate| fuel.candidates[candidate].value)
        .collect();
    let Some((&last, before)) = values.split_last() else {
        return Ok(None);
    };
    // Made where the fuel's type is, so that its unknowns may be solved
    // to it.
    let there = crate::elaboration::Surroundings {
        standing: check.run().unknowns.entry(fuel.scope).standing,
        depth: check.run().writer.unknown_depth(fuel.scope),
        parts: crate::elaboration::Parts::Apart,
    };
    let built = crate::elaboration::elsewhere(check, there, |check| {
        nested_fuel(check, (every, every_type), last, before, place)
    })?;
    let Some((maker, maker_type, measure)) = built else {
        return Ok(None);
    };
    Ok(match goes_down(check, fuel, binder, maker_type, measure)? {
        Down::Every => Some(maker),
        Down::Until { .. } | Down::Stopped(_) => None,
    })
}

/// The maker of the fuel of nested pairs, its type, and the measure.
type NestedFuel = (Value<Unknown>, Value<Unknown>, Value<Unknown>);

/// The maker of the fuel of nested pairs, its type, and the measure, from
/// the last measure out.
fn nested_fuel(
    check: &mut Ck<'_>,
    (every, every_type): (Value<Unknown>, Value<Unknown>),
    last: Value<Unknown>,
    before: &[Value<Unknown>],
    place: Place,
) -> Elab<Option<NestedFuel>> {
    let (mut maker, mut maker_type, mut measure) = (every, every_type, last);
    for &value in before.iter().rev() {
        let made = made_at(check, maker_type, measure)?;
        let made = check.weak_head(made)?;
        let (Some(rest_type), Some(rest_less)) = (
            type_argument(check, made, 0)?,
            type_argument(check, made, 1)?,
        ) else {
            return Ok(None);
        };
        let goal = library_value(check, Role::Objective, &[rest_type])?;
        let (hole, typed) = check.hole_of(goal)?;
        if crate::deciders::hole_quietly(check, hole, goal, place.at)?.is_err() {
            return Ok(None);
        }
        let objective = check.value(&typed)?;
        let (pairs, pairs_type) = library_applied(
            check,
            Role::NaturalFirstPairsAreAccessible,
            &[rest_type, rest_less, maker, objective],
        )?;
        measure = check.tuple_value(&[value, measure]);
        (maker, maker_type) = (pairs, pairs_type);
    }
    Ok(Some((maker, maker_type, measure)))
}

/// The `Natural` zero.
fn zero(check: &mut Ck<'_>) -> Elab<Value<Unknown>> {
    let natural = library_value(check, Role::Natural, &[])?;
    let written = check.written_typed(natural)?;
    let expected = check.as_expected(&written)?;
    let typed = check.number(luminus_kernel::Fresh::NEW, expected, false, &[])?;
    Ok(check.value(&typed)?)
}

fn solve(check: &mut Ck<'_>, unknown: Unknown, value: Value<Unknown>) -> Elab<()> {
    match check.solve_to(unknown, value, None)? {
        Ok(()) => crate::unify::drain(check),
        Err(_) => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// The function a definition is, as its statement wrote it with its
/// body: the statement, the value and the name of the definition.
#[derive(Clone, Copy)]
pub(crate) struct Source {
    pub(crate) statement: u32,
    pub(crate) value: luminus_syntax::Node,
    pub(crate) name: luminus_syntax::Token,
    /// Whether it was walked again already.
    walked: bool,
}

impl Source {
    pub(crate) fn new(statement: u32, value: luminus_syntax::Node, name: luminus_syntax::Token) -> Self {
        Self {
            statement,
            value,
            name,
            walked: false,
        }
    }
}

/// Whether a cycle whose calls go down by no list is walked again with
/// a fuel: a definition alone in it, whose statement wrote its function
/// and which was not walked again, where the library gives a fuel.
pub(crate) fn walks_again(run: &mut Elaboration<'_>, members: &[Member]) -> bool {
    let [member] = members else {
        return false;
    };
    run.cycles
        .sources
        .get(member)
        .is_some_and(|source| !source.walked)
        && run.role(Role::EveryNaturalIsAccessible).is_some()
}

/// Walks again each definition owed it (`walks_again`), each in a
/// statement of its own. Whether every one stands.
pub(crate) fn again_owed<'s>(check: &mut Ck<'s>, statements: &[luminus_syntax::Statement<'s>]) -> bool {
    let mut whole = true;
    while !check.run().cycles.again.is_empty() {
        let member = check.run_mut().cycles.again.remove(0);
        whole &= again(check, statements, member);
    }
    whole
}

/// A definition alone in its cycle whose calls go down by no list,
/// walked again from its source: its function as a function in a body
/// that calls itself, whose body is a join point with a fuel, its
/// measure found from that body (`language/values.md`, How it ends).
/// Its first body was never read: it unfolds only once its cycle is
/// whole (`Run::whole`), which it is not until now. The new body
/// replaces it, and the statement ends as any does. What the walk says
/// beside the measure the first walk said already; a refusal the first
/// walk did not meet is a fault of the compiler. Time: one walk of the
/// function, and the measure's decisions.
fn again<'s>(check: &mut Ck<'s>, statements: &[luminus_syntax::Statement<'s>], member: Member) -> bool {
    let Some(source) = check.run_mut().cycles.sources.get_mut(&member) else {
        return false;
    };
    source.walked = true;
    let source = *source;
    let statement = statements[source.statement as usize];
    let run = check.run_mut();
    run.start(statement, source.statement);
    let limits = run.kernel.limits();
    check.within(limits);
    let run = check.run_mut();
    let diagnostics = run.logs.diagnostics.len();
    let declared = run.places.len();
    // What the first body ran is no reason of the definition now.
    run.logs.reasons.retain(|(of, _)| *of != member);
    let Some(function) = own_function(statement, source.value) else {
        return false;
    };
    run.of_statement.again = Some((function, statement.token_text(source.name)));
    run.of_statement.defining = Some(member);
    check.caller_begins(member, true);
    check.signature_first();
    let first = check.run().unknowns.len();
    let value = source.value;
    let body = check
        .body_of(member, |check, expected| {
            crate::expression::check_against(check, value, expected)
        })
        .and_then(|body| crate::unify::finish(check, first).map(|()| body));
    check.caller_ends();
    let outcome = body.map(|body| check.run_mut().writer.rewrite_body(member, &body));
    let whole = crate::definition::statement_ends(check, outcome, diagnostics, declared);
    // The first walk said what the source says; this one adds the
    // measure's verdict, and any other error is the compiler's.
    let run = check.run_mut();
    let said = run.logs.diagnostics.split_off(diagnostics);
    for diagnostic in said {
        let measure = matches!(diagnostic.code, Code::CannotProveItEnds | Code::BudgetPassed);
        if measure {
            run.logs.diagnostics.push(diagnostic);
        } else if diagnostic.code.severity() == luminus_diagnostics::Severity::Error {
            let place = diagnostic.place;
            run.logs.diagnostics.push(diagnostic);
            run.logs.diagnostics.push(luminus_diagnostics::Diagnostic::new(
                Code::CompilerFault,
                place,
                Message::new("a fault of the compiler: a definition walked again with a fuel is refused where its first walk was not"),
            ));
        }
    }
    whole
}

/// The function a value is, under its mark, where it is one written
/// with its body.
fn own_function(statement: luminus_syntax::Statement<'_>, value: luminus_syntax::Node) -> Option<luminus_syntax::Node> {
    let form = match crate::marks::marking(statement, value) {
        crate::marks::Marking::Kind(_, operand) => operand,
        _ => value,
    };
    matches!(
        statement.expression(form),
        luminus_syntax::Expression::Function { body: Some(_), .. }
    )
    .then_some(form)
}
