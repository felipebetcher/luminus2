//! The measure the checker finds where a `loop`, or a function written in
//! a body, calls itself and no list of its binders goes down at every
//! call (`language/values.md`, How it ends).
//!
//! **One walk.** The join point has one more binder, last, `fuel:
//! Accessible(Less, m)`, with `Less` the order of the `Natural` and `m` an
//! unknown `Natural` of the scope of its other binders. Whether its calls go down by a list is known
//! only once its body is walked, and walking the body again with a fuel
//! would bind and count each part twice (`walk.rs` says why no walk is
//! done again). So a call of the join point in its body leaves the fuel
//! out, and what it passes is an unknown that no stage of a statement
//! fills, kept with where the call stands (`Call`).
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
//! **The candidates** are read in the scope of the join point's type, in
//! the order of `values.md`: for each test `a < b` that a `match` or a
//! binding with `else` takes apart, with a side that does not call it,
//! whose operands are names of the head, `truncated_difference(b, a)`, of
//! their numbers at an unsigned type; then for each written variable or
//! binder of an unsigned type, `natural(x)`; of the `Natural`, `x`; of a
//! `List`, `length(x)`; of another inductive type, `nodes(x)`, which the
//! reading reads on a value written with a constructor
//! (`luminus_kernel`, `reading.rs`). The order of measures is not built:
//! its fuel needs a type whose order and measure are found with the
//! measure, `Accessible(T, less, m)` with the three unknown.
//!
//! Time: for a join point whose calls go down by a list, O(1) for each
//! call. Otherwise, for C candidates and K calls, at most C · K decided
//! holes, each the cost of a decision (`decided.rs`). Space: one entry
//! for each call and each candidate.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{
    BinderPart, DefaultPart, DefaultShape, Local, Parameter, Passed, Shape, Typed, Value,
};
use luminus_terms::{Member, Unknown};

use crate::decided::{Asked, Decided};
use crate::elaboration::{Ck, Elab, Role};
use crate::library::Name;
use crate::names::{At, Place};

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
    /// The measure `m`, an unknown of the scope of its type.
    measure: Unknown,
    candidates: Vec<Candidate>,
    /// The fuel binder of its function, once its body is walked.
    binder: Option<Local<Unknown>>,
    calls: Vec<Call>,
}

/// What the binder of the fuel is made of, in the scope of a join
/// point's type where the binders before it stand.
pub(crate) struct Made {
    measure: Unknown,
    candidates: Vec<Candidate>,
}

/// Whether the library gives a fuel: a run with no prelude gives none,
/// and its loops go down by a list or are refused.
pub(crate) fn available(check: &mut Ck<'_>) -> bool {
    check
        .run_mut()
        .library_member(Name::EveryNaturalIsAccessible, None)
        .is_some()
}

/// The fuel binder of a join point's type: its type,
/// `Accessible(Natural, Less, m)`, and what the fuel is made of. `Less`
/// stands unapplied at the `Natural`, which is the lambda that calls
/// `NaturalLess` (`expression.rs`, `unapplied`), so the type is written
/// by the rule of a call and nothing is written back from a value.
/// `binders` are the locals of the binders before it, each with its
/// name, and `measured` how many of them, the first, a measure may be
/// read of. Called where those binders stand; `node` is the loop or the
/// function, where a refusal is said.
pub(crate) fn binder<'s>(
    check: &mut Ck<'s>,
    node: luminus_syntax::Node,
    binders: &[(Option<&str>, Value<Unknown>)],
    measured: usize,
) -> Elab<(Typed<Unknown>, Made)> {
    let tests = tests_of(check, node);
    let (accessible, natural, less) = (
        library_member(check, Name::Accessible)?,
        library_member(check, Name::Natural)?,
        library_member(check, Name::Less)?,
    );
    let subject = check.subject();
    let function = crate::resolve::member(check, accessible.0, accessible.1)?;
    let type_ = check.call(
        luminus_kernel::Fresh::NEW,
        function,
        &subject,
        3,
        |check, parameter| match parameter.position {
            0 => {
                let natural = crate::resolve::member(check, natural.0, natural.1)?;
                crate::expression::checked(check, node, natural, parameter.expected)
            }
            1 => crate::expression::unapplied(check, node, less, parameter.expected)?
                .ok_or_else(|| luminus_kernel::Wrong::Malformed.into()),
            _ => Ok(check.hole_of(parameter.expected.type_())?.1),
        },
    )?;
    let fuel_type = check.value(&type_)?;
    let measure_value = measure_of(check, fuel_type)?;
    let Value::Unknown(_) = measure_value else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let measure = check
        .unknown_held(measure_value)?
        .ok_or(luminus_kernel::Wrong::Malformed)?;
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
    Ok((
        type_,
        Made {
            measure,
            candidates,
        },
    ))
}

/// The type of the join point of a function written in a body that
/// calls itself: the function's type with the fuel after its binders,
/// each binder as the function's type writes it, its name, its mark and
/// its default. The answer is the type, what the fuel is made of, and
/// the position of the fuel. O(the binders).
pub(crate) fn fueled_type(
    check: &mut Ck<'_>,
    node: luminus_syntax::Node,
    type_: Value<Unknown>,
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
        false,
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
        |check, _, local| {
            // The binders stand by no name: their types are read off the
            // function's type at them, and the measures by their places.
            check.run_mut().enter_marked(None, local, None);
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
    use luminus_syntax::{Expression, NodeKind, StatementForm};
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
    let calls_it = |part: luminus_syntax::Node| {
        statement
            .tokens(part)
            .any(|token| calls.contains(&statement.token_text(token)))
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
/// where an operand is no name of the head or the two are of no number
/// it reads.
fn gap(
    check: &mut Ck<'_>,
    below: luminus_syntax::Node,
    above: luminus_syntax::Node,
) -> Elab<Option<Candidate>> {
    let statement = check.run().statement;
    let operand = |check: &mut Ck<'_>, node| -> Option<(Value<Unknown>, &str)> {
        let luminus_syntax::Expression::Name(token) = statement.expression(node) else {
            return None;
        };
        let text = statement.token_text(token);
        let (value, _) = crate::loops::local_of(check, text)?;
        Some((value, text))
    };
    let (Some((a, a_text)), Some((b, b_text))) = (operand(check, below), operand(check, above))
    else {
        return Ok(None);
    };
    let Value::Local(local) = a else {
        return Ok(None);
    };
    let type_ = check.weak_head(check.local_type(local))?;
    Ok(match check.numeric(type_) {
        Ok(luminus_kernel::Numeric::Natural) => Some(Candidate {
            text: format!("truncated_difference({b_text}, {a_text})"),
            value: library_value(check, Name::TruncatedDifference, &[b, a])?,
        }),
        Ok(luminus_kernel::Numeric::Fixed {
            signed: Some(false),
            ..
        }) => {
            let Some(width) = type_argument(check, type_, 1)? else {
                return Ok(None);
            };
            let a = library_value(check, Name::NaturalOf, &[width, a])?;
            let b = library_value(check, Name::NaturalOf, &[width, b])?;
            Some(Candidate {
                text: format!("truncated_difference(natural({b_text}), natural({a_text}))"),
                value: library_value(check, Name::TruncatedDifference, &[b, a])?,
            })
        }
        _ => None,
    })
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
                value: library_value(check, Name::NaturalOf, &[width, local])?,
            })
        }
        _ => {
            let list = check.run_mut().library_member(Name::List, None);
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
                    value: library_value(check, Name::Length, &[item, local])?,
                }));
            }
            // Of another inductive type, the number of its constructors.
            if !check.counts_nodes(type_)?
                || check.run_mut().library_member(Name::Nodes, None).is_none()
            {
                return Ok(None);
            }
            Some(Candidate {
                text: format!("nodes({name})"),
                value: library_value(check, Name::Nodes, &[type_, local])?,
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

/// A member of the library, which the run has where it gives a fuel.
fn library_member<'s>(
    check: &mut Ck<'s>,
    name: Name,
) -> Elab<(&'s std::sync::Arc<luminus_terms::Block>, Member)> {
    let found = check.run_mut().library_member(name, None);
    Ok(found.ok_or(luminus_kernel::Wrong::Malformed)?)
}

/// A member of the library at values.
fn library_value(
    check: &mut Ck<'_>,
    name: Name,
    values: &[Value<Unknown>],
) -> Elab<Value<Unknown>> {
    Ok(library_applied(check, name, values)?.0)
}

fn library_applied(
    check: &mut Ck<'_>,
    name: Name,
    values: &[Value<Unknown>],
) -> Elab<(Value<Unknown>, Value<Unknown>)> {
    let run = check.run_mut();
    let Some((block, member)) = run.library_member(name, None) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let target = run.import(block, member);
    Ok(check.member_applied(target, values)?)
}

/// The body of a join point with a fuel begins: its calls are kept from
/// here on.
pub(crate) fn begins(check: &mut Ck<'_>, join: Local<Unknown>, position: usize, made: Made) {
    let run = check.run_mut();
    run.fueled.push((join, position));
    run.fuels.push(Fuel {
        join,
        position,
        measure: made.measure,
        candidates: made.candidates,
        binder: None,
        calls: Vec::new(),
    });
}

/// The fuel binder of the function of the join point whose body is
/// walked next.
pub(crate) fn binder_entered(check: &mut Ck<'_>, local: Value<Unknown>) {
    if let (Some(fuel), Value::Local(local)) = (check.run_mut().fuels.last_mut(), local) {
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
    if !run.fueled.contains(&(join, position)) {
        return None;
    }
    let inside = run
        .fuels
        .iter()
        .rposition(|fuel| fuel.join == join && fuel.position == position);
    Some(match inside {
        Some(inside) => inner_call(check, inside, parameter, at),
        None => entry(check, parameter, at),
    })
}

fn inner_call(
    check: &mut Ck<'_>,
    inside: usize,
    parameter: &Parameter<Unknown>,
    at: At,
) -> Elab<Typed<Unknown>> {
    let (fuel, typed) = crate::expression::unknown_at(check, parameter.expected, at, Role::Made)?;
    let run = check.run_mut();
    let call = Call {
        fuel,
        at,
        refined: run.refined,
    };
    run.fuels[inside].calls.push(call);
    Ok(typed)
}

/// The fuel a call from outside the body passes: the first, at the
/// measure of the values it calls with.
fn entry(check: &mut Ck<'_>, parameter: &Parameter<Unknown>, at: At) -> Elab<Typed<Unknown>> {
    let measure = measure_of(check, parameter.expected.type_())?;
    let value = library_value(check, Name::EveryNaturalIsAccessible, &[measure])?;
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
    let fuel = check
        .run_mut()
        .fuels
        .pop()
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    let binder = fuel.binder.ok_or(luminus_kernel::Wrong::Malformed)?;
    if let Some(order) = crate::termination::join_order(calls, place) {
        // The list goes down: the fuel is passed as it is.
        let zero = zero(check)?;
        solve(check, fuel.measure, zero)?;
        for call in &fuel.calls {
            solve(check, call.fuel, Value::Local(binder))?;
        }
        return Ok(order);
    }
    let mut best: Option<(usize, String, String)> = None;
    let mut stopped = None;
    for candidate in &fuel.candidates {
        let trial = crate::elaboration::attempt(check);
        let decided = goes_down(check, &fuel, binder, candidate);
        match decided {
            Ok(Down::Every) => {
                crate::elaboration::keep(check, trial);
                return Ok(vec![fuel.position as u32]);
            }
            Ok(Down::Until { decided, fails }) => {
                crate::elaboration::give_up(check, trial);
                if best.as_ref().is_none_or(|(most, ..)| decided > *most) {
                    best = Some((decided, candidate.text.clone(), fails));
                }
            }
            Ok(Down::Stopped) => {
                crate::elaboration::give_up(check, trial);
                stopped = stopped.or(Some(candidate.text.clone()));
            }
            Err(stop) => {
                crate::elaboration::give_up(check, trial);
                return Err(stop);
            }
        }
    }
    // A candidate a limit kept undecided is not ruled out.
    if let Some(stopped) = stopped {
        return Err(check.run_mut().error(
            Code::BudgetPassed,
            place.at,
            Message::new(
                "the search for whether `{measure}` goes down at each call passed its budget, and no other measure goes down; this says nothing of the program",
            )
            .with("measure", Named::Text(stopped)),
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
            "cannot prove that this {what} ends: no list of its binders goes down at every call, and no measure the checker reads is shown to ({tried});{best} write a `fuel`, or `unbounded`",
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
    /// The search for whether it goes down at a call spent its budget.
    Stopped,
}

/// The measure is the candidate, and each call passes `fuel.below(m',
/// smaller)`, `smaller` decided where the call stands: until one is not.
fn goes_down(
    check: &mut Ck<'_>,
    fuel: &Fuel,
    binder: Local<Unknown>,
    candidate: &Candidate,
) -> Elab<Down> {
    solve(check, fuel.measure, candidate.value)?;
    for (decided, call) in fuel.calls.iter().enumerate() {
        let there = crate::elaboration::Surroundings {
            standing: check.run().unknowns[call.fuel.index()].standing,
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
            Err(Some(fails)) => return Ok(Down::Until { decided, fails }),
            Err(None) => return Ok(Down::Stopped),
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
) -> Elab<Result<(), Option<String>>> {
    let Some(asked) = check.run().unknowns[call.fuel.index()].type_ else {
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
    let decided = crate::unify::in_own_scope(check, hole, |check, own| {
        crate::decided::decided(check, own, goal, call.at, Asked::Quietly)
    })?;
    match decided {
        Decided::Filled => {}
        Decided::Fails(values) => return Ok(Err(Some(values))),
        Decided::NotAGoal => return Ok(Err(Some(String::new()))),
        Decided::Stopped => return Ok(Err(None)),
    }
    let smaller = check.value(&typed)?;
    let passed = check.value_applied(below, &[smaller_measure, smaller])?;
    solve(check, call.fuel, passed)?;
    Ok(Ok(()))
}

/// The `Natural` zero.
fn zero(check: &mut Ck<'_>) -> Elab<Value<Unknown>> {
    let natural = library_value(check, Name::Natural, &[])?;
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
