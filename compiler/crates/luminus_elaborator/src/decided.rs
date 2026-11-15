//! The stage of the end of a statement that decides a goal of arithmetic
//! (`language/proofs.md`, Decided arithmetic), one more answer where an
//! unknown whose type is a proposition is filled (`unify.rs`, `settle`).
//!
//! The goal and every hypothesis in scope are read by the kernel's
//! reading (`luminus_kernel`, `reading.rs`), the problem is searched
//! (`luminus_decide`), and where it is refuted the hole is the `decided`
//! term of the goal, of the hypotheses the certificate names and of the
//! certificate (`Check::solve_decided`). The hypotheses it names are read
//! again alone and searched again, so the term holds what its evidence
//! reads and its certificate is over that reading, which the kernel
//! makes too. Where the problem has a solution, the error is that
//! counterexample (LUS3001); where a product of unknowns is in play and
//! the solution breaks it even with the facts of products
//! (`luminus_decide`, `products.rs`), the goal is not decided (LUS3008);
//! where the
//! search spends its budget, LUS9002. Where the goal reads a `depth`, the
//! counterexample is LUS3006 in place of LUS3001.
//!
//! **What the checker adds to the scope.** The hypotheses of the hole
//! are those of its scope, then what the checker makes of them, each a
//! call of a lemma of the library, in this order: of two values of a
//! fixed integer type, that their numbers differ or are equal
//! (`of_fixed_values`); of each atom read, the built-in facts of its
//! range (`built_in`) and the bounds of a `depth`
//! (`judgment.rs`, `depth_bounds`); the step of each `length` of a
//! content that the problem reads as an atom, in the order found
//! (`contents.rs`, `length_steps`). The problem is read again with them
//! until a reading brings no new one. Where that does not refute it, the
//! closure of the equations in scope is asked of the atoms, since it
//! only adds facts: an atom it proves equal to one met before, or to a
//! closed value, and a call it proves equal to a call on closed values
//! or with a closed operand, give an equation (`equality.rs`,
//! `of_atoms`), and the products, quotients and remainders the reading
//! read with an operand it proves closed are read among them, each a hole
//! the closure solves. The problem is read once more. An `Equal` between
//! terms that are no numbers states no fact to the arithmetic.
//!
//! The stage answers for an unknown of a `_` or of a binder left out with
//! no default (`unify.rs`, `decides`), whose type is a goal the kernel's
//! reading decides. A `Lexicographic` goal is decided as its two cases,
//! each field a new unknown the stage decides (`lexicographic`). The laws
//! of a fraction type the reading asks for (`Run::fraction`,
//! `Run::fraction_law`) are found in the module of the type and stated
//! among what the block read. A goal whose type still waits on an unknown
//! is decided at the end of the definition. A hypothesis whose proof holds
//! the hole itself, as the name a statement binds to it, is set aside.
//!
//! **What the term holds.** The hypotheses a hole names are those a step
//! of its certificate reads (`used`), in the order of the list above.
//! The hole is closed over the locals that the goal, a hypothesis it
//! names or the type of one of these mentions, each after the locals its
//! type reads, through the values of the locals that have one
//! (`read_locals`). A proof is read by its type alone and is a binder
//! whatever its value; any other local with a value is written where it
//! is mentioned (`compiler/architecture.md`, Decided holes).
//!
//! **A hole that waits.** What holds an unknown not solved yet is no
//! answer yet, and the hole keeps the hypotheses of its scope and where it
//! stood, and waits on the unknown as a comparison does (`Kept`,
//! `Waits::Decision`): it is decided again, back where it stood, once the
//! unknown is solved, or when the definition ends. So it waits where its
//! goal is not read yet, where it does not hold and a hypothesis was not
//! read, and where the certificate uses a proof that holds an unknown the
//! hole may stand in the solution of, as the name of a statement reserved
//! in front of the call the hole is an argument of (`danger`): once that
//! name is the call, the proof holds the hole, and the hole is decided
//! without it. A comparison may be kept to the end of the definition, as
//! one of two calls of a definition, so the unknown may be solved only
//! then.
//!
//! A local whose value holds an unknown not solved yet stands for itself
//! in the term, a binder, as one with no value does.
//!
//! Time: the reading of the goal and of every hypothesis in scope, the
//! search, then the reading and the search again over what was used.
//! Space: the problem.

use crate::unify::Own;
use luminus_decide::{Answer, decide};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Budget, Escape, Reading, Refusal, Source, StandsFor, Value};
use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Certificate, FactRef, Step};
use luminus_terms::{Read as _, Unknown};

use crate::elaboration::{Ck, Elab, Stop, blame};
use crate::names::At;

/// What the stage did with an unknown.
pub(crate) enum Decided {
    /// The unknown is the decided term.
    Filled,
    /// Its type is no goal the checker decides, or holds what is not
    /// known yet: another stage answers.
    NotAGoal,
    /// Asked quietly, the goal does not hold: the values under which it
    /// fails, as a message shows them.
    Fails(String),
    /// Asked quietly, the search spent this budget: nothing is known of
    /// the goal.
    Stopped(Budget),
}

/// What a goal that does not hold gives.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Asked {
    /// No error: whoever asked looks elsewhere, and the unknown stays
    /// open.
    Quietly,
    /// An error, but where a hypothesis was not read because its type
    /// holds an unknown not solved yet: the hole then keeps the
    /// hypotheses of its scope and waits on that unknown, and is decided
    /// again with them once it is solved, or when the definition ends.
    Waiting,
    /// An error: the definition ends, and nothing will be solved.
    Last,
}

/// A hole that waits on a hypothesis of its scope, with what it is
/// decided again from: the hypotheses of its scope, read where it was
/// made, where it is decided again (`unify.rs`, `in_own_scope`).
#[derive(Clone)]
pub(crate) struct Kept {
    hypotheses: std::rc::Rc<[(Value<Unknown>, Value<Unknown>)]>,
}

/// Decides the goal an unknown stands for, where its type is one, from
/// the hypotheses of its scope, where the walk stands (`Own`): where it
/// waited, those it kept; else those in scope.
pub(crate) fn decided(
    check: &mut Ck<'_>,
    own: &Own,
    goal: Value<Unknown>,
    at: At,
    asked: Asked,
) -> Elab<Decided> {
    let kept = check
        .run()
        .logs
        .kept_decisions
        .get(&own.unknown())
        .map(|kept| kept.hypotheses.clone());
    decided_in(check, own, goal, at, asked, kept.as_deref())
}

fn decided_in(
    check: &mut Ck<'_>,
    own: &Own,
    goal: Value<Unknown>,
    at: At,
    asked: Asked,
    kept: Option<&[(Value<Unknown>, Value<Unknown>)]>,
) -> Elab<Decided> {
    let unknown = own.unknown();
    if let Some(decided) = crate::judgment::decided(check, own, goal, at, asked)? {
        return Ok(decided);
    }
    if let Some(decided) = lexicographic(check, own, goal, at, asked)? {
        return Ok(decided);
    }
    if !check.is_decided_goal(goal)? {
        // A goal of decided equality the arithmetic does not read.
        if let Some(decided) = crate::equality::decided(check, own, goal, at, asked, kept, true)? {
            return Ok(decided);
        }
        // A goal that waits on an unknown may be one once it is solved:
        // it is decided then, from the hypotheses of its scope.
        if asked == Asked::Waiting
            && let Some(on) = check.unknown_held(goal)?
            && on != unknown
        {
            let hypotheses = match kept {
                Some(kept) => kept.to_vec(),
                None => crate::unify::hypotheses_in_scope(check, own)?,
            };
            wait_on(check, own, &hypotheses, at, on);
        }
        return Ok(Decided::NotAGoal);
    }
    let hypotheses = match kept {
        Some(kept) => kept.to_vec(),
        None => crate::unify::hypotheses_in_scope(check, own)?,
    };
    match decided_from(check, own, goal, at, asked, &hypotheses)? {
        // A hypothesis whose proof holds this very hole, as the name a
        // statement binds to it, cannot stand in its term, and neither can
        // one whose proof holds an unknown that may be solved to a value
        // that holds it: one in whose scope the hole is, as the name of a
        // statement reserved in front of the call the hole is an argument
        // of. The hole is decided again with those set aside. A proof that
        // holds an unknown of a scope the hole is not in stays.
        Err(Escape::Occurs) => {
            let mut kept = Vec::with_capacity(hypotheses.len());
            for (value, type_) in hypotheses {
                let kept_here = match danger(check, value, unknown)? {
                    Danger::Holds => false,
                    Danger::May(_) => asked == Asked::Waiting,
                    Danger::None => true,
                };
                if kept_here {
                    kept.push((value, type_));
                }
            }
            Ok(match decided_from(check, own, goal, at, asked, &kept)? {
                Ok(decided) => decided,
                Err(_) => Decided::NotAGoal,
            })
        }
        Err(_) => Ok(Decided::NotAGoal),
        Ok(decided) => Ok(decided),
    }
}

/// A `Lexicographic` goal, decided as its two cases (`language/proofs.md`,
/// Decided arithmetic, Goals): `.LexicographicFirst` of a decided hole of
/// its first order, else `.LexicographicSecond` of a decided equality of
/// the first parts and a decided hole of the second order. Each field is a
/// new unknown the stage decides, and a case that does not hold is given
/// up whole. None where the goal is no `Lexicographic`.
fn lexicographic(
    check: &mut Ck<'_>,
    own: &Own,
    goal: Value<Unknown>,
    at: At,
    asked: Asked,
) -> Elab<Option<Decided>> {
    let unknown = own.unknown();
    let Some((block, member)) = check.run_mut().role(crate::roles::Role::Lexicographic) else {
        return Ok(None);
    };
    let weak = check.weak_head(goal)?;
    let (luminus_kernel::Shape::Rigid(mentioned, Some(_)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if mentioned.member != member
        || mentioned
            .block
            .is_none_or(|of| !std::sync::Arc::ptr_eq(of, block))
    {
        return Ok(None);
    }
    for (number, count) in [(0usize, 1usize), (1, 2)] {
        let trial = crate::elaboration::attempt(check);
        let mut fields = Vec::with_capacity(count);
        let mut made = Vec::with_capacity(count);
        let mut holds = true;
        for position in 0..count {
            let Some(at_fields) = check.constructor_fields(goal, number, &fields)? else {
                return Ok(None);
            };
            let Some(&type_) = at_fields.fields.get(position) else {
                return Ok(None);
            };
            let (field, typed) = match check.hole_of(type_) {
                Ok(made) => made,
                Err(_) => return Ok(None),
            };
            made.push(field);
            // A field is decided from the hypotheses of the hole.
            if let Some(kept) = check.run().logs.kept_decisions.get(&unknown).cloned() {
                check.run_mut().logs.kept_decisions.insert(field, kept);
            }
            // A `Lexicographic` of more measures nests one in another: a
            // level of the stack for each.
            let answer = check.nested(|check| {
                crate::unify::in_own_scope(check, field, |check, own| {
                    decided(check, own, type_, at, Asked::Quietly)
                })
            })?;
            if !matches!(answer, Decided::Filled) {
                holds = false;
                break;
            }
            fields.push(check.value(&typed)?);
        }
        let value = match holds {
            true => check
                .constructor_fields(goal, number, &fields)?
                .and_then(|at| at.value),
            false => None,
        };
        if let Some(value) = value
            && matches!(check.solve_to(unknown, value, None)?, Ok(()))
        {
            crate::elaboration::keep(check, trial);
            return Ok(Some(Decided::Filled));
        }
        crate::elaboration::give_up(check, trial);
    }
    if asked == Asked::Quietly {
        return Ok(Some(Decided::NotAGoal));
    }
    if asked == Asked::Waiting {
        let hypotheses = match check.run().logs.kept_decisions.get(&unknown) {
            Some(kept) => kept.hypotheses.to_vec(),
            None => crate::unify::hypotheses_in_scope(check, own)?,
        };
        if waits(check, own, &hypotheses, at)? {
            return Ok(Some(Decided::NotAGoal));
        }
    }
    Err(fails(
        check,
        own,
        Code::ArithmeticHoleFails,
        at,
        Message::new(
            "the goal does not follow from the hypotheses in scope: neither of its two cases does",
        ),
    ))
}

/// The error of a hole that fails. Where the checker computes the part
/// that owes it, the part is stuck at the operation that owes it, and
/// that is the one error (`language/values.md`, Computing): LUS2029 and
/// not the code of the hole.
pub(crate) fn fails(check: &mut Ck<'_>, own: &Own, code: Code, at: At, message: Message) -> Stop {
    let computed = check
        .run()
        .unknowns
        .get(own.unknown())
        .is_some_and(|entry| entry.computed);
    match computed {
        true => check.run_mut().error(
            Code::ConstantIsStuck,
            at,
            Message::new(
                "the checker computes this, and it is stuck at an operation whose result does not fit: what the operation owes does not hold",
            ),
        ),
        false => check.run_mut().error(code, at, message),
    }
}

/// Decides a goal of arithmetic from hypotheses, quietly: what the
/// closure of decided equality asks of two numbers (`equality.rs`).
pub(crate) fn decided_from_hypotheses(
    check: &mut Ck<'_>,
    own: &Own,
    goal: Value<Unknown>,
    at: At,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
) -> Elab<Decided> {
    Ok(
        decided_from(check, own, goal, at, Asked::Quietly, hypotheses)?
            .unwrap_or(Decided::NotAGoal),
    )
}

/// Decides a goal from hypotheses, each a value and its type; where the
/// term cannot be written in the scope of the unknown, why.
fn decided_from(
    check: &mut Ck<'_>,
    own: &Own,
    goal: Value<Unknown>,
    at: At,
    asked: Asked,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
) -> Elab<Result<Decided, Escape>> {
    let unknown = own.unknown();
    // The hypotheses of the scope, before what the checker makes of
    // them: what a hole that waits keeps.
    let scope = hypotheses;
    // What the checker makes of the equalities of fixed integers in
    // scope, after them.
    let mut hypotheses = hypotheses.to_vec();
    let of_values = of_fixed_values(check, &hypotheses)?;
    hypotheses.extend(of_values);
    let types: Vec<Value<Unknown>> = hypotheses.iter().map(|(_, type_)| *type_).collect();
    let Some(reading) = check.read_hole(&types, goal)? else {
        // A goal read nothing of where it meets an unknown: it is read
        // once the unknown is solved, from the hypotheses of its scope.
        if asked == Asked::Waiting
            && let Some(on) = check.unknown_held(goal)?
            && on != unknown
        {
            wait_on(check, own, scope, at, on);
        }
        return Ok(Ok(Decided::NotAGoal));
    };
    // The facts the checker states of the atoms read, after those of the
    // scope, and the problem read again with them. A step of a length
    // brings atoms of its own, which are stepped in turn: each is a part
    // of the list before it, so the steps end.
    let mut made = built_in(check, &reading)?;
    made.extend(crate::judgment::depth_bounds(check, own, &reading)?);
    let mut stepped = Vec::new();
    made.extend(crate::contents::length_steps(
        check,
        &reading,
        &mut stepped,
    )?);
    let mut reading = reading;
    while !made.is_empty() {
        hypotheses.extend(made);
        let types: Vec<Value<Unknown>> = hypotheses.iter().map(|(_, type_)| *type_).collect();
        reading = match check.read_hole(&types, goal)? {
            Some(reading) => reading,
            None => return Ok(Ok(Decided::NotAGoal)),
        };
        made = crate::contents::length_steps(check, &reading, &mut stepped)?;
    }
    let mut answer = decide(&reading.problem, check.limits().pivots);
    // What the closure of the equations proves of the atoms read, where
    // the problem is not refuted without it: it only adds facts, so it is
    // asked where it can change the answer (`equality.rs`, `of_atoms`).
    if !matches!(answer, Answer::Refuted(_)) {
        let atoms: Vec<(Value<Unknown>, bool)> = reading
            .unknowns
            .iter()
            .filter_map(|stands| match stands {
                StandsFor::Natural(atom) => Some((*atom, false)),
                StandsFor::Above(atom) => Some((*atom, true)),
                _ => None,
            })
            .collect();
        let of_closure = crate::equality::of_atoms(check, (&atoms, &reading.calls), &hypotheses)?;
        if !of_closure.is_empty() {
            hypotheses.extend(of_closure);
            let types: Vec<Value<Unknown>> = hypotheses.iter().map(|(_, type_)| *type_).collect();
            if let Some(again) = check.read_hole(&types, goal)? {
                answer = decide(&again.problem, check.limits().pivots);
                reading = again;
            }
        }
    }
    let hypotheses = hypotheses.as_slice();
    // Where the arithmetic finds no refutation, the closure of the
    // equations may: constructors that meet, a difference whose sides it
    // makes equal, or an equation it proves; of a goal of no decided
    // equality, a contradiction of the equations alone.
    // A budget that stopped the search or the closure leaves the goal
    // undecided: where nothing proves it, that is LUS9002, never a
    // failure of the goal (`language/errors.md`, Limits).
    let mut stopped = matches!(answer, Answer::Stopped).then_some(Budget::Pivots);
    if !matches!(answer, Answer::Refuted(_)) {
        let closed =
            match crate::equality::decided(check, own, goal, at, asked, Some(scope), false)? {
                None => crate::equality::contradicted(check, own, goal, (at, asked), Some(scope))?,
                decided => decided,
            };
        match closed {
            Some(Decided::Filled) => return Ok(Ok(Decided::Filled)),
            Some(Decided::Stopped(budget)) => stopped = stopped.or(Some(budget)),
            _ => {}
        }
    }
    match answer {
        Answer::Refuted(certificate) => {
            let used = used(&reading, &certificate);
            // A proof the certificate uses that holds the hole would make
            // the term hold itself: decided again without it
            // (`decided_in`). One that holds an unknown the hole may stand
            // in the solution of may come to: the hole waits until it is
            // solved, and where nothing will be, it is set aside too.
            let mut waits_on = None;
            for &place in &used {
                match danger(check, hypotheses[place].0, unknown)? {
                    Danger::Holds => return Ok(Err(Escape::Occurs)),
                    Danger::May(on) => waits_on = waits_on.or(Some(on)),
                    Danger::None => {}
                }
            }
            if let Some(on) = waits_on {
                if asked != Asked::Waiting {
                    return Ok(Err(Escape::Occurs));
                }
                wait_on(check, own, scope, at, on);
                return Ok(Ok(Decided::NotAGoal));
            }
            let values: Vec<Value<Unknown>> =
                used.iter().map(|&place| hypotheses[place].0).collect();
            let types: Vec<Value<Unknown>> =
                used.iter().map(|&place| hypotheses[place].1).collect();
            // The hypotheses used, read alone, are what the term holds.
            let words = match check.read_hole(&types, goal)? {
                Some(alone) => match decide(&alone.problem, check.limits().pivots) {
                    Answer::Refuted(certificate) => certificate.to_words(),
                    _ => return Err(fault(check, at)),
                },
                None => return Err(fault(check, at)),
            };
            let locals = read_locals(check, own, goal, &values, &types)?;
            match check.solve_decided(unknown, &values, &words, &locals) {
                Ok(Ok(())) => Ok(Ok(Decided::Filled)),
                // The goal or a hypothesis holds an unknown, which the term
                // closed over the locals cannot: decided again once it is
                // solved.
                Ok(Err(Escape::Waits(on))) if asked == Asked::Waiting && on != unknown => {
                    wait_on(check, own, scope, at, on);
                    Ok(Ok(Decided::NotAGoal))
                }
                Ok(Err(escape)) => Ok(Err(escape)),
                Err(Refusal::Stuck(_)) => Ok(Ok(Decided::NotAGoal)),
                Err(refusal) => Err(blame(check, Stop::Refusal(refusal), at)),
            }
        }
        Answer::Holds(values) if asked == Asked::Quietly && stopped.is_none() => {
            Ok(Ok(Decided::Fails(shown(check, &reading, &values))))
        }
        Answer::Holds(_) | Answer::Stopped if asked == Asked::Quietly => {
            Ok(Ok(Decided::Stopped(stopped.unwrap_or(Budget::Pivots))))
        }
        Answer::Holds(_) if asked == Asked::Waiting && waits(check, own, scope, at)? => {
            Ok(Ok(Decided::NotAGoal))
        }
        Answer::Holds(values) if stopped.is_none() => {
            let undecided = products_broken(&reading, &values);
            let (code, template) = if reading.depth && !undecided {
                (
                    Code::DepthNotBelowLevel,
                    "the type reaches a mask whose bound is not below the level, or one nothing in scope bounds: `{goal}`, asked for by {asked}, fails where {values}; the hypotheses read are {hypotheses}",
                )
            } else if undecided {
                (
                    Code::ArithmeticHoleNotDecided,
                    "a product of numbers that are not closed is in play: `{goal}`, asked for by {asked}, read with each product as a number of its own fails where {values}, even with the facts of products, but only where {product}; the hypotheses read are {hypotheses}",
                )
            } else {
                (
                    Code::ArithmeticHoleFails,
                    "`{goal}`, asked for by {asked}, does not follow from the hypotheses in scope: they hold and it does not where {values}; the hypotheses read are {hypotheses}",
                )
            };
            let message =
                counterexample(check, own, (goal, template), &reading, &values, hypotheses);
            Err(fails(check, own, code, at, message))
        }
        Answer::Holds(_) | Answer::Stopped => Err(check.run_mut().error(
            Code::BudgetPassed,
            at,
            crate::elaboration::passed(
                "the search for this goal",
                stopped.unwrap_or(Budget::Pivots),
            ),
        )),
    }
}

/// Keeps a hole that waits on `on` with the hypotheses of the scope of
/// its unknown, to be decided again there once `on` is solved.
pub(crate) fn wait_in_scope(check: &mut Ck<'_>, own: &Own, at: At, on: Unknown) -> Elab<()> {
    let hypotheses = crate::unify::hypotheses_in_scope(check, own)?;
    wait_on(check, own, &hypotheses, at, on);
    Ok(())
}

/// What a proof is to the term of a hole it would stand in.
enum Danger {
    /// It holds the hole: the term would hold itself.
    Holds,
    /// It holds an unknown not solved yet whose scope goes on from the
    /// hole's, so that the hole may stand in its solution, as the name of
    /// a statement reserved in front of the call the hole is an argument
    /// of: known once that unknown is solved.
    May(Unknown),
    None,
}

/// What a proof is to the term of a hole. O(the proof).
fn danger(check: &mut Ck<'_>, proof: Value<Unknown>, hole: Unknown) -> Elab<Danger> {
    let held = check.unknowns_held(proof)?;
    if held.contains(&hole) {
        return Ok(Danger::Holds);
    }
    let run = check.run();
    Ok(match held.iter().find(|&&met| run.within(hole, met)) {
        Some(&on) => Danger::May(on),
        None => Danger::None,
    })
}

/// Whether a hole that does not hold waits, and makes it wait where it
/// does: where the type of a hypothesis of its scope holds an unknown not
/// solved yet, which the reading reads nothing of, the hole keeps those
/// hypotheses and is decided again once that unknown is solved
/// (`unify.rs`, `drain`), or when the definition ends. O(the hypotheses),
/// asked only of a goal that does not hold.
pub(crate) fn waits(
    check: &mut Ck<'_>,
    own: &Own,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
    at: At,
) -> Elab<bool> {
    let hole = own.unknown();
    let mut on = None;
    for (_, type_) in hypotheses {
        if let Some(held) = check.unknown_held(*type_)?
            && held != hole
        {
            on = Some(held);
            break;
        }
    }
    let Some(on) = on else {
        return Ok(false);
    };
    wait_on(check, own, hypotheses, at, on);
    Ok(true)
}

/// Makes a hole wait on an unknown, with the hypotheses of its scope and
/// where it stands, kept where it waited before.
fn wait_on(
    check: &mut Ck<'_>,
    own: &Own,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
    at: At,
    on: Unknown,
) {
    let hole = own.unknown();
    let run = check.run_mut();
    run.logs.kept_decisions.insert_absent(hole, || Kept {
        hypotheses: hypotheses.into(),
    });
    let place = run.place(at);
    let refined = run.refined;
    run.unknowns.wait_new(
        on,
        crate::unknowns::Waiting::new(crate::unknowns::Waits::Decision(hole), place, refined),
    );
}

/// The built-in facts of the numbers of fixed integers a reading met as
/// atoms (`language/proofs.md`, Decided arithmetic, Built in): of each
/// `natural(x)`, `unsigned_value_is_below_power_of_two(x)`; of each
/// `integer(x)`, `integer_range_low(x)` and `integer_range_high(x)`, and
/// `integer_natural(x)` where its type is unsigned. Each is the lemma at
/// the arguments of the atom, which are its own binders, and it stands as
/// a hypothesis whose proof is that call. O(the atoms).
fn built_in(
    check: &mut Ck<'_>,
    reading: &Reading<Unknown>,
) -> Elab<Vec<(Value<Unknown>, Value<Unknown>)>> {
    use crate::roles::Role;
    let mut made = Vec::new();
    for stands in &reading.unknowns {
        let (StandsFor::Natural(atom) | StandsFor::Above(atom)) = stands else {
            continue;
        };
        let Some(luminus_kernel::NumberRead { signed, arguments }) = check.number_read(*atom)?
        else {
            continue;
        };
        let mut lemmas: Vec<(Role, &[Value<Unknown>])> = Vec::new();
        if signed {
            lemmas.push((Role::IntegerRangeLow, &arguments));
            lemmas.push((Role::IntegerRangeHigh, &arguments));
            if let Some(sign) = arguments.first()
                && is_unsigned(check, *sign)?
            {
                lemmas.push((Role::IntegerNatural, &arguments[1..]));
            }
        } else {
            lemmas.push((Role::UnsignedValueIsBelowPowerOfTwo, &arguments));
        }
        for (name, at) in lemmas {
            let Some((block, member)) = check.run_mut().role(name) else {
                continue;
            };
            let target = check.run_mut().import(block, member);
            if let Ok(applied) = check.member_applied(target, at) {
                made.push(applied);
            }
        }
    }
    Ok(made)
}

/// The hypotheses the checker makes of two values of a fixed integer type
/// (`language/proofs.md`, Hypotheses the checker makes, group 1), read by
/// `natural` on an unsigned type and by `integer` on a signed one, in the
/// order of the scope: of `Not(a == b)` that their numbers differ, of
/// `Not(Not(a == b))` and of `a == b` with exactly one side a literal
/// that they are equal. Each is a call of a lemma of
/// `fixed_integers.lus` at the sign, the width, the two values and the
/// hypothesis. O(the hypotheses).
fn of_fixed_values(
    check: &mut Ck<'_>,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
) -> Elab<Vec<(Value<Unknown>, Value<Unknown>)>> {
    use crate::roles::Role;
    use luminus_kernel::Relation;
    let mut made = Vec::new();
    for (value, type_) in hypotheses {
        let Some(found) = check.fixed_relation(*type_)? else {
            continue;
        };
        if found.relation == Relation::Equal && !found.one_literal {
            continue;
        }
        let unsigned = is_unsigned(check, found.sign)?;
        if !unsigned && !is_signed(check, found.sign)? {
            continue;
        }
        let name = match (found.relation, unsigned) {
            (Relation::Equal, true) => Role::EqualUnsigned,
            (Relation::Equal, false) => Role::EqualValues,
            (Relation::Differ, true) => Role::DifferingUnsigned,
            (Relation::Differ, false) => Role::DifferingValues,
            (Relation::NotDiffer, true) => Role::NotDifferingUnsigned,
            (Relation::NotDiffer, false) => Role::NotDifferingValues,
        };
        let arguments: Vec<Value<Unknown>> = if unsigned {
            vec![found.width, found.left, found.right, *value]
        } else {
            vec![found.sign, found.width, found.left, found.right, *value]
        };
        let Some((block, member)) = check.run_mut().role(name) else {
            continue;
        };
        let target = check.run_mut().import(block, member);
        if let Ok(applied) = check.member_applied(target, &arguments) {
            made.push(applied);
        }
    }
    Ok(made)
}

/// Whether a sign is `.Signed`, the second constructor of the `Sign`.
fn is_signed(check: &mut Ck<'_>, sign: Value<Unknown>) -> Elab<bool> {
    Ok(constructor_of(check, sign)? == Some(1))
}

/// Whether a sign is `.Unsigned`, the first constructor of the `Sign`
/// (`library/fixed_integers.lus`).
fn is_unsigned(check: &mut Ck<'_>, sign: Value<Unknown>) -> Elab<bool> {
    Ok(constructor_of(check, sign)? == Some(0))
}

/// The number of the constructor a value of no field is, where it is one.
fn constructor_of(check: &mut Ck<'_>, value: Value<Unknown>) -> Elab<Option<u32>> {
    let weak = check.weak_head(value)?;
    let (luminus_kernel::Shape::Rigid(mentioned, None), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let declaration = match mentioned.block {
        Some(block) => block.declaration(mentioned.member),
        None => check.run().writer.declaration(mentioned.member),
    };
    Ok(match declaration {
        Some(luminus_terms::Declaration::Constructor { number, .. }) => Some(number),
        _ => None,
    })
}

/// The locals of the scope that the goal, the hypotheses and their types
/// read, and those the types of these and the values of the locals with
/// a value read: what a decided term is closed over. A local with a value
/// that is no proof is no binder: it is written inside the term as its
/// value (`quote_closed`). A proof is read by its type alone, so its
/// value is not written.
///
/// The binders are in the order of the scope where their types allow it.
/// A type read through a local with a value may read a local after it, as
/// a parameter `less: a * c <= b * c` reads `a1` where a branch defined
/// `a` as `.Successor(a1)`: each binder comes after those its type reads,
/// through the values of the locals with one.
///
/// O(what is read times the scope), and for the order O(the binders
/// times what their types read through values).
pub(crate) fn read_locals(
    check: &mut Ck<'_>,
    _: &Own,
    goal: Value<Unknown>,
    values: &[Value<Unknown>],
    types: &[Value<Unknown>],
) -> Elab<Vec<luminus_kernel::Local<Unknown>>> {
    let scope: Vec<luminus_kernel::Local<Unknown>> = check
        .run()
        .scope
        .iter()
        .filter_map(|entry| match entry.local {
            Value::Local(local) => Some(local),
            _ => None,
        })
        .collect();
    // A proof is read by its type alone: it is a binder whatever its
    // value, and what its value names is not read.
    let mut proofs = Vec::new();
    for &local in &scope {
        if check.local_value(local).is_some()
            && matches!(check.is_proposition(check.local_type(local)), Ok(true))
        {
            proofs.push(local);
        }
    }
    // What a local taken reads: its type, and its value where it is
    // written as that value.
    let mut written: Vec<Option<Value<Unknown>>> = vec![None; scope.len()];
    let mut taken = vec![false; scope.len()];
    let mut work: Vec<Value<Unknown>> = std::iter::once(goal)
        .chain(values.iter().copied())
        .chain(types.iter().copied())
        .collect();
    while let Some(value) = work.pop() {
        for position in 0..scope.len() {
            if taken[position] || !check.names_any_through(value, &[scope[position]], &proofs)? {
                continue;
            }
            taken[position] = true;
            let local = scope[position];
            work.push(check.local_type(local));
            // A value that holds an unknown not solved yet, as the name
            // of a statement reserved in front, is no value yet: the local
            // stands for itself, a binder, as one with no value does.
            if let Some(defined) = check.local_value(local)
                && !proofs.contains(&local)
                && !check.holds_unknown(defined)?
            {
                written[position] = Some(defined);
                work.push(defined);
            }
        }
    }
    let binders: Vec<usize> = (0..scope.len())
        .filter(|&position| taken[position] && written[position].is_none())
        .collect();
    // The binders each binder's type reads, through the values written.
    let mut after: Vec<Vec<usize>> = Vec::with_capacity(binders.len());
    for &binder in &binders {
        let mut reads = Vec::new();
        let mut seen = vec![false; scope.len()];
        let mut work = vec![check.local_type(scope[binder])];
        while let Some(value) = work.pop() {
            for position in 0..scope.len() {
                if seen[position] || !taken[position] || position == binder {
                    continue;
                }
                if !check.names_any_through(value, &[scope[position]], &proofs)? {
                    continue;
                }
                seen[position] = true;
                match written[position] {
                    Some(defined) => work.push(defined),
                    None => reads.push(position),
                }
            }
        }
        after.push(reads);
    }
    // Each binder once those it reads are placed, the first in the scope
    // first.
    let mut placed = vec![false; scope.len()];
    let mut order = Vec::with_capacity(binders.len());
    while order.len() < binders.len() {
        let next = (0..binders.len())
            .find(|&at| !placed[binders[at]] && after[at].iter().all(|&position| placed[position]))
            .or_else(|| (0..binders.len()).find(|&at| !placed[binders[at]]));
        let Some(at) = next else { break };
        placed[binders[at]] = true;
        order.push(scope[binders[at]]);
    }
    Ok(order)
}

/// The places of the hypotheses whose statements a certificate names,
/// in order.
fn used(reading: &Reading<Unknown>, certificate: &Certificate) -> Vec<usize> {
    let mut used = Vec::new();
    let mut note = |source: Option<&Source>| {
        if let Some(Source::Hypothesis(place)) = source {
            used.push(*place);
        }
    };
    let fact = |fact: &FactRef, note: &mut dyn FnMut(Option<&Source>)| {
        if let FactRef::Problem(index) = fact {
            note(reading.facts.get(*index as usize));
        }
    };
    for step in &certificate.steps {
        match step {
            Step::Add { parts } => {
                for (part, _) in parts {
                    fact(part, &mut note);
                }
            }
            Step::Divide { fact: part, .. } | Step::End { fact: part } => fact(part, &mut note),
            Step::Use { guarded, guards } => {
                note(reading.guarded.get(*guarded as usize));
                for guard in guards {
                    fact(guard, &mut note);
                }
            }
            Step::Differ { difference } => note(reading.differences.get(*difference as usize)),
            Step::Multiply { left, right } => {
                fact(left, &mut note);
                fact(right, &mut note);
            }
            Step::Split { .. } | Step::Product { .. } => {}
        }
    }
    used.sort_unstable();
    used.dedup();
    used
}

/// Whether values give a product of unknowns another value than the
/// product of its factors.
fn products_broken(reading: &Reading<Unknown>, values: &[Rational]) -> bool {
    reading
        .unknowns
        .iter()
        .enumerate()
        .any(|(unknown, stands)| match stands {
            StandsFor::Product(factors) => {
                let mut product = Rational::whole(Integer::ONE);
                for factor in factors {
                    product = product.times(&values[*factor as usize]);
                }
                product != values[unknown]
            }
            _ => false,
        })
}

/// The values of the atoms, as a message that says it in a clause shows
/// them: `, where a = 3 and b = 0`, or nothing.
fn shown(check: &mut Ck<'_>, reading: &Reading<Unknown>, values: &[Rational]) -> String {
    let parts: Vec<String> = atoms(check, reading, values)
        .into_iter()
        .map(|(atom, value)| format!("`{atom}` = {value}"))
        .collect();
    match parts.as_slice() {
        [] => String::new(),
        [one] => format!(", where {one}"),
        [rest @ .., last] => format!(", where {} and {last}", rest.join(", ")),
    }
}

/// Each atom a reading stands for, written as a term where the walk
/// stands, with its value in a solution: a number, `m/n` at the rational
/// sort. A product is not an atom. O(the atoms, and each as a term).
fn atoms(
    check: &mut Ck<'_>,
    reading: &Reading<Unknown>,
    values: &[Rational],
) -> Vec<(String, String)> {
    let mut atoms = Vec::new();
    for (unknown, stands) in reading.unknowns.iter().enumerate() {
        let (atom, value) = match stands {
            StandsFor::Natural(atom) | StandsFor::Fraction(atom) => {
                (*atom, values[unknown].clone())
            }
            StandsFor::Above(atom) => (*atom, values[unknown].minus(&values[unknown + 1])),
            StandsFor::Below(_) | StandsFor::Made | StandsFor::Product(_) => continue,
        };
        atoms.push((crate::printer::printed(check, atom), value.to_string()));
    }
    atoms
}

/// What a failed goal of arithmetic names (`language/proofs.md`,
/// Outcomes; `language/errors.md`): the goal, what asked for it, a value
/// of every atom, the hypotheses the problem read, and the first product
/// the values break, in the template given.
fn counterexample(
    check: &mut Ck<'_>,
    own: &Own,
    (goal, template): (Value<Unknown>, &'static str),
    reading: &Reading<Unknown>,
    values: &[Rational],
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
) -> Message {
    let goal = crate::printer::printed(check, goal);
    let asked = asked_by(check, own.unknown());
    let atoms = atoms(check, reading, values);
    let values_named = match atoms.is_empty() {
        true => Named::Text("any values".to_owned()),
        false => Named::Record(
            atoms
                .iter()
                .map(|(atom, value)| (atom.clone(), Named::Text(value.clone())))
                .collect(),
        ),
    };
    let mut read = Vec::new();
    for source in reading
        .facts
        .iter()
        .chain(&reading.differences)
        .chain(&reading.guarded)
    {
        if let luminus_kernel::Source::Hypothesis(place) = source
            && !read.contains(place)
        {
            read.push(*place);
        }
    }
    let read: Vec<Named> = read
        .into_iter()
        .map(|place| {
            Named::Text(format!(
                "`{}`",
                crate::printer::printed(check, hypotheses[place].1)
            ))
        })
        .collect();
    let hypotheses_named = match read.is_empty() {
        true => Named::Text("none".to_owned()),
        false => Named::List(read),
    };
    // The first product the values break, with the value they give it.
    let product = reading
        .unknowns
        .iter()
        .enumerate()
        .find_map(|(unknown, stands)| {
            let StandsFor::Product(factors) = stands else {
                return None;
            };
            let mut product = Rational::whole(Integer::ONE);
            for factor in factors {
                product = product.times(&values[*factor as usize]);
            }
            (product != values[unknown]).then(|| {
                let factors: Vec<String> = factors
                    .iter()
                    .map(|factor| values[*factor as usize].to_string())
                    .collect();
                format!("{} is not {}", factors.join(" * "), values[unknown])
            })
        })
        .unwrap_or_default();
    Message::new(template)
        .with("goal", Named::Text(goal))
        .with("asked", Named::Text(asked))
        .with("values", values_named)
        .with("hypotheses", hypotheses_named)
        .with("product", Named::Text(product))
}

/// What asked for a hole, in words (`language/errors.md`): the `_` the
/// program wrote, a binder a call leaves out, or what an operator owes.
fn asked_by(check: &Ck<'_>, unknown: Unknown) -> String {
    let run = check.run();
    let Some(entry) = run.unknowns.get(unknown) else {
        return "the checker".to_owned();
    };
    let operator = match entry.place.at {
        crate::names::At::Node(node) => matches!(
            run.statement.expression(node),
            luminus_syntax::Expression::Operation { .. }
        ),
        crate::names::At::Token(_) => false,
    };
    match &entry.role {
        crate::unknowns::Purpose::Hole { .. } => "the `_` written here".to_owned(),
        crate::unknowns::Purpose::Binder {
            name: Some(name), ..
        } if operator => {
            format!("`{name}`, which the operator owes")
        }
        crate::unknowns::Purpose::Binder {
            name: Some(name), ..
        } => {
            format!("`{name}`, a binder the call leaves out")
        }
        _ => "the checker".to_owned(),
    }
}

/// The search refuted the problem of every hypothesis but not that of
/// those its certificate named: a fault of the compiler.
fn fault(check: &mut Ck<'_>, at: At) -> Stop {
    check.run_mut().error(
        Code::CompilerFault,
        at,
        Message::new("the hypotheses a decided goal used do not decide it alone"),
    )
}
