//! The decider of a goal of arithmetic (`language/proofs.md`, Decided
//! arithmetic), which the driver asks where the head of a goal has no
//! decider of its own (`deciders.rs`), and that of `Equal` and of `Empty`
//! ask first.
//!
//! The goal and every hypothesis in scope are read by the kernel's
//! reading (`luminus_kernel`, `reading.rs`), the problem is searched
//! (`luminus_decide`), and where it is refuted the proof is the `decided`
//! term of the goal, of the hypotheses the certificate names and of the
//! certificate (`ProofPart::Decided`). The hypotheses it names are read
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
//! closure of the equations in scope is asked, since it only adds facts:
//! the closure and the arithmetic exchange equalities until neither finds
//! more, each number of a class the closure makes stated equal to the
//! first of its class (`equality.rs`, `of_atoms`, `exchanged`), and a
//! call it proves equal to a call on closed values or with a closed
//! operand gives an equation; the products, quotients and remainders the
//! reading read with an operand it proves closed are read among them,
//! each a hole the closure solves. The problem is read once more. An
//! `Equal` between terms that are no numbers states no fact to the
//! arithmetic, but through the numbers it makes equal.
//!
//! The laws of a fraction type the reading
//! asks for (`Run::stated`) are found by the member they name and stated
//! among what the block read.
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
//! **A goal that reads an unknown** not solved yet is no answer yet: the
//! goal waits on it, and the driver keeps it (`deciders.rs`). A local
//! whose value holds an unknown not solved yet stands for itself in the
//! term, a binder, as one with no value does.
//!
//! Time: the reading of the goal and of every hypothesis in scope, the
//! search, then the reading and the search again over what was used.
//! Space: the problem.

use crate::deciders::{Answer, Failure, Goal, Proof};
use crate::unify::Own;
use luminus_decide::{Answer as Searched, decide};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Reading, Source, StandsFor, Value};
use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Certificate, FactRef, Step};
use luminus_terms::{Read as _, Unknown};

use crate::elaboration::{Ck, Elab, Stop};
use crate::names::At;

/// The decider of a goal of arithmetic, where the kernel's reading reads
/// it (`deciders.rs`): the goal and its hypotheses read, the problem
/// searched, and the `decided` term of the hypotheses its certificate
/// names.
pub(crate) fn arithmetic(check: &mut Ck<'_>, goal: &Goal<'_>) -> Elab<Answer> {
    let hypotheses = goal.hypotheses(check)?;
    from_hypotheses(check, goal, hypotheses)
}

/// The arithmetic of a goal, from hypotheses, each a value and its type.
fn from_hypotheses(
    check: &mut Ck<'_>,
    goal: &Goal<'_>,
    hypotheses: Vec<(Value<Unknown>, Value<Unknown>)>,
) -> Elab<Answer> {
    let hole = goal.hole();
    let type_ = goal.type_();
    // What the checker makes of the equalities of fixed integers in
    // scope, after them.
    let mut hypotheses = hypotheses;
    let of_values = of_fixed_values(check, &hypotheses)?;
    hypotheses.extend(of_values);
    let types: Vec<Value<Unknown>> = hypotheses.iter().map(|(_, type_)| *type_).collect();
    let Some(reading) = check.read_hole(&types, type_)? else {
        // A goal read nothing of where it meets an unknown: it is read
        // once the unknown is solved.
        return Ok(match check.unknown_held(type_)? {
            Some(on) if on != hole => Answer::Waits(on),
            _ => Answer::NotMine,
        });
    };
    // The facts the checker states of the atoms read, after those of the
    // scope, and the problem read again with them. A step of a length
    // brings atoms of its own, which are stepped in turn: each is a part
    // of the list before it, so the steps end.
    let mut made = built_in(check, &reading)?;
    made.extend(crate::judgment::depth_bounds(check, goal.own(), &reading)?);
    // The steps of the atoms: the length of a list seen as an array, and
    // the rules with a condition (`conditional.rs`), whose right sides
    // bring atoms of their own, read in turn.
    let mut stepped = Vec::new();
    let mut visited = crate::conditional::Visited::new();
    let mut undecided = Vec::new();
    let mut conditions = Vec::new();
    let mut reading = reading;
    loop {
        made.extend(crate::contents::length_steps(
            check,
            &reading,
            &mut stepped,
        )?);
        let rules = crate::conditional::steps(check, goal, &atoms_read(&reading), &mut visited)?;
        if let Some(budget) = rules.stopped {
            return Ok(Answer::Fails(Failure::Stopped(budget)));
        }
        made.extend(rules.made);
        undecided.extend(rules.undecided);
        conditions.extend(rules.proof);
        if made.is_empty() {
            break;
        }
        hypotheses.append(&mut made);
        let types: Vec<Value<Unknown>> = hypotheses.iter().map(|(_, type_)| *type_).collect();
        reading = match check.read_hole(&types, type_)? {
            Some(reading) => reading,
            None => return Ok(Answer::NotMine),
        };
    }
    let mut answer = searched(check, &reading.problem);
    let mut splits = Vec::new();
    // What the closure of the equations proves of the atoms read, where
    // the problem is not refuted without it: it only adds facts, so it is
    // asked where it can change the answer (`equality.rs`, `of_atoms`).
    if !matches!(answer, Searched::Refuted(_)) {
        let atoms: Vec<(Value<Unknown>, bool)> = reading
            .unknowns
            .iter()
            .filter_map(|stands| match stands {
                StandsFor::Natural(atom) => Some((*atom, false)),
                StandsFor::Above(atom) => Some((*atom, true)),
                _ => None,
            })
            .collect();
        let fractions: Vec<Value<Unknown>> = reading
            .unknowns
            .iter()
            .filter_map(|stands| match stands {
                StandsFor::Fraction(atom) => Some(*atom),
                _ => None,
            })
            .collect();
        let (of_closure, named) =
            crate::equality::of_atoms(check, (&atoms, &fractions, &reading.calls), &hypotheses)?;
        splits = named;
        if !of_closure.is_empty() {
            hypotheses.extend(of_closure);
            let types: Vec<Value<Unknown>> = hypotheses.iter().map(|(_, type_)| *type_).collect();
            if let Some(again) = check.read_hole(&types, type_)? {
                answer = searched(check, &again.problem);
                reading = again;
            }
        }
    }
    let hypotheses = hypotheses.as_slice();
    match answer {
        Searched::Refuted(certificate) => {
            let used = used(&reading, &certificate);
            let values: Vec<Value<Unknown>> =
                used.iter().map(|&place| hypotheses[place].0).collect();
            let types: Vec<Value<Unknown>> =
                used.iter().map(|&place| hypotheses[place].1).collect();
            // The hypotheses used, read alone, are what the term holds.
            let words = match check.read_hole(&types, type_)? {
                Some(alone) => match searched(check, &alone.problem) {
                    Searched::Refuted(certificate) => certificate.to_words(),
                    _ => return Err(fault(check, goal.at())),
                },
                None => return Err(fault(check, goal.at())),
            };
            let named: Vec<luminus_kernel::Local<Unknown>> =
                conditions.iter().filter_map(|step| step.names).collect();
            let locals = read_locals(check, goal, (&values, &types), &named)?;
            // The proofs of the conditions the hypotheses made rest on,
            // each a step before it.
            let mut steps = conditions;
            let result = Proof::decided(type_, values, words, locals).placed(&mut steps);
            Ok(Answer::Proved(Proof { steps, result }))
        }
        Searched::Holds(values) => {
            let broken = products_broken(&reading, &values);
            let (code, template) = if reading.depth && !broken {
                (
                    Code::DepthNotBelowLevel,
                    "the type reaches a mask whose bound is not below the level, or one nothing in scope bounds: `{goal}`, asked for by {asked}, fails where {values}; the hypotheses read are {hypotheses}",
                )
            } else if broken {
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
            let message = counterexample(
                check,
                goal.own(),
                (type_, template),
                &reading,
                &values,
                hypotheses,
            );
            let shown = shown(check, &reading, &values);
            Ok(Answer::Fails(Failure::Refuted {
                code,
                message,
                values: shown,
                read: atoms_read(&reading),
                splits: undecided
                    .into_iter()
                    .map(crate::deciders::Split::Condition)
                    .chain(splits)
                    .collect(),
            }))
        }
        Searched::Stopped => Ok(Answer::Fails(Failure::Stopped(
            luminus_kernel::Budget::Operations,
        ))),
    }
}

/// The atoms a reading read.
fn atoms_read(reading: &Reading<Unknown>) -> Vec<Value<Unknown>> {
    reading
        .unknowns
        .iter()
        .filter_map(|stands| match stands {
            StandsFor::Natural(atom)
            | StandsFor::Above(atom)
            | StandsFor::Below(atom)
            | StandsFor::Fraction(atom) => Some(*atom),
            _ => None,
        })
        .collect()
}

/// A problem searched within the operations the question in work has left,
/// which it spends (`elaboration.rs`, `Searching`); within those of the
/// run where no question is in work.
fn searched(check: &mut Ck<'_>, problem: &luminus_terms::arithmetic::Problem) -> Searched {
    match &mut check.run_mut().searching {
        Some(searching) => decide(problem, &mut searching.operations),
        None => decide(problem, &mut check.limits().operations),
    }
}

/// Decides a goal of arithmetic from hypotheses, quietly: what the
/// closure of decided equality asks of two numbers (`equality.rs`).
pub(crate) fn from_given(
    check: &mut Ck<'_>,
    goal: Value<Unknown>,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
) -> Elab<crate::deciders::Quietly> {
    crate::deciders::quietly(check, goal, None, Some(hypotheses))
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
    of: &Goal<'_>,
    (values, types): (&[Value<Unknown>], &[Value<Unknown>]),
    before: &[luminus_kernel::Local<Unknown>],
) -> Elab<Vec<luminus_kernel::Local<Unknown>>> {
    let goal = of.type_();
    // The locals of the scope, then the binders the goal opened, then
    // those of the branches of a proof by cases it stands in.
    let mut scope: Vec<luminus_kernel::Local<Unknown>> = check
        .run()
        .scope
        .iter()
        .filter_map(|entry| match entry.local {
            Value::Local(local) => Some(local),
            _ => None,
        })
        .chain(of.parameters().map(|&(local, _, _)| local))
        .collect();
    if let Some(within) = of.within() {
        let branch = within
            .hypotheses
            .iter()
            .filter_map(|&(proof, _)| match proof {
                Value::Local(local) => Some(local),
                _ => None,
            })
            .chain(within.made.iter().map(|&(local, _)| local));
        for local in branch {
            if !scope.contains(&local) {
                scope.push(local);
            }
        }
    }
    // Then those the steps before the term name.
    for &local in before {
        if !scope.contains(&local) {
            scope.push(local);
        }
    }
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
        let written = written_atom(check, atom).unwrap_or(atom);
        atoms.push((crate::printer::printed(check, written), value.to_string()));
    }
    atoms
}

/// An atom that is a call, written as its head at its arguments each
/// computed as decided equality reads it (`equality.rs`, `computed`): the
/// same value whatever an earlier step opened, so a message names it the
/// same way however the check ran. None for any other atom. O(the
/// arguments, each computed).
fn written_atom(check: &mut Ck<'_>, atom: Value<Unknown>) -> Option<Value<Unknown>> {
    let (luminus_kernel::Shape::Neutral(neutral), _) = check.shape(atom).ok()? else {
        return None;
    };
    let (block, member, arguments) = crate::equality::called(check, neutral)?;
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        let argument = check.argument_at(arguments, position).ok()?;
        values.push(crate::equality::computed(check, argument).ok()?);
    }
    let import = match block {
        Some(block) => check.run_mut().import(block, member),
        None => luminus_terms::Target::Own(member),
    };
    Some(check.member_applied(import, &values).ok()?.0)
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
