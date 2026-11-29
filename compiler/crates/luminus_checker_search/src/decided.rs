//! The decider of a goal of arithmetic (`language/proofs.md`, Decided
//! arithmetic), which the driver asks where the head of a goal has no
//! decider of its own (`deciders.rs`), and that of `Equal` and of `Empty`
//! ask first.
//!
//! The goal and every hypothesis in scope are read by the rules'
//! reading (`luminus_rules`, `reading.rs`), the problem is searched
//! (`luminus_decide`), and where it is refuted the proof is the `decided`
//! term of the goal, of the hypotheses the certificate names and of the
//! certificate (`ProofPart::Decided`). The hypotheses it names are read
//! again alone and searched again, so the term holds what its evidence
//! reads and its certificate is over that reading, which the rules
//! make too. Where the problem has a solution, the error is that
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
//! type with a view, that their numbers differ or are equal
//! (`through_views`); of each atom read that is the number of a view, its
//! range (`ranges`); of each that is the number of an address in hand,
//! its bound by `held_bounded` (`in_hand_bounds`); the facts of the
//! tokens whose parts and addresses are read (`token_facts.rs`,
//! `of_atoms`); the bounds of a `depth`
//! (`judgment.rs`, `depth_bounds`); the step of each `length` of a
//! content that the problem reads as an atom, in the order found
//! (`contents.rs`, `length_steps`); and what the rules with a condition
//! prove of the atoms (`conditional.rs`, `steps`): their instances are
//! equations of a closure kept for the goal, never hypotheses of the
//! problem, and of each class that closure makes, each term it shares
//! with the arithmetic, an atom read or a number the arithmetic
//! interprets, is stated equal to the first of its class. The problem is
//! read again with them until a reading brings no new one. Where that
//! does not refute it, the equations in scope are given to the same
//! closure, since they only add facts: the closure and the arithmetic
//! exchange equalities of the terms they share until neither finds more
//! (`equality.rs`, `of_atoms`, `exchanged`), and a
//! call it proves equal to a call on closed values or with a closed
//! operand gives an equation; the products, quotients and remainders the
//! reading read with an operand it proves closed are read among them,
//! each a hole the closure solves. The problem is read once more. An
//! `Equal` between terms that are no numbers states no fact to the
//! arithmetic, but through the numbers it makes equal.
//!
//! The laws of a fraction type the reading
//! asks for (`Check::stated_mention`) are found by the member they name and stated
//! among what the block read.
//!
//! **What the term holds.** The hypotheses a hole names are those a step
//! of its certificate reads (`used`), in the order of the list above.
//! The hole is closed over the locals that the goal or the type of a
//! hypothesis it names mentions, each after the locals its type reads,
//! through the values of the locals that have one (`read_locals`), and
//! applied to them and to the hypotheses at its site. A proof is read by
//! its type alone and is a binder whatever its value; any other local
//! with a value is written where it is mentioned
//! (`compiler/architecture.md`, Decided holes).
//!
//! **A goal that reads an unknown** not solved yet is no answer yet: the
//! goal waits on it, and the driver keeps it (`deciders.rs`). A local
//! whose value holds an unknown not solved yet stands for itself in the
//! term, a binder, as one with no value does.
//!
//! Time: the reading of the goal and of every hypothesis in scope, the
//! search, then the reading and the search again over what was used.
//! Space: the problem.

use crate::deciders::{Answer, Failure, Goal, Proof, Said};
use luminus_decide::{Answer as Searched, decide};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::terms::Unknown;
use luminus_rules::{Reading, StandsFor, Value};
use luminus_structures::{Integer, Rational};

use crate::layer::Searching;
use luminus_checker_asking::views::view_of;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_names::names::At;
use luminus_names::role_table::Role;

/// The decider of a goal of arithmetic, where the rules' reading reads
/// it (`deciders.rs`): the goal and its hypotheses read, the problem
/// searched, and the `decided` term of the hypotheses its certificate
/// names.
pub(crate) fn arithmetic(check: &mut Searching<'_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let hypotheses = goal.hypotheses(check)?;
    let answer = from_hypotheses(check, goal, hypotheses)?;
    // An equation of a type with a view the reading does not read is
    // read through the view (`through_goal`).
    if matches!(answer, Answer::NotMine)
        && let Some(through) = crate::decided::through_goal(check, goal)?
    {
        return Ok(through);
    }
    Ok(answer)
}

/// The arithmetic of a goal, from hypotheses, each a value and its type.
fn from_hypotheses(
    check: &mut Searching<'_>,
    goal: &Goal<'_>,
    hypotheses: Vec<(Value, Value)>,
) -> Stopping<Answer> {
    let hole = goal.hole();
    let type_ = goal.type_();
    // What the checker makes of the equalities of fixed integers in
    // scope, after them.
    let mut hypotheses = hypotheses;
    let of_values = through_views(check, &hypotheses)?;
    hypotheses.extend(of_values);
    let types: Vec<Value> = hypotheses.iter().map(|(_, type_)| *type_).collect();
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
    let mut made = ranges(check, &reading)?;
    made.extend(in_hand_bounds(check, &reading)?);
    made.extend(crate::token_facts::of_atoms(
        check,
        &reading,
        &mut crate::token_facts::Facts::at(goal.at()),
    )?);
    made.extend(crate::judgment::depth_bounds(check, goal, &reading)?);
    // The steps of the atoms: the length of a list seen as an array, and
    // the rules with a condition (`conditional.rs`), whose right sides
    // bring atoms of their own, read in turn.
    let mut stepped = Vec::new();
    let mut stepping = crate::conditional::Stepping::default();
    let mut undecided = Vec::new();
    let mut conditions = Vec::new();
    let mut reading = reading;
    loop {
        made.extend(crate::contents::length_steps(
            check,
            &reading,
            &mut stepped,
        )?);
        let roots = typed_atoms(check, &reading)?;
        let mut rules = crate::conditional::steps(check, goal, &roots, &mut stepping)?;
        if let Some(budget) = rules.stopped {
            return Ok(Answer::Fails(Failure::Stopped(budget)));
        }
        made.append(&mut rules.shared);
        undecided.append(&mut rules.undecided);
        rules.proof_placed(&mut conditions);
        if made.is_empty() {
            break;
        }
        hypotheses.append(&mut made);
        let types: Vec<Value> = hypotheses.iter().map(|(_, type_)| *type_).collect();
        reading = match check.read_hole(&types, type_)? {
            Some(reading) => reading,
            None => return Ok(Answer::NotMine),
        };
    }
    let mut answer = searched(check, goal, &reading.problem)?;
    let mut splits = Vec::new();
    // What the closure of the equations proves of the atoms read, where
    // the problem is not refuted without it: it only adds facts, so it is
    // asked where it can change the answer (`equality.rs`, `of_atoms`).
    if !matches!(answer, Searched::Refuted(_)) {
        let atoms: Vec<(Value, bool)> = reading
            .unknowns
            .iter()
            .filter_map(|stands| match stands {
                StandsFor::Natural(atom) => Some((*atom, false)),
                StandsFor::Above(atom) => Some((*atom, true)),
                _ => None,
            })
            .collect();
        let fractions: Vec<Value> = reading
            .unknowns
            .iter()
            .filter_map(|stands| match stands {
                StandsFor::Fraction(atom) => Some(*atom),
                _ => None,
            })
            .collect();
        let (of_closure, named) = crate::equality::of_atoms(
            check,
            goal,
            (&atoms, &fractions, &reading.calls),
            &hypotheses,
            &mut stepping,
        )?;
        let mut rules = stepping.take_steps();
        if let Some(budget) = rules.stopped {
            return Ok(Answer::Fails(Failure::Stopped(budget)));
        }
        undecided.append(&mut rules.undecided);
        rules.proof_placed(&mut conditions);
        splits = named;
        if !of_closure.is_empty() {
            hypotheses.extend(of_closure);
            let types: Vec<Value> = hypotheses.iter().map(|(_, type_)| *type_).collect();
            if let Some(again) = check.read_hole(&types, type_)? {
                answer = searched(check, goal, &again.problem)?;
                reading = again;
            }
        }
    }
    let hypotheses = hypotheses.as_slice();
    match answer {
        Searched::Refuted(certificate) => {
            // The hypotheses the certificate names, read alone and
            // searched again, until the certificate names each of them:
            // the term holds those and no other (`Reading::named`). Each
            // round only drops, so it ends.
            let Ok(read) = luminus_rules::refutes(&reading.problem, &certificate) else {
                return Err(fault(check, goal.at()));
            };
            let mut used: Vec<(Value, Value)> = reading
                .named(&read)
                .into_iter()
                .map(|place| hypotheses[place])
                .collect();
            let words = loop {
                let types: Vec<Value> = used.iter().map(|&(_, type_)| type_).collect();
                let Some(alone) = check.read_hole(&types, type_)? else {
                    return Err(fault(check, goal.at()));
                };
                // Searched again within what the question has left: where
                // that runs out, the goal stopped, and nothing is a fault.
                let certificate = match searched(check, goal, &alone.problem)? {
                    Searched::Refuted(certificate) => certificate,
                    Searched::Stopped => {
                        return Ok(Answer::Fails(Failure::Stopped(
                            luminus_rules::Budget::Operations,
                        )));
                    }
                    Searched::Holds(_) => return Err(fault(check, goal.at())),
                };
                let Ok(read) = luminus_rules::refutes(&alone.problem, &certificate) else {
                    return Err(fault(check, goal.at()));
                };
                let named = alone.named(&read);
                if named.len() == used.len() {
                    break certificate.to_words();
                }
                used = named.into_iter().map(|place| used[place]).collect();
            };
            let (values, types): (Vec<Value>, Vec<Value>) = used.into_iter().unzip();
            let named: Vec<luminus_rules::Local> =
                conditions.iter().filter_map(|step| step.names).collect();
            let locals = read_locals(check, goal, &types, &named)?;
            // The proofs of the conditions the hypotheses made rest on,
            // each a step before it.
            let mut steps = conditions;
            let result = Proof::decided(type_, (values, types), words, locals).placed(&mut steps);
            Ok(Answer::Proved(Proof { steps, result }))
        }
        Searched::Holds(values) => {
            let broken = products_broken(&reading, &values);
            let template = if reading.depth && !broken {
                Template::Depth
            } else if broken {
                Template::Product
            } else {
                Template::Fails
            };
            let read = atoms_read(&reading);
            // The types of the hypotheses the problem read, each once.
            let mut places = Vec::new();
            for source in reading
                .facts
                .iter()
                .chain(&reading.differences)
                .chain(&reading.guarded)
            {
                if let luminus_rules::Source::Hypothesis(place) = source
                    && !places.contains(place)
                {
                    places.push(*place);
                }
            }
            let hypotheses_read = places
                .into_iter()
                .map(|place| hypotheses[place].1)
                .collect();
            let counterexample = Counterexample {
                template,
                hole: goal.hole(),
                goal: type_,
                unknowns: reading.unknowns,
                values,
                hypotheses: hypotheses_read,
            };
            Ok(Answer::Fails(Failure::refuted_by(
                template.code(),
                template.section(),
                Said::Counterexample(Box::new(counterexample)),
                read,
                undecided
                    .into_iter()
                    .map(crate::deciders::Split::Condition)
                    .chain(splits)
                    .collect(),
            )))
        }
        Searched::Stopped => Ok(Answer::Fails(Failure::Stopped(
            luminus_rules::Budget::Operations,
        ))),
    }
}

/// The atoms a reading read.
fn atoms_read(reading: &Reading) -> Vec<Value> {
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

/// The atoms of a reading, each with its type: the type it waits at,
/// else the `Natural` or the `Integer` it stands for.
fn typed_atoms(check: &mut Searching<'_>, reading: &Reading) -> Stopping<Vec<(Value, Value)>> {
    let mut typed = Vec::new();
    for stands in &reading.unknowns {
        let (atom, role) = match stands {
            StandsFor::Natural(atom) => (*atom, Some(luminus_names::role_table::Role::Natural)),
            StandsFor::Above(atom) | StandsFor::Below(atom) => {
                (*atom, Some(luminus_names::role_table::Role::Integer))
            }
            StandsFor::Fraction(atom) => (*atom, None),
            _ => continue,
        };
        let type_ = match (check.type_of_waiting(atom)?, role) {
            (Some(type_), _) => Some(type_),
            (None, Some(role)) => luminus_checker_asking::library::library_value(check, role, &[])?,
            (None, None) => None,
        };
        if let Some(type_) = type_ {
            typed.push((atom, type_));
        }
    }
    Ok(typed)
}

/// A problem searched within the operations the question in work has left,
/// which it spends (`deciders::budget`).
fn searched(
    check: &mut Searching<'_>,
    goal: &Goal<'_>,
    problem: &luminus_rules::terms::arithmetic::Problem,
) -> Stopping<Searched> {
    Ok(decide(
        problem,
        &mut crate::deciders::budget(check, goal)?.operations,
    ))
}

/// Decides a goal of arithmetic from hypotheses, quietly: what the
/// closure of decided equality asks of two numbers (`equality.rs`).
pub(crate) fn from_given(
    check: &mut Searching<'_>,
    goal: Value,
    hypotheses: &[(Value, Value)],
) -> Stopping<crate::deciders::Quietly> {
    // The closure keeps only a proof: no message is made of a failure.
    crate::deciders::quietly(check, goal, None, Some(hypotheses), |_, _| ())
}

/// The range of each atom a reading met that is the number of a view
/// (`language/proofs.md`, Decided arithmetic, Terms; `luminus_checker_asking`, `views.rs`,
/// `range_of`): `in_range` of the view at the value the atom is called on,
/// a hypothesis whose proof is that call. O(the atoms).
fn ranges(check: &mut Searching<'_>, reading: &Reading) -> Stopping<Vec<(Value, Value)>> {
    let mut made = Vec::new();
    for stands in &reading.unknowns {
        let (StandsFor::Natural(atom) | StandsFor::Above(atom)) = stands else {
            continue;
        };
        if let Some(range) = luminus_checker_asking::views::range_of(check, *atom)? {
            made.push(range);
        }
    }
    Ok(made)
}

/// The bound of each address read whose `Pointer` the program has in
/// hand (`language/memory.md`, Addresses): `held_bounded` at it, a
/// hypothesis whose type, `Bounded(at)`, the reading reads as numbers.
/// The rules check that the value is in hand. O(the atoms).
fn in_hand_bounds(check: &mut Searching<'_>, reading: &Reading) -> Stopping<Vec<(Value, Value)>> {
    use luminus_names::role_table::Role;
    let mut made = Vec::new();
    let mut bounded = Vec::new();
    for stands in &reading.unknowns {
        let (StandsFor::Natural(atom) | StandsFor::Above(atom)) = stands else {
            continue;
        };
        // The atom is the number of the address through its view.
        let weak = check.weak_head(*atom)?;
        let Some((_, arguments)) = check.application(weak)? else {
            continue;
        };
        let Some(&number_of) = arguments.last() else {
            continue;
        };
        let Some(call) = luminus_checker_asking::library::library_call(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            number_of,
            &[Role::AddressOf],
        )?
        else {
            continue;
        };
        let [_, at] = call[..] else {
            continue;
        };
        let Value::Local(local) = check.force(at)? else {
            continue;
        };
        if bounded.contains(&local) || !matches!(check.in_hand(local), Ok(true)) {
            continue;
        }
        bounded.push(local);
        let type_ = check.local_type(local);
        if let Some(fact) = crate::contents::lemma(check, Role::HeldBounded, &[type_, at])? {
            made.push(fact);
        }
    }
    Ok(made)
}

/// The hypotheses the checker makes of two values of a type with a view
/// (`language/proofs.md`, Hypotheses the checker makes, group 1), in the
/// order of the scope: of `a == b` that their numbers are equal, of
/// `Not(a == b)` that they differ, and of `Not(Not(a == b))` that they do
/// not differ, which the reading takes as the equation. Each is a call of
/// a lemma of the prelude over the view (`luminus_checker_asking`, `views.rs`). O(the hypotheses).
fn through_views(
    check: &mut Searching<'_>,
    hypotheses: &[(Value, Value)],
) -> Stopping<Vec<(Value, Value)>> {
    use luminus_names::role_table::Role;
    use luminus_rules::Relation;
    let mut made = Vec::new();
    for (value, type_) in hypotheses {
        let Some(found) = check.relation(*type_)? else {
            continue;
        };
        let Some(view) = luminus_checker_asking::views::view_of(check, found.of)? else {
            continue;
        };
        let role = match found.relation {
            Relation::Equal => Role::ViewEqual,
            Relation::Differ => Role::ViewDiffer,
            Relation::NotDiffer => Role::ViewNotDiffer,
        };
        if let Some(lemma) = luminus_checker_asking::views::lemma(
            check,
            role,
            view,
            &[found.left, found.right, *value],
        )? {
            made.push(lemma);
        }
    }
    Ok(made)
}

/// The locals of the scope that the goal and the types of the hypotheses
/// read, and those the types of these and the values of the locals with
/// a value read: what a decided term is closed over. The hypotheses are
/// written at its site, what it is applied to, so what they read is not
/// closed over. A local with a value that is no proof is no binder: it is
/// written inside the term as its value (`quote_closed`). A proof is read
/// by its type alone, so its value is not written.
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
    check: &mut Searching<'_>,
    of: &Goal<'_>,
    types: &[Value],
    before: &[luminus_rules::Local],
) -> Stopping<Vec<luminus_rules::Local>> {
    let goal = of.type_();
    // The locals of the scope, then the binders the goal opened, then
    // those of the branches of a proof by cases it stands in.
    let mut scope: Vec<luminus_rules::Local> = check
        .state
        .scope()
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
        let type_ = check.local_type(local);
        if check.local_value(local).is_some() && matches!(check.is_proposition(type_), Ok(true)) {
            proofs.push(local);
        }
    }
    // What a local taken reads: its type, and its value where it is
    // written as that value.
    let mut written: Vec<Option<Value>> = vec![None; scope.len()];
    let mut taken = vec![false; scope.len()];
    let mut work: Vec<Value> = std::iter::once(goal).chain(types.iter().copied()).collect();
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

/// Whether values give a product of unknowns another value than the
/// product of its factors.
fn products_broken(reading: &Reading, values: &[Rational]) -> bool {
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

/// Which message a counterexample says: the goal reads a `depth`
/// (LUS3006), a product of unknowns is broken by the values (LUS3008),
/// or the goal fails (LUS3001).
#[derive(Clone, Copy)]
enum Template {
    Depth,
    Product,
    Fails,
}

impl Template {
    fn code(self) -> Code {
        match self {
            Template::Depth => Code::DepthNotBelowLevel,
            Template::Product => Code::ArithmeticHoleNotDecided,
            Template::Fails => Code::ArithmeticHoleFails,
        }
    }

    fn section(self) -> &'static str {
        match self {
            Template::Depth => "proofs.md#depth",
            Template::Product | Template::Fails => "proofs.md#decided-arithmetic",
        }
    }

    fn text(self) -> &'static str {
        match self {
            Template::Depth => {
                "the type reaches a mask whose bound is not below the level, or one nothing in scope bounds: `{goal}`, asked for by {asked}, fails where {values}; the hypotheses read are {hypotheses}"
            }
            Template::Product => {
                "a product of numbers that are not closed is in play: `{goal}`, asked for by {asked}, read with each product as a number of its own fails where {values}, even with the facts of products, but only where {product}; the hypotheses read are {hypotheses}"
            }
            Template::Fails => {
                "`{goal}`, asked for by {asked}, does not follow from the hypotheses in scope: they hold and it does not where {values}; the hypotheses read are {hypotheses}"
            }
        }
    }
}

/// What the message of a failed goal of arithmetic is made from
/// (`deciders::Said`): the goal, the hole that asked for it, what each
/// unknown of the problem stands for and its value in the solution, and
/// the types of the hypotheses the problem read. Nothing of it is
/// printed until the message is made.
pub(crate) struct Counterexample {
    template: Template,
    hole: Unknown,
    goal: Value,
    unknowns: Vec<StandsFor>,
    values: Vec<Rational>,
    hypotheses: Vec<Value>,
}

impl Counterexample {
    /// What a failed goal of arithmetic names (`language/proofs.md`,
    /// Outcomes; `language/errors.md`): the goal, what asked for it, a
    /// value of every atom, the hypotheses the problem read, and the
    /// first product the values break, in its template; and the values
    /// as a clause shows them (`values`). O(the atoms and the hypotheses
    /// read, each as a term).
    pub(crate) fn made(&self, check: &mut Searching<'_>) -> (Message, String) {
        let goal = luminus_checker_report::printer::printed(check, self.goal);
        let asked = asked_by(check, self.hole);
        let atoms = self.atoms(check);
        let shown = shown(&atoms);
        let values_named = match atoms.is_empty() {
            true => Named::Text("any values".to_owned()),
            false => Named::Record(
                atoms
                    .into_iter()
                    .map(|(atom, value)| (atom, Named::Text(value)))
                    .collect(),
            ),
        };
        let read: Vec<Named> = self
            .hypotheses
            .iter()
            .map(|&type_| {
                Named::Text(format!(
                    "`{}`",
                    luminus_checker_report::printer::printed(check, type_)
                ))
            })
            .collect();
        let hypotheses_named = match read.is_empty() {
            true => Named::Text("none".to_owned()),
            false => Named::List(read),
        };
        let message = Message::new(self.template.text())
            .with("goal", Named::Text(goal))
            .with("asked", Named::Text(asked))
            .with("values", values_named)
            .with("hypotheses", hypotheses_named)
            .with("product", Named::Text(self.product_broken()));
        (message, shown)
    }

    /// The values of the atoms, as a message that says it in a clause
    /// shows them: `, where a = 3 and b = 0`, or nothing. O(the atoms,
    /// each as a term).
    pub(crate) fn values(&self, check: &mut Searching<'_>) -> String {
        let atoms = self.atoms(check);
        shown(&atoms)
    }

    /// Each atom the problem stands for, written as a term where the walk
    /// stands, with its value in the solution: a number, `m/n` at the
    /// rational sort. A product is not an atom. O(the atoms, and each as
    /// a term).
    fn atoms(&self, check: &mut Searching<'_>) -> Vec<(String, String)> {
        let values = &self.values;
        let mut atoms = Vec::new();
        for (unknown, stands) in self.unknowns.iter().enumerate() {
            let (atom, value) = match stands {
                StandsFor::Natural(atom) | StandsFor::Fraction(atom) => {
                    (*atom, values[unknown].clone())
                }
                StandsFor::Above(atom) => (*atom, values[unknown].minus(&values[unknown + 1])),
                StandsFor::Below(_) | StandsFor::Made | StandsFor::Product(_) => continue,
            };
            atoms.push((
                luminus_checker_report::printer::printed(check, atom),
                value.to_string(),
            ));
        }
        atoms
    }

    /// The first product the values break, with the value they give it,
    /// or nothing.
    fn product_broken(&self) -> String {
        let values = &self.values;
        self.unknowns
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
            .unwrap_or_default()
    }
}

/// Atoms and their values in a clause: `, where a = 3 and b = 0`, or
/// nothing.
fn shown(atoms: &[(String, String)]) -> String {
    let parts: Vec<String> = atoms
        .iter()
        .map(|(atom, value)| format!("`{atom}` = {value}"))
        .collect();
    match parts.as_slice() {
        [] => String::new(),
        [one] => format!(", where {one}"),
        [rest @ .., last] => format!(", where {} and {last}", rest.join(", ")),
    }
}

/// What asked for a hole, in words (`language/errors.md`): the `_` the
/// program wrote, a binder a call leaves out, or what an operator owes.
fn asked_by(check: &mut Searching<'_>, unknown: Unknown) -> String {
    let Some(entry) = luminus_checker_state::checker::unknowns(check)
        .get(unknown)
        .cloned()
    else {
        return "the checker".to_owned();
    };
    let run = &check.state;
    let operator = match entry.place.at {
        luminus_names::names::At::Node(node) => matches!(
            run.statement().expression(node),
            luminus_syntax::Expression::Operation { .. }
        ),
        luminus_names::names::At::Token(_) => false,
    };
    match &entry.role {
        luminus_checker_state::unknowns::Purpose::Hole { .. } => "the `_` written here".to_owned(),
        luminus_checker_state::unknowns::Purpose::Binder {
            name: Some(name), ..
        } if operator => {
            format!("`{name}`, which the operator owes")
        }
        luminus_checker_state::unknowns::Purpose::Binder {
            name: Some(name), ..
        } => {
            format!("`{name}`, a binder the call leaves out")
        }
        _ => "the checker".to_owned(),
    }
}

/// The search refuted the problem of every hypothesis but not that of
/// those its certificate named: a fault of the compiler.
fn fault(check: &mut Searching<'_>, at: At) -> Stop {
    check.state.error(
        Code::CompilerFault,
        at,
        Message::new("the hypotheses a decided goal used do not decide it alone"),
    )
}

/// A goal `a == b` at a type with a view, read through it: the goal
/// `number(a) == number(b)`, asked as a part of the goal under the same
/// hypotheses, and its proof given to `injective` (`Role::ViewInjective`).
/// None where the goal is no such `Equal`, or the part is not proved.
pub(crate) fn through_goal(
    check: &mut Searching<'_>,
    goal: &crate::deciders::Goal<'_>,
) -> Stopping<Option<crate::deciders::Answer>> {
    let Some(found) = check.relation(goal.type_())? else {
        return Ok(None);
    };
    if found.relation != luminus_rules::Relation::Equal {
        return Ok(None);
    }
    let Some(view) = view_of(check, found.of)? else {
        return Ok(None);
    };
    // `number(a) == number(b)`, at the number system.
    let number = luminus_rules::Callee::Field(view.view, 0);
    let left = luminus_checker_asking::unify::applied(check, number, &[found.left])?.0;
    let right = luminus_checker_asking::unify::applied(check, number, &[found.right])?.0;
    let Some((block, member)) = check.state.role(Role::Equal) else {
        return Ok(None);
    };
    let equal = check.rules.import(block, member);
    let Ok((numbers, _)) = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(equal),
        &[view.system, left, right],
    ) else {
        return Ok(None);
    };
    let mut steps = Vec::new();
    let proof = match goal.named_part(check, numbers, &[], &mut steps)? {
        Ok(proof) => proof,
        Err(answer) => return Ok(Some(answer)),
    };
    let Some((block, member)) = check.state.role(Role::ViewInjective) else {
        return Ok(None);
    };
    let target = check.rules.import(block, member);
    let given = [
        view.of,
        view.system,
        view.view,
        found.left,
        found.right,
        proof,
    ];
    let Ok((value, _)) = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(target),
        &given,
    ) else {
        return Ok(None);
    };
    Ok(Some(crate::deciders::Answer::Proved(
        crate::deciders::Proof {
            steps,
            result: luminus_rules::ProofPart::Value(value),
        },
    )))
}
