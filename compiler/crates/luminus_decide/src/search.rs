//! The search that refutes a problem of decided arithmetic, or finds the
//! counterexample (`language/proofs.md`, Decided arithmetic, Outcomes).
//!
//! The facts are bounds of the simplex (`simplex.rs`). Above it, the
//! search splits as SMT solvers do (Dutertre and de Moura 2006; Lean's
//! `omega` splits the same way, lazily): where the values the simplex
//! found are not whole, on a direction the facts bound whose value is
//! not (branch and bound, on the directions of `bounded.rs`, which make it
//! end); where they are whole, or `bounded.rs` gives a whole point, on a
//! difference that is zero there, or on a guard of a guarded fact whose
//! terms they break; and where they break nothing, they are the
//! counterexample. A branch whose bounds conflict ends at the sum
//! of the facts of the conflict. The branches are a loop over a stack,
//! and the tableau is shared by all of them: a branch takes back only
//! the bounds it set.
//!
//! The certificate is written as the search goes, in preorder: a split
//! where it is made, and at the end of a branch the steps that divide
//! the facts its sum needs divided, the sum and its end. Then the steps
//! no end reads are cut (`cut`).
//!
//! Time: each node of the tree is a `check` of the simplex; the nodes are
//! at most two for each difference and guard on a path, times the
//! branches on directions that are not whole, finite since each is
//! bounded. `budget` bounds the operations of the simplex,
//! and passing it is `Stopped`, never an answer. Space: the tableau, the
//! facts derived on the path and the certificate.

use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Certificate, FactRef, Form, Problem, Step};

use crate::bounded::{Reduced, reduced};
use crate::simplex::{Checked, Reason, Tableau};

/// What the search found.
#[derive(Debug)]
pub enum Answer {
    /// The problem has no solution: here is why.
    Refuted(Certificate),
    /// The problem has this solution: a natural number for each unknown of
    /// the integer sort, a rational for each of the rational sort.
    Holds(Vec<Rational>),
    /// The search spent its budget.
    Stopped,
}

/// A split whose second branch is still to take.
struct Open {
    /// The bounds as they stood before the split.
    mark: usize,
    /// The facts derived on the path before the split.
    derived: usize,
    /// The fact the second branch begins with, and whether it is
    /// strict.
    second: (Form, bool),
}

/// What the search does next where the bounds hold.
enum Next {
    /// A split or a use was made.
    Made,
    /// A fact derived met a bound it conflicts with.
    Conflict(Vec<(Reason, Rational)>),
    /// These values break nothing: they are a counterexample.
    Found(Vec<Rational>),
    /// The search spent its budget.
    Stopped,
}

/// Whole values of the unknowns that meet the facts in force, or the
/// split that comes first.
enum Whole {
    Values(Vec<Rational>),
    Split(Form, Integer),
    Stopped,
}

/// Searches a problem, with at most `budget` operations of the simplex
/// (`simplex.rs`, `Tableau::operations`), and takes from `budget` those
/// it made: whoever asks several searches
/// of one question gives each what the others left.
/// Where the values found give a product another value than that of its
/// factors, the facts of products are stated once and the problem is
/// searched again (`products.rs`).
pub fn decide(problem: &Problem, budget: &mut u64) -> Answer {
    let (answer, made) = searched(problem, *budget, &[]);
    *budget = budget.saturating_sub(made);
    match answer {
        Answer::Holds(values) if crate::products::broken(problem, &values) => {
            let Some(with) = crate::products::stated(problem) else {
                return Answer::Holds(values);
            };
            let (again, made) = searched(&with.problem, *budget, &with.guards);
            *budget = budget.saturating_sub(made);
            match again {
                Answer::Refuted(certificate) => {
                    Answer::Refuted(cut(problem, with.certificate(problem, certificate)))
                }
                Answer::Holds(mut more) => {
                    more.truncate(problem.unknowns as usize);
                    Answer::Holds(more)
                }
                Answer::Stopped => Answer::Stopped,
            }
        }
        answer => answer,
    }
}

/// Searches a problem as it is. The guarded facts from
/// `problem.guarded.len() - guards.len()` on are products of a guard and a
/// divisor (`products.rs`), each with the unknown of its divisor: one is
/// used by multiplying the fact in hand for its guard. With the answer,
/// the operations made.
fn searched(problem: &Problem, budget: u64, guards: &[u32]) -> (Answer, u64) {
    let mut search = Search {
        guards,
        problem,
        tableau: Tableau::new(problem.unknowns, &problem.rational),
        derived: Vec::new(),
        steps: Vec::new(),
        open: Vec::new(),
        budget,
        spent: 0,
    };
    let answer = run(&mut search, budget);
    (answer, search.tableau.operations + search.spent)
}

/// The search from the facts of its problem asserted to its answer.
fn run(search: &mut Search<'_>, budget: u64) -> Answer {
    let problem = search.problem;
    let mut pending = None;
    for (index, fact) in problem.facts.iter().enumerate() {
        pending = search.tableau.assert(
            fact,
            FactRef::Problem(index as u32),
            problem.of_rationals(fact),
            problem.is_strict(index),
        );
        if pending.is_some() {
            break;
        }
    }
    loop {
        let conflict = match pending.take() {
            Some(conflict) => conflict,
            None => match search.tableau.check(budget.saturating_sub(search.spent)) {
                Checked::Stopped => return Answer::Stopped,
                Checked::Conflict(conflict) => conflict,
                Checked::Holds => match search.next() {
                    Next::Made => continue,
                    Next::Conflict(conflict) => conflict,
                    Next::Stopped => return Answer::Stopped,
                    Next::Found(values) => return Answer::Holds(values),
                },
            },
        };
        search.end(&conflict);
        // The second branch of the innermost split still open.
        let Some(open) = search.open.pop() else {
            return Answer::Refuted(cut(
                problem,
                Certificate {
                    steps: std::mem::take(&mut search.steps),
                },
            ));
        };
        search.tableau.back_to(open.mark);
        search.derived.truncate(open.derived);
        pending = search.derive(open.second);
    }
}

struct Search<'p> {
    problem: &'p Problem,
    /// The divisor of each product of a guard, the last guarded facts.
    guards: &'p [u32],
    tableau: Tableau,
    /// The facts derived on the path, as the certificate numbers them.
    derived: Vec<Form>,
    steps: Vec<Step>,
    open: Vec<Open>,
    /// The operations the search may make, and those the cone of
    /// `bounded.rs` made.
    budget: u64,
    spent: u64,
}

impl Search<'_> {
    /// The next split or use where the bounds hold, made.
    fn next(&mut self) -> Next {
        let values = match self.whole_values() {
            Whole::Values(values) => values,
            Whole::Split(form, at) => return self.split(form, at),
            Whole::Stopped => return Next::Stopped,
        };
        for (index, difference) in self.problem.differences.iter().enumerate() {
            if difference.value_at(&values).is_zero() {
                self.steps.push(Step::Differ {
                    difference: index as u32,
                });
                // A whole difference that is not zero is one away from it;
                // a rational one above or below it, strictly.
                if self.problem.of_rationals(difference) {
                    return self.branch((difference.clone(), true), (difference.negated(), true));
                }
                let minus_one = Form::constant(Integer::from(-1));
                let first = difference.plus(&minus_one);
                let second = difference.negated().plus(&minus_one);
                return self.branch((first, false), (second, false));
            }
        }
        for (index, guarded) in self.problem.guarded.iter().enumerate() {
            let guards_hold = guarded
                .guards
                .iter()
                .all(|guard| !guard.value_at(&values).is_negative());
            let terms_hold = guarded
                .terms
                .iter()
                .all(|term| !term.value_at(&values).is_negative());
            if !guards_hold || terms_hold {
                continue;
            }
            let mut given = Vec::with_capacity(guarded.guards.len());
            for guard in &guarded.guards {
                match self.fact_at_least(guard) {
                    Some(fact) => given.push(fact),
                    None => {
                        // The guard fails, or holds: `-c - 1 - t >= 0` or
                        // `t + c >= 0`, which is the guard.
                        let terms = Form {
                            constant: Integer::ZERO,
                            terms: guard.terms.clone(),
                        };
                        let at = guard.constant.negated().minus(&Integer::ONE);
                        return self.split(terms, at);
                    }
                }
            }
            let products_from = self.problem.guarded.len() - self.guards.len();
            if let (Some(&divisor), [fact], [term]) = (
                index
                    .checked_sub(products_from)
                    .and_then(|at| self.guards.get(at)),
                given.as_slice(),
                guarded.terms.as_slice(),
            ) {
                return self.guard_times(*fact, &guarded.guards[0], divisor, term);
            }
            self.steps.push(Step::Use {
                guarded: index as u32,
                guards: given,
            });
            let first = self.derived.len();
            self.derived.extend(guarded.terms.iter().cloned());
            for (offset, term) in guarded.terms.iter().enumerate() {
                let reason = FactRef::Derived((first + offset) as u32);
                if let Some(conflict) = self.tableau.assert(term, reason, false, false) {
                    return Next::Conflict(conflict);
                }
            }
            return Next::Made;
        }
        Next::Found(values)
    }

    /// The values of the unknowns where they are whole. Where one is
    /// not, a split on it where the facts bound it above, and otherwise
    /// what the reduction to the bounded directions gives
    /// (`bounded.rs`): a split there, or a whole point of the facts.
    fn whole_values(&mut self) -> Whole {
        let unknowns = self.problem.unknowns;
        let mut whole = true;
        for unknown in 0..unknowns {
            let value = self.tableau.value(unknown);
            if value.is_whole() || self.problem.is_rational(unknown) {
                continue;
            }
            whole = false;
            if self.tableau.bounded_above(unknown) {
                return Whole::Split(Form::unknown(unknown), value.floor());
            }
        }
        // The values at an infinitesimal small enough for every bound;
        // those of the integer sort have no infinitesimal part.
        let concrete = self.tableau.concrete();
        if whole {
            return Whole::Values(concrete);
        }
        let point: Vec<Rational> = (0..unknowns)
            .map(|unknown| self.tableau.value(unknown).clone())
            .collect();
        // The facts of the integer sort alone: the rational sort shares
        // no unknown with them.
        let bounds: Vec<_> = self
            .tableau
            .bounds()
            .into_iter()
            .filter(|bounded| {
                !bounded
                    .form
                    .first()
                    .is_some_and(|(unknown, _)| self.problem.is_rational(*unknown))
            })
            .collect();
        let budget = self.budget.saturating_sub(self.tableau.operations);
        match reduced(
            unknowns,
            &self.problem.rational,
            &bounds,
            &point,
            budget,
            &mut self.spent,
        ) {
            Reduced::Split(form, at) => Whole::Split(form, at),
            Reduced::Point(values) => Whole::Values(
                values
                    .into_iter()
                    .enumerate()
                    .map(
                        |(unknown, value)| match self.problem.is_rational(unknown as u32) {
                            true => concrete[unknown].clone(),
                            false => Rational::whole(value),
                        },
                    )
                    .collect(),
            ),
            Reduced::Stopped => Whole::Stopped,
        }
    }

    /// The product of a guard and a divisor, where the guard holds: the
    /// fact in hand for the guard times the divisor, and the divisor times
    /// what the guard's constant is above the fact's, which sum to the
    /// guard times the divisor, `term`.
    fn guard_times(&mut self, fact: FactRef, guard: &Form, divisor: u32, term: &Form) -> Next {
        let below = guard.constant.minus(&self.constant_of(fact));
        self.steps.push(Step::Multiply {
            left: fact,
            right: FactRef::NonNegative(divisor),
        });
        let multiplied = term.plus(&Form::unknown(divisor).times(&below.negated()));
        self.derived.push(multiplied);
        if below.is_positive() {
            let at = FactRef::Derived(self.derived.len() as u32 - 1);
            self.steps.push(Step::Add {
                parts: vec![(at, Integer::ONE), (FactRef::NonNegative(divisor), below)],
            });
            self.derived.push(term.clone());
        }
        let reason = FactRef::Derived(self.derived.len() as u32 - 1);
        match self.tableau.assert(term, reason, false, false) {
            Some(conflict) => Next::Conflict(conflict),
            None => Next::Made,
        }
    }

    /// The constant of a fact in hand.
    fn constant_of(&self, fact: FactRef) -> Integer {
        match fact {
            FactRef::Problem(index) => self.problem.facts[index as usize].constant.clone(),
            FactRef::Derived(index) => self.derived[index as usize].constant.clone(),
            FactRef::NonNegative(_) => Integer::ZERO,
        }
    }

    /// A fact in hand with the terms of a guard and a constant at most
    /// its own.
    fn fact_at_least(&self, guard: &Form) -> Option<FactRef> {
        let at_least = |fact: &Form| fact.terms == guard.terms && fact.constant <= guard.constant;
        if let [(unknown, coefficient)] = guard.terms.as_slice()
            && *coefficient == Integer::ONE
            && !guard.constant.is_negative()
        {
            return Some(FactRef::NonNegative(*unknown));
        }
        if let Some(index) = self.derived.iter().rposition(at_least) {
            return Some(FactRef::Derived(index as u32));
        }
        let index = self.problem.facts.iter().position(at_least)?;
        Some(FactRef::Problem(index as u32))
    }

    /// Splits on `form <= at` and `form >= at + 1`.
    fn split(&mut self, form: Form, at: Integer) -> Next {
        let first = Form::constant(at.clone()).plus(&form.negated());
        let second = form.plus(&Form::constant(at.plus(&Integer::ONE).negated()));
        self.steps.push(Step::Split { form, at });
        self.branch((first, false), (second, false))
    }

    /// Opens two branches, and enters the first: each a fact derived,
    /// strict or not.
    fn branch(&mut self, first: (Form, bool), second: (Form, bool)) -> Next {
        self.open.push(Open {
            mark: self.tableau.mark(),
            derived: self.derived.len(),
            second,
        });
        match self.derive(first) {
            Some(conflict) => Next::Conflict(conflict),
            None => Next::Made,
        }
    }

    /// A fact derived on the path, and whether it is strict, asserted.
    fn derive(&mut self, (fact, strict): (Form, bool)) -> Option<Vec<(Reason, Rational)>> {
        let reason = FactRef::Derived(self.derived.len() as u32);
        let rational = self.problem.of_rationals(&fact);
        let conflict = self.tableau.assert(&fact, reason, rational, strict);
        self.derived.push(fact);
        conflict
    }

    /// Ends a branch at the sum of the facts of a conflict.
    fn end(&mut self, conflict: &[(Reason, Rational)]) {
        // A fact of the rational sort bounded its variable divided
        // exactly: its multiplier is divided in place of the fact.
        let conflict: Vec<(Reason, Rational)> = conflict
            .iter()
            .map(
                |(reason, multiplier)| match (&reason.divided_by, reason.rational) {
                    (Some(by), true) => (
                        Reason {
                            divided_by: None,
                            ..reason.clone()
                        },
                        multiplier.divided(&Rational::whole(by.clone())),
                    ),
                    _ => (reason.clone(), multiplier.clone()),
                },
            )
            .collect();
        let conflict = conflict.as_slice();
        // Each multiplier made whole by the least common multiple of the
        // denominators.
        let mut scale = Integer::ONE;
        for (_, multiplier) in conflict {
            let denominator = multiplier.denominator();
            let common = scale.gcd(denominator);
            scale = scale.times(&denominator.floor_divided(&common).0);
        }
        let mut parts = Vec::with_capacity(conflict.len());
        for (reason, multiplier) in conflict {
            let whole = multiplier
                .numerator()
                .times(&scale.floor_divided(multiplier.denominator()).0);
            let fact = match &reason.divided_by {
                None => reason.fact,
                Some(by) => {
                    self.steps.push(Step::Divide {
                        fact: reason.fact,
                        by: by.clone(),
                    });
                    self.derived.push(Form::default());
                    FactRef::Derived(self.derived.len() as u32 - 1)
                }
            };
            parts.push((fact, whole));
        }
        if let [(fact, _)] = parts.as_slice() {
            self.steps.push(Step::End { fact: *fact });
            return;
        }
        self.steps.push(Step::Add { parts });
        self.derived.push(Form::default());
        self.steps.push(Step::End {
            fact: FactRef::Derived(self.derived.len() as u32 - 1),
        });
    }
}

/// The certificate with the steps no end reads taken out, the facts
/// renumbered: a sum, a division or a use none of whose facts is read
/// (a product of facts stays, since it numbers the products it brings),
/// and a split whose branch does not read the fact it begins with, which
/// is then that branch alone. A step dropped may leave others unread, so
/// it is cut again until nothing changes. Each pass is a loop over the
/// steps with a stack of the branches still to read. O(the steps times
/// the passes).
#[must_use]
pub fn cut(problem: &Problem, certificate: Certificate) -> Certificate {
    let mut steps = certificate.steps;
    loop {
        let before = steps.len();
        steps = cut_once(problem, steps);
        if steps.len() == before {
            return Certificate { steps };
        }
    }
}

/// How many facts a step derives on the path it stands on.
fn derives(problem: &Problem, step: &Step) -> usize {
    match step {
        Step::Add { .. } | Step::Divide { .. } | Step::Multiply { .. } => 1,
        Step::Use { guarded, .. } => problem
            .guarded
            .get(*guarded as usize)
            .map_or(0, |guarded| guarded.terms.len()),
        Step::Split { .. } | Step::Differ { .. } | Step::End { .. } | Step::Product { .. } => 0,
    }
}

/// The facts a step names.
fn names(step: &Step) -> Vec<FactRef> {
    match step {
        Step::Add { parts } => parts.iter().map(|(fact, _)| *fact).collect(),
        Step::Divide { fact, .. } | Step::End { fact } => vec![*fact],
        Step::Use { guards, .. } => guards.clone(),
        Step::Multiply { left, right } => vec![*left, *right],
        Step::Split { .. } | Step::Differ { .. } | Step::Product { .. } => Vec::new(),
    }
}

/// Where the subtree that begins at each step ends.
fn ends(steps: &[Step]) -> Vec<usize> {
    let mut end = vec![steps.len(); steps.len() + 1];
    for at in (0..steps.len()).rev() {
        end[at] = match steps[at] {
            Step::End { .. } => at + 1,
            Step::Split { .. } | Step::Differ { .. } => {
                let first = end.get(at + 1).copied().unwrap_or(steps.len());
                end.get(first).copied().unwrap_or(steps.len())
            }
            _ => end.get(at + 1).copied().unwrap_or(steps.len()),
        };
    }
    end
}

/// Whether each step is read: for a step that derives, whether a step
/// names one of its facts; for a split, whether each branch names the
/// fact it begins with.
fn read(problem: &Problem, steps: &[Step]) -> (Vec<bool>, Vec<[bool; 2]>) {
    let mut derived_read = vec![false; steps.len()];
    let mut branch_read = vec![[false; 2]; steps.len()];
    // What made each fact on the path: a step, and for a split the
    // branch.
    let mut path: Vec<(usize, Option<usize>)> = Vec::new();
    let mut waiting: Vec<(usize, usize)> = Vec::new();
    for (at, step) in steps.iter().enumerate() {
        for fact in names(step) {
            if let FactRef::Derived(index) = fact
                && let Some(&(maker, branch)) = path.get(index as usize)
            {
                match branch {
                    Some(branch) => branch_read[maker][branch] = true,
                    None => derived_read[maker] = true,
                }
            }
        }
        match step {
            Step::Split { .. } | Step::Differ { .. } => {
                waiting.push((path.len(), at));
                path.push((at, Some(0)));
            }
            Step::End { .. } => {
                if let Some((length, split)) = waiting.pop() {
                    path.truncate(length);
                    path.push((split, Some(1)));
                }
            }
            _ => {
                for _ in 0..derives(problem, step) {
                    path.push((at, None));
                }
            }
        }
        // A product of facts stays, read or not: the new unknowns of
        // those after it are numbered in the order the products are met.
        if matches!(step, Step::Multiply { .. } | Step::Product { .. }) {
            derived_read[at] = true;
        }
    }
    (derived_read, branch_read)
}

fn cut_once(problem: &Problem, steps: Vec<Step>) -> Vec<Step> {
    let (derived_read, branch_read) = read(problem, &steps);
    let end = ends(&steps);
    let mut kept = Vec::with_capacity(steps.len());
    // The new number of each fact on the path, none for one dropped.
    let mut renamed: Vec<Option<u32>> = Vec::new();
    let mut count = 0u32;
    // The second branches still to read: where each begins, and the
    // path and the count before its split.
    let mut waiting: Vec<(usize, usize, u32)> = Vec::new();
    let mut at = 0;
    let rename = |fact: FactRef, renamed: &[Option<u32>]| match fact {
        FactRef::Derived(index) => renamed
            .get(index as usize)
            .copied()
            .flatten()
            .map_or(fact, FactRef::Derived),
        other => other,
    };
    while at < steps.len() {
        let step = &steps[at];
        match step {
            Step::Split { .. } | Step::Differ { .. } => {
                let [first, second] = branch_read[at];
                let second_at = end[at + 1];
                if !first {
                    // The first branch refutes what is above it alone.
                    renamed.push(None);
                    at += 1;
                } else if !second {
                    renamed.push(None);
                    at = second_at;
                } else {
                    kept.push(step.clone());
                    waiting.push((second_at, renamed.len(), count));
                    renamed.push(Some(count));
                    count += 1;
                    at += 1;
                }
                continue;
            }
            Step::End { fact } => {
                kept.push(Step::End {
                    fact: rename(*fact, &renamed),
                });
                match waiting.pop() {
                    Some((second_at, length, before)) => {
                        renamed.truncate(length);
                        count = before;
                        renamed.push(Some(count));
                        count += 1;
                        at = second_at;
                    }
                    None => break,
                }
                continue;
            }
            _ => {}
        }
        let made = derives(problem, step);
        if derived_read[at] {
            kept.push(match step {
                Step::Add { parts } => Step::Add {
                    parts: parts
                        .iter()
                        .map(|(fact, multiplier)| (rename(*fact, &renamed), multiplier.clone()))
                        .collect(),
                },
                Step::Divide { fact, by } => Step::Divide {
                    fact: rename(*fact, &renamed),
                    by: by.clone(),
                },
                Step::Use { guarded, guards } => Step::Use {
                    guarded: *guarded,
                    guards: guards.iter().map(|fact| rename(*fact, &renamed)).collect(),
                },
                Step::Multiply { left, right } => Step::Multiply {
                    left: rename(*left, &renamed),
                    right: rename(*right, &renamed),
                },
                other => other.clone(),
            });
            for _ in 0..made {
                renamed.push(Some(count));
                count += 1;
            }
        } else {
            renamed.extend(std::iter::repeat_n(None, made));
        }
        at += 1;
    }
    kept
}
