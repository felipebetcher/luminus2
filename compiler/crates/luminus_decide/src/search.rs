//! The search that refutes a problem of decided arithmetic, or finds the
//! counterexample (`language/proofs.md`, Decided arithmetic, Outcomes).
//!
//! The facts are bounds of the simplex (`simplex.rs`). Above it, the
//! search splits as SMT solvers do (Dutertre and de Moura 2006; Lean's
//! `omega` splits the same way, lazily): where the values the simplex
//! found are not whole, on an unknown that is not (branch and bound);
//! where they are, on a difference that is zero there, or on a guard of a
//! guarded fact whose terms they break; and where they break nothing, they
//! are the counterexample. A branch whose bounds conflict ends at the sum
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
//! branches on unknowns that are not whole. `budget` bounds the pivots,
//! and passing it is `Stopped`, never an answer. Space: the tableau, the
//! facts derived on the path and the certificate.

use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Certificate, FactRef, Form, Problem, Step};

use crate::simplex::{Checked, Reason, Tableau};

/// What the search found.
#[derive(Debug)]
pub enum Answer {
    /// The problem has no solution: here is why.
    Refuted(Certificate),
    /// The problem has this solution, a natural number for each unknown.
    Holds(Vec<Integer>),
    /// The search spent its budget.
    Stopped,
}

/// A split whose second branch is still to take.
struct Open {
    /// The bounds as they stood before the split.
    mark: usize,
    /// The facts derived on the path before the split.
    derived: usize,
    /// The fact the second branch begins with.
    second: Form,
}

/// What the search does next where the bounds hold.
enum Next {
    /// A split or a use was made.
    Made,
    /// A fact derived met a bound it conflicts with.
    Conflict(Vec<(Reason, Rational)>),
    /// The values break nothing: they are a counterexample.
    Found,
    /// The branch ended where it stood, its steps written.
    Ended,
}

/// Searches a problem, with at most `budget` pivots of the simplex.
#[must_use]
pub fn decide(problem: &Problem, budget: u64) -> Answer {
    let mut search = Search {
        problem,
        tableau: Tableau::new(problem.unknowns),
        derived: Vec::new(),
        steps: Vec::new(),
        open: Vec::new(),
    };
    let mut pending = None;
    for (index, fact) in problem.facts.iter().enumerate() {
        pending = search.tableau.assert(fact, FactRef::Problem(index as u32));
        if pending.is_some() {
            break;
        }
    }
    loop {
        let conflict = match pending.take() {
            Some(conflict) => conflict,
            None => match search.tableau.check(budget) {
                Checked::Stopped => return Answer::Stopped,
                Checked::Conflict(conflict) => conflict,
                Checked::Holds => match search.next() {
                    Next::Made => continue,
                    Next::Conflict(conflict) => conflict,
                    Next::Ended => {
                        match search.open.pop() {
                            Some(open) => {
                                search.tableau.back_to(open.mark);
                                search.derived.truncate(open.derived);
                                pending = search.derive(open.second);
                                continue;
                            }
                            None => {
                                return Answer::Refuted(cut(
                                    problem,
                                    Certificate {
                                        steps: search.steps,
                                    },
                                ));
                            }
                        }
                    }
                    Next::Found => {
                        let values = (0..problem.unknowns)
                            .map(|unknown| search.tableau.value(unknown).floor())
                            .collect();
                        return Answer::Holds(values);
                    }
                },
            },
        };
        search.end(&conflict);
        // The second branch of the innermost split still open.
        let Some(open) = search.open.pop() else {
            return Answer::Refuted(cut(
                problem,
                Certificate {
                    steps: search.steps,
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
    tableau: Tableau,
    /// The facts derived on the path, as the certificate numbers them.
    derived: Vec<Form>,
    steps: Vec<Step>,
    open: Vec<Open>,
}

impl Search<'_> {
    /// The next split or use where the bounds hold, made.
    fn next(&mut self) -> Next {
        // An unknown whose value is not whole: the equations in hand may
        // have no whole solution at all, and otherwise it is split on.
        for unknown in 0..self.problem.unknowns {
            let value = self.tableau.value(unknown).clone();
            if !value.is_whole() {
                if self.lattice() {
                    return Next::Ended;
                }
                return self.split(Form::unknown(unknown), value.floor());
            }
        }
        let values: Vec<Integer> = (0..self.problem.unknowns)
            .map(|unknown| self.tableau.value(unknown).floor())
            .collect();
        for (index, difference) in self.problem.differences.iter().enumerate() {
            if difference.at(&values).is_zero() {
                self.steps.push(Step::Differ {
                    difference: index as u32,
                });
                let minus_one = Form::constant(Integer::from(-1));
                let first = difference.plus(&minus_one);
                let second = difference.negated().plus(&minus_one);
                return self.branch(first, second);
            }
        }
        for (index, guarded) in self.problem.guarded.iter().enumerate() {
            let guards_hold = guarded
                .guards
                .iter()
                .all(|guard| !guard.at(&values).is_negative());
            let terms_hold = guarded
                .terms
                .iter()
                .all(|term| !term.at(&values).is_negative());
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
            self.steps.push(Step::Use {
                guarded: index as u32,
                guards: given,
            });
            let first = self.derived.len();
            self.derived.extend(guarded.terms.iter().cloned());
            for (offset, term) in guarded.terms.iter().enumerate() {
                let reason = FactRef::Derived((first + offset) as u32);
                if let Some(conflict) = self.tableau.assert(term, reason) {
                    return Next::Conflict(conflict);
                }
            }
            return Next::Made;
        }
        Next::Found
    }

    /// Ends the branch where the equations in hand, the variables whose
    /// two bounds are one value, have no whole solution: an integer
    /// combination of them whose coefficients have a common divisor that
    /// does not divide its constant. It is found by reducing their rows
    /// with integer steps only, Euclid's algorithm on each column, which
    /// is the Hermite normal form (Schrijver, Theory of Linear and Integer
    /// Programming, 4.1). The combination and its negation are each a sum
    /// of the facts of the bounds, divided by the divisor, and the two
    /// add to `-1`. Branch and bound alone does not end where such
    /// equations are unbounded, as `x = 2y, x = 2z + 1`. O(the equations
    /// squared times the unknowns), each step a Euclid step.
    fn lattice(&mut self) -> bool {
        let equalities = self.tableau.equalities();
        if equalities.len() < 2 {
            return false;
        }
        let count = equalities.len();
        // Each row: a form that is zero, and the multiple of each equation
        // it is.
        let mut rows: Vec<(Form, Vec<Integer>)> = equalities
            .iter()
            .enumerate()
            .map(|(place, (terms, value, _, _))| {
                let mut multiples = vec![Integer::ZERO; count];
                multiples[place] = Integer::ONE;
                (
                    Form {
                        constant: value.negated(),
                        terms: terms.clone(),
                    },
                    multiples,
                )
            })
            .collect();
        let mut columns: Vec<u32> = rows
            .iter()
            .flat_map(|(form, _)| form.terms.iter().map(|(unknown, _)| *unknown))
            .collect();
        columns.sort_unstable();
        columns.dedup();
        let mut pivots = vec![false; count];
        let coefficient = |form: &Form, unknown: u32| {
            form.terms
                .iter()
                .find(|(of, _)| *of == unknown)
                .map_or(Integer::ZERO, |(_, coefficient)| coefficient.clone())
        };
        for unknown in columns {
            loop {
                let live: Vec<usize> = (0..count)
                    .filter(|&row| !pivots[row] && !coefficient(&rows[row].0, unknown).is_zero())
                    .collect();
                let Some(&least) = live
                    .iter()
                    .min_by(|&&one, &&other| {
                        coefficient(&rows[one].0, unknown)
                            .absolute()
                            .cmp(&coefficient(&rows[other].0, unknown).absolute())
                    })
                else {
                    break;
                };
                if live.len() == 1 {
                    pivots[least] = true;
                    break;
                }
                let by = coefficient(&rows[least].0, unknown);
                for &row in &live {
                    if row == least {
                        continue;
                    }
                    let of = coefficient(&rows[row].0, unknown);
                    // The quotient rounded towards zero.
                    let mut factor = of.absolute().floor_divided(&by.absolute()).0;
                    if of.is_negative() != by.is_negative() {
                        factor = factor.negated();
                    }
                    let (subtracted, multiples) = (
                        rows[least].0.times(&factor.negated()),
                        rows[least].1.clone(),
                    );
                    rows[row].0 = rows[row].0.plus(&subtracted);
                    for (place, multiple) in multiples.iter().enumerate() {
                        rows[row].1[place] = rows[row].1[place].minus(&multiple.times(&factor));
                    }
                }
            }
        }
        for (form, multiples) in &rows {
            let mut divisor = Integer::ZERO;
            for (_, coefficient) in &form.terms {
                divisor = divisor.gcd(coefficient);
            }
            let breaks = if divisor.is_zero() {
                !form.constant.is_zero()
            } else {
                !form.constant.floor_divided(&divisor).1.is_zero()
            };
            if !breaks {
                continue;
            }
            let (mut plus, mut minus) = (Vec::new(), Vec::new());
            for (place, multiple) in multiples.iter().enumerate() {
                let (_, _, lower, upper) = &equalities[place];
                let times = Rational::whole(multiple.absolute());
                if multiple.is_positive() {
                    plus.push((lower.clone(), times.clone()));
                    minus.push((upper.clone(), times));
                } else if multiple.is_negative() {
                    plus.push((upper.clone(), times.clone()));
                    minus.push((lower.clone(), times));
                }
            }
            let above = self.sum(&plus);
            let below = self.sum(&minus);
            if divisor.is_zero() {
                let fact = if form.constant.is_negative() { above } else { below };
                self.steps.push(Step::End { fact });
                return true;
            }
            let mut halves = Vec::with_capacity(2);
            for fact in [above, below] {
                self.steps.push(Step::Divide {
                    fact,
                    by: divisor.clone(),
                });
                self.derived.push(Form::default());
                halves.push((FactRef::Derived(self.derived.len() as u32 - 1), Integer::ONE));
            }
            self.steps.push(Step::Add { parts: halves });
            self.derived.push(Form::default());
            self.steps.push(Step::End {
                fact: FactRef::Derived(self.derived.len() as u32 - 1),
            });
            return true;
        }
        false
    }

    /// Writes a sum of the facts of some bounds, each times a whole
    /// multiplier, and names the fact it derives.
    fn sum(&mut self, parts: &[(Reason, Rational)]) -> FactRef {
        let mut written = Vec::with_capacity(parts.len());
        for (reason, multiplier) in parts {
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
            written.push((fact, multiplier.numerator().clone()));
        }
        self.steps.push(Step::Add { parts: written });
        self.derived.push(Form::default());
        FactRef::Derived(self.derived.len() as u32 - 1)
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
        self.branch(first, second)
    }

    /// Opens two branches, and enters the first.
    fn branch(&mut self, first: Form, second: Form) -> Next {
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

    /// A fact derived on the path, asserted.
    fn derive(&mut self, fact: Form) -> Option<Vec<(Reason, Rational)>> {
        let reason = FactRef::Derived(self.derived.len() as u32);
        let conflict = self.tableau.assert(&fact, reason);
        self.derived.push(fact);
        conflict
    }

    /// Ends a branch at the sum of the facts of a conflict.
    fn end(&mut self, conflict: &[(Reason, Rational)]) {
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
/// renumbered: a sum, a division or a use none of whose facts is read,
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
        Step::Add { .. } | Step::Divide { .. } => 1,
        Step::Use { guarded, .. } => problem
            .guarded
            .get(*guarded as usize)
            .map_or(0, |guarded| guarded.terms.len()),
        Step::Split { .. } | Step::Differ { .. } | Step::End { .. } => 0,
    }
}

/// The facts a step names.
fn names(step: &Step) -> Vec<FactRef> {
    match step {
        Step::Add { parts } => parts.iter().map(|(fact, _)| *fact).collect(),
        Step::Divide { fact, .. } | Step::End { fact } => vec![*fact],
        Step::Use { guards, .. } => guards.clone(),
        Step::Split { .. } | Step::Differ { .. } => Vec::new(),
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
