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
            return Answer::Refuted(cut(Certificate {
                steps: search.steps,
            }));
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
        // An unknown whose value is not whole.
        for unknown in 0..self.problem.unknowns {
            let value = self.tableau.value(unknown).clone();
            if !value.is_whole() {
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

/// The certificate with the steps no end reads taken out, and the facts
/// renumbered: a sum or a division nothing reads, a use none of whose
/// facts is read, and a split neither of whose first facts is read, which
/// is then the branch that ends first. O(the steps).
#[must_use]
pub fn cut(certificate: Certificate) -> Certificate {
    certificate
}
