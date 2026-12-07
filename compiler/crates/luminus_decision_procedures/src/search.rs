//! The search that refutes a problem of decided arithmetic, or finds the
//! counterexample (`language/proofs.md`, Decided arithmetic, Outcomes).
//!
//! The facts are bounds of the simplex (`simplex.rs`). Above it, the
//! search splits as SMT solvers do (Dutertre and de Moura 2006; Lean's
//! `omega` splits the same way, lazily). First the atoms, at the values
//! the simplex found, as DPLL(T) decides them before the theory branches
//! on the integers: a difference that is zero there, then a guard of a
//! guarded fact whose terms they break. Then, where the values are not
//! whole, where the equalities in force cut them (`bounded.rs`,
//! `on_the_equalities`), else on a direction the facts bound whose value
//! is not (branch and bound, on the directions of `bounded.rs`, which make
//! it end). A split on a direction a split above it on the path was
//! already made on walks its range a value at a time: in its place the
//! nonbasic variables go to their bounds, so the values are a vertex
//! (`Tableau::move_to_bounds`), and the bounds that define the vertex give a
//! cut where they have no whole solution (`cuts.rs`, cuts from proofs).
//! The split is made where they give none, and a cut is made only after a
//! split, so a path has no more cuts than splits. Where the values are
//! whole, or `bounded.rs` gives a whole point, the atoms are read at
//! those; where they break nothing, they are the counterexample. A branch
//! whose bounds conflict ends at the sum of the facts of the conflict.
//! The branches are a loop over a stack, and the tableau is shared by all
//! of them: a branch takes back only the bounds it set.
//!
//! **Back to the split the conflict read** (conflict-directed
//! backjumping: Prosser, "Hybrid algorithms for the constraint
//! satisfaction problem", Computational Intelligence 1993; the
//! non-chronological backtracking of GRASP, Marques-Silva and Sakallah
//! 1999, which every SMT solver's DPLL(T) takes from SAT). Each fact
//! derived on the path keeps the splits it rests on, the fact a branch
//! begins with resting on its own split; a conflict reads the splits of
//! the facts its sum takes. Where a branch ends at a conflict that reads
//! no fact of the innermost split, the other branch of that split is not
//! taken: the same sum refutes it. So a split on a guard or a direction
//! that the conflicts below it never read costs one branch and not two,
//! and splits the values made on what the goal does not read cost what
//! they are and not their product. Where both branches ended, what the
//! two read is what the split reads; where the second read nothing of
//! its own fact, the second alone.
//!
//! The certificate is written as the search goes, in preorder: a split
//! where it is made, a cut as the sum of its facts and its division, and
//! at the end of a branch the steps that divide the facts its sum needs
//! divided, the sum and its end. A split one of whose branches alone
//! refutes what is above it is then that branch, the steps that read the
//! split's fact going with it (`unsplit`), and the steps no end reads are
//! cut (`cut`).
//!
//! Time: each node of the tree is a `check` of the simplex; the nodes are
//! at most two for each difference and guard on a path that a conflict
//! below it reads, and one for each other, times the branches on
//! directions that are not whole, finite since each is bounded, the cuts
//! of the equalities, at most one for each bound and set of equalities on
//! a path, each with one side refuted at once, and the cuts of the
//! defining bounds, at most one after each split, each costing what
//! `cuts.rs` says. A cut leaves no branch: it is one more bound. At each
//! conflict the union of the splits its facts read, O(the facts times
//! the depth). `budget` bounds the operations of the simplex, and
//! passing it is `Stopped`, never an answer. Space: the tableau, the
//! facts derived on the path with the splits each rests on, the forms
//! cut on the path, and the certificate.

use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Certificate, FactRef, Form, Problem, Step};

use crate::bounded::{Reduced, on_the_equalities, reduced};
use crate::cuts::{Cut, defining_cut};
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

/// A split on the path: where its step stands, and its second branch
/// while it is still to take.
struct Open {
    /// The bounds as they stood before the split.
    mark: usize,
    /// The facts derived on the path before the split: the fact each
    /// branch begins with is the next.
    derived: usize,
    /// The place of its step among the steps.
    step: usize,
    /// The fact the second branch begins with, and whether it is
    /// strict; none once it is taken.
    second: Option<(Form, bool)>,
    /// The splits above it whose facts the end of its first branch read,
    /// once that branch ended.
    first_read: Vec<u32>,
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
    Cut(Cut),
    /// The values moved: they are checked again.
    Again,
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
        answer @ (Answer::Refuted(_) | Answer::Holds(_) | Answer::Stopped) => answer,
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
        cuts: Vec::new(),
        derived: Vec::new(),
        reads: Vec::new(),
        unsplit: Vec::new(),
        second_alone: Vec::new(),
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
        let mut read = search.reads_of(&conflict);
        search.end(&conflict);
        // Back to the innermost split whose fact the branches below it
        // read: a split no end below it reads is not needed, and its
        // second branch is not taken (conflict-directed backjumping).
        loop {
            let depth = search.open.len().saturating_sub(1) as u32;
            let Some(mut open) = search.open.pop() else {
                let steps = std::mem::take(&mut search.steps);
                let steps = unsplit(problem, steps, &search.unsplit, &search.second_alone);
                return Answer::Refuted(cut(problem, Certificate { steps }));
            };
            let reads_it = read.binary_search(&depth).is_ok();
            match open.second.take() {
                Some(second) if reads_it => {
                    read.retain(|&split| split != depth);
                    open.first_read = std::mem::take(&mut read);
                    search.tableau.back_to(open.mark);
                    search.derived.truncate(open.derived);
                    search.reads.truncate(open.derived);
                    search.cuts.retain(|(at, _)| (*at as usize) < open.derived);
                    search.open.push(open);
                    pending = search.derive(second, vec![depth]);
                    break;
                }
                // The first branch refutes what is above the split alone:
                // the split goes, and its branch stands in its place
                // (`unsplit`).
                Some(_) => search.unsplit.push(open.step),
                // Both branches ended: what the two read, but the split;
                // where the second did not read its fact, the second
                // alone.
                None if reads_it => {
                    read.retain(|&split| split != depth);
                    read = united(&read, &open.first_read);
                }
                None => search.second_alone.push(open.step),
            }
        }
    }
}

/// The union of two sorted sets of splits.
fn united(one: &[u32], other: &[u32]) -> Vec<u32> {
    let mut all: Vec<u32> = one.iter().chain(other).copied().collect();
    all.sort_unstable();
    all.dedup();
    all
}

struct Search<'p> {
    problem: &'p Problem,
    /// The divisor of each product of a guard, the last guarded facts.
    guards: &'p [u32],
    tableau: Tableau,
    /// The fact each cut on the path derived, and its form, its gcd
    /// taken out (`cuts.rs`).
    cuts: Vec<(u32, Vec<(u32, Integer)>)>,
    /// The facts derived on the path, as the certificate numbers them.
    derived: Vec<Form>,
    /// The splits on the path whose facts each derived fact rests on,
    /// by their depth, sorted.
    reads: Vec<Vec<u32>>,
    /// The places of the splits whose second branch was not taken, and
    /// of those whose second branch did not read the fact it begins with.
    unsplit: Vec<usize>,
    second_alone: Vec<usize>,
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
        // The differences and the guarded facts first, at the values as
        // they are: a case of each is decided before the values are made
        // whole, as DPLL(T) decides the atoms before the theory branches
        // on the integers.
        // The values at an infinitesimal small enough for every bound, so
        // a strict bound is not read as met with equality.
        let concrete = self.tableau.concrete();
        if let Some(next) = self.differs(&concrete) {
            return next;
        }
        if let Some(next) = self.guarded(&concrete) {
            return next;
        }
        let values = match self.whole_values() {
            Whole::Values(values) => values,
            Whole::Split(form, at) => return self.split(form, at),
            Whole::Cut(cut) => return self.cut(cut),
            Whole::Again => return Next::Made,
            Whole::Stopped => return Next::Stopped,
        };
        if let Some(next) = self.differs(&values) {
            return next;
        }
        if let Some(next) = self.guarded(&values) {
            return next;
        }
        Next::Found(values)
    }

    /// The split on the first difference that is zero at the values;
    /// none where none is.
    fn differs(&mut self, values: &[Rational]) -> Option<Next> {
        for (index, difference) in self.problem.differences.iter().enumerate() {
            if difference.value_at(values).is_zero() {
                self.steps.push(Step::Differ {
                    difference: index as u32,
                });
                // A whole difference that is not zero is one away from it;
                // a rational one above or below it, strictly.
                if self.problem.of_rationals(difference) {
                    return Some(
                        self.branch((difference.clone(), true), (difference.negated(), true)),
                    );
                }
                let minus_one = Form::constant(Integer::from(-1));
                let first = difference.plus(&minus_one);
                let second = difference.negated().plus(&minus_one);
                return Some(self.branch((first, false), (second, false)));
            }
        }
        None
    }

    /// The use of the first guarded fact whose guards the values meet and
    /// whose terms they break, or the split on a guard of it that no fact
    /// in hand gives; none where they break none.
    fn guarded(&mut self, values: &[Rational]) -> Option<Next> {
        for (index, guarded) in self.problem.guarded.iter().enumerate() {
            let guards_hold = guarded
                .guards
                .iter()
                .all(|guard| !guard.value_at(values).is_negative());
            let terms_hold = guarded
                .terms
                .iter()
                .all(|term| !term.value_at(values).is_negative());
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
                        return Some(self.split(terms, at));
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
                return Some(self.guard_times(*fact, &guarded.guards[0], divisor, term));
            }
            let read = self.reads_of_facts(&given);
            self.steps.push(Step::Use {
                guarded: index as u32,
                guards: given,
            });
            let first = self.derived.len();
            self.derived.extend(guarded.terms.iter().cloned());
            self.reads
                .extend(std::iter::repeat_n(read, guarded.terms.len()));
            for (offset, term) in guarded.terms.iter().enumerate() {
                let reason = FactRef::Derived((first + offset) as u32);
                if let Some(conflict) = self.tableau.assert(term, reason, false, false) {
                    return Some(Next::Conflict(conflict));
                }
            }
            return Some(Next::Made);
        }
        None
    }

    /// The values of the unknowns where they are whole. Where one is
    /// not, the split the equalities in force give (`bounded.rs`,
    /// `on_the_equalities`), then a split on it where the facts bound it
    /// above, and otherwise what the reduction to the bounded directions
    /// gives (`bounded.rs`): a split there, or a whole point of the facts.
    /// The equalities come first: a split on one unknown cuts one value
    /// of its range, and the range may be 2^64 wide.
    fn whole_values(&mut self) -> Whole {
        let unknowns = self.problem.unknowns;
        let not_whole: Vec<u32> = (0..unknowns)
            .filter(|&unknown| {
                !self.problem.is_rational(unknown) && !self.tableau.value(unknown).is_whole()
            })
            .collect();
        // The values at an infinitesimal small enough for every bound;
        // those of the integer sort have no infinitesimal part.
        let concrete = self.tableau.concrete();
        if not_whole.is_empty() {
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
        if let Some((form, at)) = on_the_equalities(unknowns, &bounds, &point) {
            return Whole::Split(form, at);
        }
        let split = match not_whole
            .iter()
            .find(|&&unknown| self.tableau.bounded_above(unknown))
        {
            Some(&unknown) => (Form::unknown(unknown), point[unknown as usize].floor()),
            None => {
                let budget = self.budget.saturating_sub(self.tableau.operations);
                match reduced(
                    unknowns,
                    &self.problem.rational,
                    &bounds,
                    &point,
                    budget,
                    &mut self.spent,
                ) {
                    Reduced::Split(form, at) => (form, at),
                    Reduced::Point(values) => {
                        return Whole::Values(
                            values
                                .into_iter()
                                .enumerate()
                                .map(|(unknown, value)| {
                                    match self.problem.is_rational(unknown as u32) {
                                        true => concrete[unknown].clone(),
                                        false => Rational::whole(value),
                                    }
                                })
                                .collect(),
                        );
                    }
                    Reduced::Stopped => return Whole::Stopped,
                }
            }
        };
        // A split on a form already split on above it on the path walks
        // its range a value at a time: the defining bounds are cut in its
        // place where they give a cut (`cuts.rs`).
        if self.split_on_path(&split.0) {
            // The defining bounds of a point that is no vertex have a
            // whole solution: the nonbasic variables go to their bounds,
            // and the values are found again.
            if self.tableau.move_to_bounds() {
                return Whole::Again;
            }
            if let Some(cut) = self.defining_cut(&bounds, &point) {
                return Whole::Cut(cut);
            }
        }
        Whole::Split(split.0, split.1)
    }

    /// Whether a split on the path is on these terms.
    fn split_on_path(&self, form: &Form) -> bool {
        self.open.iter().any(|open| {
            matches!(&self.steps[open.step], Step::Split { form: above, .. } if above.terms == form.terms)
        })
    }

    /// The cut the defining bounds of the values found give (`cuts.rs`),
    /// none where the last fact derived on the path since its last split
    /// is a cut: a cut follows a split, so a path makes no more cuts than
    /// splits, and its splits are finitely many.
    fn defining_cut(&self, bounds: &[crate::simplex::Bounded], point: &[Rational]) -> Option<Cut> {
        let since = self.open.last().map_or(0, |open| open.derived);
        if self
            .cuts
            .last()
            .is_some_and(|(at, _)| *at as usize >= since)
        {
            return None;
        }
        let fresh =
            |form: &[(u32, Integer)]| self.cuts.iter().all(|(_, cut)| cut.as_slice() != form);
        defining_cut(self.problem.unknowns, bounds, point, fresh)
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
        let read = self.reads_of_facts(&[fact]);
        self.derived.push(multiplied);
        self.reads.push(read.clone());
        if below.is_positive() {
            let at = FactRef::Derived(self.derived.len() as u32 - 1);
            self.steps.push(Step::Add {
                parts: vec![(at, Integer::ONE), (FactRef::NonNegative(divisor), below)],
            });
            self.derived.push(term.clone());
            self.reads.push(read);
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

    /// A cut of the values found, derived and asserted: the fact of each
    /// defining bound, their sum, and the sum divided (`cuts.rs`). It
    /// rests on the splits its facts rest on.
    fn cut(&mut self, cut: Cut) -> Next {
        let normal = cut.normal();
        let facts: Vec<FactRef> = cut.parts.iter().map(|(reason, _)| reason.fact).collect();
        let read = self.reads_of_facts(&facts);
        let mut parts = Vec::with_capacity(cut.parts.len());
        for (reason, multiplier) in &cut.parts {
            parts.push((self.fact_of(reason, &read), multiplier.clone()));
        }
        self.steps.push(Step::Add { parts });
        self.derived.push(Form::default());
        self.reads.push(read.clone());
        let sum = FactRef::Derived(self.derived.len() as u32 - 1);
        self.steps.push(Step::Divide {
            fact: sum,
            by: cut.by,
        });
        let terms = cut
            .terms
            .iter()
            .map(|(unknown, coefficient)| (*unknown, coefficient.negated()))
            .collect();
        let fact = Form::of(cut.at, terms);
        let at = self.derived.len() as u32;
        self.cuts.push((at, normal));
        self.derived.push(fact.clone());
        self.reads.push(read);
        match self
            .tableau
            .assert(&fact, FactRef::Derived(at), false, false)
        {
            Some(conflict) => Next::Conflict(conflict),
            None => Next::Made,
        }
    }

    /// The fact a bound comes from in the certificate: the fact its reason
    /// names, divided where the bound divides it, which rests on `read`.
    fn fact_of(&mut self, reason: &Reason, read: &[u32]) -> FactRef {
        match &reason.divided_by {
            None => reason.fact,
            Some(by) => {
                self.steps.push(Step::Divide {
                    fact: reason.fact,
                    by: by.clone(),
                });
                self.derived.push(Form::default());
                self.reads.push(read.to_vec());
                FactRef::Derived(self.derived.len() as u32 - 1)
            }
        }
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
        let depth = self.open.len() as u32;
        self.open.push(Open {
            mark: self.tableau.mark(),
            derived: self.derived.len(),
            step: self.steps.len() - 1,
            second: Some(second),
            first_read: Vec::new(),
        });
        match self.derive(first, vec![depth]) {
            Some(conflict) => Next::Conflict(conflict),
            None => Next::Made,
        }
    }

    /// A fact derived on the path, and whether it is strict, asserted,
    /// with the splits it rests on.
    fn derive(
        &mut self,
        (fact, strict): (Form, bool),
        read: Vec<u32>,
    ) -> Option<Vec<(Reason, Rational)>> {
        let reason = FactRef::Derived(self.derived.len() as u32);
        let rational = self.problem.of_rationals(&fact);
        let conflict = self.tableau.assert(&fact, reason, rational, strict);
        self.derived.push(fact);
        self.reads.push(read);
        conflict
    }

    /// The splits facts rest on, sorted.
    fn reads_of_facts(&self, facts: &[FactRef]) -> Vec<u32> {
        let mut read = Vec::new();
        for fact in facts {
            if let FactRef::Derived(index) = fact
                && let Some(rests) = self.reads.get(*index as usize)
            {
                read.extend_from_slice(rests);
            }
        }
        read.sort_unstable();
        read.dedup();
        read
    }

    /// The splits the facts of a conflict rest on, sorted.
    fn reads_of(&self, conflict: &[(Reason, Rational)]) -> Vec<u32> {
        let facts: Vec<FactRef> = conflict.iter().map(|(reason, _)| reason.fact).collect();
        self.reads_of_facts(&facts)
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
            let fact = self.fact_of(reason, &[]);
            parts.push((fact, whole));
        }
        if let [(fact, _)] = parts.as_slice() {
            self.steps.push(Step::End { fact: *fact });
            return;
        }
        self.steps.push(Step::Add { parts });
        self.derived.push(Form::default());
        self.reads.push(Vec::new());
        self.steps.push(Step::End {
            fact: FactRef::Derived(self.derived.len() as u32 - 1),
        });
    }
}

/// The certificate with the steps it does not read taken out, by the
/// rules' answer of which are read (`luminus_rules`, `reach`): a step
/// that derives what no step read reads, a `Product` whose unknown no
/// step read names, and a split one of whose branches does not read the
/// fact it begins with, which is then that branch alone. The facts on
/// each path and the unknowns of the products are numbered again. A step
/// dropped may leave others unread, so it is cut again until every step
/// is read: the trim of lrat-trim (Biere), which walks the hints back
/// from the empty clause and numbers the clauses kept again. A
/// certificate that does not stand is given back as it is, for the
/// rules to refuse. Each pass is a loop over the steps with a stack of
/// the branches still to read. O(the steps times the passes).
#[must_use]
fn cut(problem: &Problem, certificate: Certificate) -> Certificate {
    let mut certificate = certificate;
    loop {
        let Ok(reach) = luminus_rules::reach(problem, &certificate) else {
            return certificate;
        };
        if reach.steps.iter().all(|&read| read) {
            return certificate;
        }
        match cut_once(problem, &certificate.steps, &reach) {
            Some(steps) => certificate = Certificate { steps },
            None => return certificate,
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

/// The steps of a search with each split one of whose branches alone
/// refutes what is above it made that branch: its first where the
/// search did not take its second (`unsplit`), its second where the
/// second did not read the fact it begins with (`second_alone`). The
/// split's fact is then no fact, and a step that reads it, which no end
/// reads, goes with what it derives. Each fact on a path is numbered
/// again. A loop over the steps with a stack of the second branches
/// still to read. O(the steps). Steps that do not stand are given back
/// as they are, for the rules to refuse.
fn unsplit(
    problem: &Problem,
    steps: Vec<Step>,
    unsplit: &[usize],
    second_alone: &[usize],
) -> Vec<Step> {
    if unsplit.is_empty() && second_alone.is_empty() {
        return steps;
    }
    // How many branches follow each split as written: one where its
    // second was not taken.
    let mut first_alone = vec![false; steps.len()];
    for &at in unsplit {
        first_alone[at] = true;
    }
    let mut last_alone = vec![false; steps.len()];
    for &at in second_alone {
        last_alone[at] = true;
    }
    // Past the end of the first branch of a split as written.
    let first_branch_end = |from: usize| -> usize {
        let mut branches = 1usize;
        let mut at = from + 1;
        while at < steps.len() {
            match steps[at] {
                Step::Split { .. } | Step::Differ { .. } if !first_alone[at] => branches += 1,
                Step::End { .. } => {
                    branches -= 1;
                    if branches == 0 {
                        return at + 1;
                    }
                }
                Step::Add { .. }
                | Step::Divide { .. }
                | Step::Split { .. }
                | Step::Use { .. }
                | Step::Differ { .. }
                | Step::Multiply { .. }
                | Step::Product { .. } => {}
            }
            at += 1;
        }
        steps.len()
    };
    let mut kept = Vec::with_capacity(steps.len());
    // The new number of each fact on the path, none for one that goes.
    let mut facts: Vec<Option<u32>> = Vec::new();
    let mut count = 0u32;
    // The second branches still to read: the path and the count before
    // their split.
    let mut waiting: Vec<(usize, u32)> = Vec::new();
    let renamed = |facts: &[Option<u32>], fact: FactRef| -> Option<FactRef> {
        Some(match fact {
            FactRef::Derived(index) => FactRef::Derived((*facts.get(index as usize)?)?),
            other @ (FactRef::Problem(_) | FactRef::NonNegative(_)) => other,
        })
    };
    let mut at = 0;
    while at < steps.len() {
        let step = &steps[at];
        match step {
            Step::Split { .. } | Step::Differ { .. } if first_alone[at] => facts.push(None),
            Step::Split { .. } | Step::Differ { .. } if last_alone[at] => {
                facts.push(None);
                at = first_branch_end(at);
                continue;
            }
            Step::Split { .. } | Step::Differ { .. } => {
                kept.push(step.clone());
                waiting.push((facts.len(), count));
                facts.push(Some(count));
                count += 1;
            }
            Step::End { fact } => {
                let Some(fact) = renamed(&facts, *fact) else {
                    return steps;
                };
                kept.push(Step::End { fact });
                if let Some((length, before)) = waiting.pop() {
                    facts.truncate(length);
                    count = before;
                    facts.push(Some(count));
                    count += 1;
                }
            }
            Step::Product { .. } => kept.push(step.clone()),
            Step::Add { .. } | Step::Divide { .. } | Step::Use { .. } | Step::Multiply { .. } => {
                let rename = |fact: &FactRef| renamed(&facts, *fact);
                let read = match step {
                    Step::Add { parts } => parts
                        .iter()
                        .map(|(fact, multiplier)| Some((rename(fact)?, multiplier.clone())))
                        .collect::<Option<_>>()
                        .map(|parts| Step::Add { parts }),
                    Step::Divide { fact, by } => rename(fact).map(|fact| Step::Divide {
                        fact,
                        by: by.clone(),
                    }),
                    Step::Use { guarded, guards } => guards
                        .iter()
                        .map(rename)
                        .collect::<Option<_>>()
                        .map(|guards| Step::Use {
                            guarded: *guarded,
                            guards,
                        }),
                    Step::Multiply { left, right } => match (rename(left), rename(right)) {
                        (Some(left), Some(right)) => Some(Step::Multiply { left, right }),
                        _ => None,
                    },
                    other @ (Step::Split { .. }
                    | Step::Differ { .. }
                    | Step::End { .. }
                    | Step::Product { .. }) => Some(other.clone()),
                };
                let made = derives(problem, step);
                match read {
                    Some(step) => {
                        kept.push(step);
                        for _ in 0..made {
                            facts.push(Some(count));
                            count += 1;
                        }
                    }
                    None => facts.extend(std::iter::repeat_n(None, made)),
                }
            }
        }
        at += 1;
    }
    kept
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
            Step::Add { .. }
            | Step::Divide { .. }
            | Step::Use { .. }
            | Step::Multiply { .. }
            | Step::Product { .. } => end.get(at + 1).copied().unwrap_or(steps.len()),
        };
    }
    end
}

/// The new numbers of the facts on the path and of the products.
struct Renamed {
    facts: Vec<Option<u32>>,
    /// The first unknown a `Product` numbers.
    first: u32,
    /// The new number of each unknown a `Product` numbered, by its old
    /// number less `first`.
    products: Vec<Option<u32>>,
}

impl Renamed {
    fn fact(&self, fact: FactRef) -> Option<FactRef> {
        Some(match fact {
            FactRef::Derived(index) => FactRef::Derived((*self.facts.get(index as usize)?)?),
            FactRef::NonNegative(unknown) => FactRef::NonNegative(self.unknown(unknown)?),
            FactRef::Problem(_) => fact,
        })
    }

    fn unknown(&self, unknown: u32) -> Option<u32> {
        match unknown.checked_sub(self.first) {
            None => Some(unknown),
            Some(index) => *self.products.get(index as usize)?,
        }
    }

    fn form(&self, form: &Form) -> Option<Form> {
        let terms = form
            .terms
            .iter()
            .map(|(unknown, coefficient)| Some((self.unknown(*unknown)?, coefficient.clone())))
            .collect::<Option<Vec<_>>>()?;
        Some(Form::of(form.constant.clone(), terms))
    }
}

/// One pass of `cut`: none where a step kept names what was dropped.
fn cut_once(problem: &Problem, steps: &[Step], reach: &luminus_rules::Reach) -> Option<Vec<Step>> {
    let end = ends(steps);
    let mut kept = Vec::with_capacity(steps.len());
    // Each `Product` numbers the next unknown, on whatever path it
    // stands, so its old number is its place among them.
    let products = steps
        .iter()
        .filter(|step| matches!(step, Step::Product { .. }))
        .count();
    let mut renamed = Renamed {
        facts: Vec::new(),
        first: problem.unknowns,
        products: vec![None; products],
    };
    let mut product_at: Vec<usize> = Vec::with_capacity(products);
    for (index, step) in steps.iter().enumerate() {
        if matches!(step, Step::Product { .. }) {
            product_at.push(index);
        }
    }
    let mut count = 0u32;
    let mut numbered = problem.unknowns;
    // The second branches still to read: where each begins, and the
    // path and the count before its split.
    let mut waiting: Vec<(usize, usize, u32)> = Vec::new();
    let mut at = 0;
    while at < steps.len() {
        let step = &steps[at];
        match step {
            Step::Split { form, at: bound } => {
                let [first, second] = reach.branches[at];
                let second_at = end[at + 1];
                if !first {
                    // The first branch refutes what is above it alone.
                    renamed.facts.push(None);
                    at += 1;
                } else if !second {
                    renamed.facts.push(None);
                    at = second_at;
                } else {
                    kept.push(Step::Split {
                        form: renamed.form(form)?,
                        at: bound.clone(),
                    });
                    waiting.push((second_at, renamed.facts.len(), count));
                    renamed.facts.push(Some(count));
                    count += 1;
                    at += 1;
                }
                continue;
            }
            Step::Differ { .. } => {
                let [first, second] = reach.branches[at];
                let second_at = end[at + 1];
                if !first {
                    renamed.facts.push(None);
                    at += 1;
                } else if !second {
                    renamed.facts.push(None);
                    at = second_at;
                } else {
                    kept.push(step.clone());
                    waiting.push((second_at, renamed.facts.len(), count));
                    renamed.facts.push(Some(count));
                    count += 1;
                    at += 1;
                }
                continue;
            }
            Step::End { fact } => {
                kept.push(Step::End {
                    fact: renamed.fact(*fact)?,
                });
                match waiting.pop() {
                    Some((second_at, length, before)) => {
                        renamed.facts.truncate(length);
                        count = before;
                        renamed.facts.push(Some(count));
                        count += 1;
                        at = second_at;
                    }
                    None => break,
                }
                continue;
            }
            Step::Product { .. } => {
                if reach.steps[at] {
                    kept.push(step.clone());
                    let old = product_at.binary_search(&at).ok()?;
                    renamed.products[old] = Some(numbered);
                    numbered += 1;
                }
                at += 1;
                continue;
            }
            Step::Add { .. } | Step::Divide { .. } | Step::Use { .. } | Step::Multiply { .. } => {}
        }
        let made = derives(problem, step);
        if reach.steps[at] {
            let rename = |fact: &FactRef| renamed.fact(*fact);
            kept.push(match step {
                Step::Add { parts } => Step::Add {
                    parts: parts
                        .iter()
                        .map(|(fact, multiplier)| Some((rename(fact)?, multiplier.clone())))
                        .collect::<Option<_>>()?,
                },
                Step::Divide { fact, by } => Step::Divide {
                    fact: rename(fact)?,
                    by: by.clone(),
                },
                Step::Use { guarded, guards } => Step::Use {
                    guarded: *guarded,
                    guards: guards.iter().map(rename).collect::<Option<_>>()?,
                },
                Step::Multiply { left, right } => Step::Multiply {
                    left: rename(left)?,
                    right: rename(right)?,
                },
                other @ (Step::Split { .. }
                | Step::Differ { .. }
                | Step::End { .. }
                | Step::Product { .. }) => other.clone(),
            });
            for _ in 0..made {
                renamed.facts.push(Some(count));
                count += 1;
            }
        } else {
            renamed.facts.extend(std::iter::repeat_n(None, made));
        }
        at += 1;
    }
    Some(kept)
}
