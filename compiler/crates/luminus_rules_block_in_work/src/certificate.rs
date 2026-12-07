//! The check of a certificate of decided arithmetic: the trusted part of
//! a decided hole (`language/proofs.md`, Decided arithmetic, The
//! certificate; `luminus_terms`, `arithmetic.rs`, gives the steps).
//!
//! It searches nothing: each step derives a fact from facts it names by
//! adding and multiplying integers, and each branch must end at a fact
//! with no unknown below zero, or at zero where it is strict: a sum is
//! strict where a strict fact is in it with a multiplier above zero (the
//! check of Rocq's `check_inconsistent`, `RingMicromega.v`). An unknown of
//! the rational sort is of either sign: it has no fact of its own, and a
//! difference of rationals that is not zero is above or below it,
//! strictly. Why each step is sound, at natural values
//! of the unknowns:
//!
//! - `Add`: a sum of facts at least zero, each times a multiplier above
//!   zero, is at least zero.
//! - `Divide`: where `t = by·s + c` with `s` whole, `t >= 0` gives
//!   `s >= -c/by`, so `s + floor(c/by) >= 0` (Chvátal–Gomory). It, and
//!   `Split`, stand only on facts of the integer sort, whose values are
//!   whole.
//! - `Split`: a whole `form` is at most `at` or at least `at + 1`.
//! - `Use`: a fact with the coefficients of a guard and a constant at
//!   most the guard's says the guard is at least zero.
//! - `Differ`: a whole `t` that is not zero is at least one or at most
//!   minus one.
//! - `Product`: names the unknown of a product of unknowns, which any
//!   natural values give the product they stand for.
//! - `Multiply`: a product of two numbers at least zero is at least zero.
//!   Its terms are multiplied out over the factors of each product, and
//!   each product of two unknowns or more is the unknown the problem
//!   says stands for it, or a new one: any natural values of the
//!   unknowns of the problem give each new unknown the product it stands
//!   for, at least zero, and leave every fact as it was.
//!
//! The tree is read in one loop over its steps in preorder, with a stack
//! of the second branches still to read, so its depth costs heap and no
//! frame of the thread.
//!
//! **Every step is read.** Each fact derived carries the step that
//! derived it, and each step notes the steps whose facts it reads and the
//! statements of the problem it names. An `End` is read, since it closes
//! a branch, and so is every step a read step reads: a `Split` or a
//! `Differ` where a step read of each branch reads the fact the branch
//! begins with (else that branch refutes what is above it alone), and a
//! `Product` where a step read names the unknown it numbered, by
//! `NonNegative`, in the form of a `Split` or in a product multiplied
//! out. Only a `Product` numbers a product the problem has not, so a
//! number is stated in one place. A step that is not read derives what
//! no refutation uses, and the certificate is refused (`Unread`): what it
//! names of the problem is what the refutation stands on. This is the
//! backward check of DRAT-trim (Wetzler, Heule and Hunt, SAT 2014), which
//! marks the lemmas the empty clause depends on, and the walk over the
//! hints of lrat-trim (Biere), each a pruning there and a rule here,
//! since a term holds no part its rule does not read. Which steps are
//! read is one pass from the last step to the first, since a step reads
//! only steps before it (`reach`); the searcher cuts by it.
//!
//! Time: O(the words of the certificate times the terms of the facts it
//! adds), and a product O(the terms of one times those of the other,
//! times their factors), each operation on integers costing its words;
//! the reach is O(the facts the steps name). Space: the facts derived on
//! the path, one entry for each branch still to read, and the steps each
//! step reads.

use luminus_structures::{Integer, Map};
use luminus_terms::arithmetic::{Certificate, FactRef, Form, Problem, Products, Step};

/// Why a certificate does not refute its problem.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unrefuted {
    /// A step names a fact that is not there.
    NoSuchFact,
    /// A multiplier of a sum, or a divisor, that is not above zero, or a
    /// divisor that leaves a coefficient whole.
    WrongFactor,
    /// A `Use` whose facts are not its guards.
    NotTheGuards,
    /// An `End` at a fact that holds.
    Holds,
    /// The steps end before every branch has, or go on after.
    Unended,
    /// A step derives what no step read reads.
    Unread,
}

/// What a certificate that refutes its problem names of it: the facts,
/// differences and guarded facts its steps read, each once, in order.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Read {
    pub facts: Vec<u32>,
    pub differences: Vec<u32>,
    pub guarded: Vec<u32>,
}

/// Which steps of a certificate are read, and for a `Split` or a
/// `Differ` whether each branch reads the fact it begins with.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Reach {
    read: Read,
    pub steps: Vec<bool>,
    pub branches: Vec<[bool; 2]>,
}

/// Where a fact on the path was derived: the step, and for a `Split` or
/// a `Differ` the branch it begins.
type Origin = (usize, Option<usize>);

/// A fact derived on the path: its form, whether it is strict, and where
/// it was derived.
type Derived = (Form, bool, Origin);

/// Whether a certificate refutes a problem, and what its steps read of
/// it.
///
/// # Errors
///
/// The first step that does not stand, as an `Unrefuted`, and `Unread`
/// where a step is not read.
pub fn refutes(problem: &Problem, certificate: &Certificate) -> Result<Read, Unrefuted> {
    let reach = reach(problem, certificate)?;
    if reach.steps.iter().all(|&read| read) {
        Ok(reach.read)
    } else {
        Err(Unrefuted::Unread)
    }
}

/// Whether each step of a certificate stands, and which are read: what a
/// searcher cuts its certificate by (`luminus_decision_procedures`, `cut`). What it
/// reads of the problem is what the steps read name, read or not.
///
/// # Errors
///
/// The first step that does not stand, as an `Unrefuted`.
pub fn reach(problem: &Problem, certificate: &Certificate) -> Result<Reach, Unrefuted> {
    let mut products = Products::of(problem).ok_or(Unrefuted::NoSuchFact)?;
    let mut derived: Vec<Derived> = Vec::new();
    // Each branch still to read: the facts derived above it, and the one
    // it begins with.
    let mut waiting: Vec<(usize, Derived)> = Vec::new();
    // For each step, the steps it reads; the step that numbered each
    // unknown a `Product` numbered.
    let mut reads: Vec<Vec<Origin>> = Vec::with_capacity(certificate.steps.len());
    let mut numbered: Map<u32, usize> = Map::default();
    let mut read = Read::default();
    let mut open = true;
    for (at, step) in certificate.steps.iter().enumerate() {
        if !open {
            return Err(Unrefuted::Unended);
        }
        let mut reading = Reading {
            problem,
            products: &products,
            derived: &derived,
            numbered: &numbered,
            steps: Vec::new(),
            read: &mut read,
        };
        match step {
            Step::Add { parts } => {
                let mut sum = Form::default();
                let mut strict = false;
                for (fact, multiplier) in parts {
                    if !multiplier.is_positive() {
                        return Err(Unrefuted::WrongFactor);
                    }
                    let (form, of_strict) = reading.fact(*fact)?;
                    sum = sum.plus(&form.times(multiplier));
                    strict |= of_strict;
                }
                reads.push(reading.steps);
                derived.push((sum, strict, (at, None)));
            }
            Step::Divide { fact, by } => {
                if !by.is_positive() {
                    return Err(Unrefuted::WrongFactor);
                }
                let (fact, strict) = reading.fact(*fact)?;
                // Rounding holds of whole values alone.
                if strict || names_rationals(problem, &products, &fact) {
                    return Err(Unrefuted::WrongFactor);
                }
                let mut terms = Vec::with_capacity(fact.terms.len());
                for (unknown, coefficient) in &fact.terms {
                    let (quotient, remainder) = coefficient.floor_divided(by);
                    if !remainder.is_zero() {
                        return Err(Unrefuted::WrongFactor);
                    }
                    terms.push((*unknown, quotient));
                }
                reads.push(reading.steps);
                let form = Form {
                    constant: fact.constant.floor_divided(by).0,
                    terms,
                };
                derived.push((form, false, (at, None)));
            }
            Step::Split { form, at: bound } => {
                if names_rationals(problem, &products, form) {
                    return Err(Unrefuted::WrongFactor);
                }
                reading.unknowns(form);
                reads.push(reading.steps);
                let first = Form::constant(bound.clone()).plus(&form.negated());
                let second = form.plus(&Form::constant(bound.plus(&Integer::ONE).negated()));
                waiting.push((derived.len(), (second, false, (at, Some(1)))));
                derived.push((first, false, (at, Some(0))));
            }
            Step::Differ { difference } => {
                let index = *difference;
                let difference = problem
                    .differences
                    .get(index as usize)
                    .ok_or(Unrefuted::NoSuchFact)?;
                reading.read.differences.push(index);
                reads.push(reading.steps);
                // A whole difference that is not zero is one away from
                // it; a rational one is above or below it, strictly.
                if names_rationals(problem, &products, difference) {
                    waiting.push((derived.len(), (difference.negated(), true, (at, Some(1)))));
                    derived.push((difference.clone(), true, (at, Some(0))));
                } else {
                    let minus_one = Form::constant(Integer::from(-1));
                    waiting.push((
                        derived.len(),
                        (difference.negated().plus(&minus_one), false, (at, Some(1))),
                    ));
                    derived.push((difference.plus(&minus_one), false, (at, Some(0))));
                }
            }
            Step::Use { guarded, guards } => {
                let index = *guarded;
                let guarded = problem
                    .guarded
                    .get(index as usize)
                    .ok_or(Unrefuted::NoSuchFact)?;
                if guards.len() != guarded.guards.len() {
                    return Err(Unrefuted::NotTheGuards);
                }
                for (fact, guard) in guards.iter().zip(&guarded.guards) {
                    let (fact, _) = reading.fact(*fact)?;
                    if fact.terms != guard.terms || fact.constant > guard.constant {
                        return Err(Unrefuted::NotTheGuards);
                    }
                }
                reading.read.guarded.push(index);
                reads.push(reading.steps);
                derived.extend(
                    guarded
                        .terms
                        .iter()
                        .cloned()
                        .map(|term| (term, false, (at, None))),
                );
            }
            Step::Product { factors } => {
                let before = products.unknowns;
                let unknown = products.introduce(factors).ok_or(Unrefuted::NoSuchFact)?;
                let sorts: Vec<bool> = factors
                    .iter()
                    .map(|factor| problem.is_rational(*factor))
                    .collect();
                if sorts.windows(2).any(|pair| pair[0] != pair[1]) {
                    return Err(Unrefuted::WrongFactor);
                }
                reads.push(Vec::new());
                // A product the table numbered already is numbered by no
                // step, so this one is read by none.
                if products.unknowns > before {
                    numbered.insert(unknown, at);
                }
            }
            Step::Multiply { left, right } => {
                let (left, left_strict) = reading.fact(*left)?;
                let (right, right_strict) = reading.fact(*right)?;
                let (one, other) = (
                    names_rationals(problem, &products, &left),
                    names_rationals(problem, &products, &right),
                );
                if (!left.is_constant() && !right.is_constant()) && one != other {
                    return Err(Unrefuted::WrongFactor);
                }
                // Only a `Product` numbers a product, so a product met
                // here is one the problem or a step numbered.
                let mut steps = reading.steps;
                let product = products
                    .multiplied(&left, &right, false)
                    .ok_or(Unrefuted::NoSuchFact)?;
                steps.extend(numbered_in(&numbered, &product));
                reads.push(steps);
                derived.push((product, left_strict && right_strict, (at, None)));
            }
            Step::End { fact } => {
                let (fact, strict) = reading.fact(*fact)?;
                reads.push(reading.steps);
                let below = fact.constant.is_negative() || (strict && fact.constant.is_zero());
                if !(fact.is_constant() && below) {
                    return Err(Unrefuted::Holds);
                }
                match waiting.pop() {
                    Some((above, first)) => {
                        derived.truncate(above);
                        derived.push(first);
                    }
                    None => open = false,
                }
            }
        }
    }
    if open {
        return Err(Unrefuted::Unended);
    }
    // Each step from the last: an `End` is read, a `Split` or a `Differ`
    // where each branch reads the fact it begins with, and any other step
    // where a step read reads what it derived.
    let mut steps = vec![false; certificate.steps.len()];
    let mut branches = vec![[false; 2]; certificate.steps.len()];
    for (at, step) in certificate.steps.iter().enumerate().rev() {
        steps[at] |= match step {
            Step::End { .. } => true,
            Step::Split { .. } | Step::Differ { .. } => branches[at] == [true, true],
            Step::Add { .. }
            | Step::Divide { .. }
            | Step::Use { .. }
            | Step::Multiply { .. }
            | Step::Product { .. } => false,
        };
        if !steps[at] {
            continue;
        }
        for &(read, branch) in &reads[at] {
            match branch {
                Some(branch) => branches[read][branch] = true,
                None => steps[read] = true,
            }
        }
    }
    for names in [&mut read.facts, &mut read.differences, &mut read.guarded] {
        names.sort_unstable();
        names.dedup();
    }
    Ok(Reach {
        read,
        steps,
        branches,
    })
}

/// What one step reads: the facts it names, with the steps that derived
/// them and the statements of the problem among them.
struct Reading<'c> {
    problem: &'c Problem,
    products: &'c Products,
    derived: &'c [Derived],
    // tidy(table): no answer: the place of each fact of the certificate among those it derives
    numbered: &'c Map<u32, usize>,
    steps: Vec<Origin>,
    read: &'c mut Read,
}

impl Reading<'_> {
    /// The fact a step names, and whether it is strict. An unknown of the
    /// rational sort is of either sign, so it has no fact of its own.
    fn fact(&mut self, fact: FactRef) -> Result<(Form, bool), Unrefuted> {
        let (problem, products) = (self.problem, self.products);
        match fact {
            FactRef::Problem(index) => {
                let form = problem
                    .facts
                    .get(index as usize)
                    .ok_or(Unrefuted::NoSuchFact)?;
                self.read.facts.push(index);
                Ok((form.clone(), problem.is_strict(index as usize)))
            }
            FactRef::NonNegative(unknown) => {
                let rational = products
                    .factors_of(unknown)
                    .first()
                    .is_some_and(|factor| problem.is_rational(*factor));
                if unknown >= products.unknowns || rational {
                    return Err(Unrefuted::NoSuchFact);
                }
                self.steps
                    .extend(self.numbered.get(&unknown).map(|&step| (step, None)));
                Ok((Form::unknown(unknown), false))
            }
            FactRef::Derived(index) => {
                let (form, strict, step) = self
                    .derived
                    .get(index as usize)
                    .ok_or(Unrefuted::NoSuchFact)?;
                self.steps.push(*step);
                Ok((form.clone(), *strict))
            }
        }
    }

    /// Notes the steps that numbered the unknowns a form names.
    fn unknowns(&mut self, form: &Form) {
        self.steps.extend(numbered_in(self.numbered, form));
    }
}

/// The steps that numbered the unknowns a form names.
fn numbered_in<'f>(
    numbered: &'f Map<u32, usize>,
    form: &'f Form,
) -> impl Iterator<Item = Origin> + 'f {
    form.terms
        .iter()
        .filter_map(|(unknown, _)| numbered.get(unknown).map(|&step| (step, None)))
}

/// Whether a form names an unknown of the rational sort, a product of
/// them included.
fn names_rationals(problem: &Problem, products: &Products, form: &Form) -> bool {
    form.terms.iter().any(|(unknown, _)| {
        products
            .factors_of(*unknown)
            .first()
            .is_some_and(|factor| problem.is_rational(*factor))
    })
}
