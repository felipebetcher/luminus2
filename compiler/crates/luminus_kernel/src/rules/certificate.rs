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
//! Time: O(the words of the certificate times the terms of the facts it
//! adds), and a product O(the terms of one times those of the other,
//! times their factors), each operation on integers costing its words. Space: the facts
//! derived on the path, and one entry for each branch still to read.

use luminus_structures::Integer;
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
}

/// Whether a certificate refutes a problem.
///
/// # Errors
///
/// The first step that does not stand, as an `Unrefuted`.
pub fn refutes(problem: &Problem, certificate: &Certificate) -> Result<(), Unrefuted> {
    let mut products = Products::of(problem).ok_or(Unrefuted::NoSuchFact)?;
    // Each fact derived on the path, and whether it is strict.
    let mut derived: Vec<(Form, bool)> = Vec::new();
    // Each branch still to read: the facts derived above it, and the one
    // it begins with.
    let mut waiting: Vec<(usize, (Form, bool))> = Vec::new();
    let mut open = true;
    for step in &certificate.steps {
        if !open {
            return Err(Unrefuted::Unended);
        }
        match step {
            Step::Add { parts } => {
                let mut sum = Form::default();
                let mut strict = false;
                for (fact, multiplier) in parts {
                    if !multiplier.is_positive() {
                        return Err(Unrefuted::WrongFactor);
                    }
                    let (form, of_strict) = fact_of(problem, &products, &derived, *fact)?;
                    sum = sum.plus(&form.times(multiplier));
                    strict |= of_strict;
                }
                derived.push((sum, strict));
            }
            Step::Divide { fact, by } => {
                if !by.is_positive() {
                    return Err(Unrefuted::WrongFactor);
                }
                let (fact, strict) = fact_of(problem, &products, &derived, *fact)?;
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
                derived.push((
                    Form {
                        constant: fact.constant.floor_divided(by).0,
                        terms,
                    },
                    false,
                ));
            }
            Step::Split { form, at } => {
                if names_rationals(problem, &products, form) {
                    return Err(Unrefuted::WrongFactor);
                }
                let first = Form::constant(at.clone()).plus(&form.negated());
                let second = form.plus(&Form::constant(at.plus(&Integer::ONE).negated()));
                waiting.push((derived.len(), (second, false)));
                derived.push((first, false));
            }
            Step::Differ { difference } => {
                let difference = problem
                    .differences
                    .get(*difference as usize)
                    .ok_or(Unrefuted::NoSuchFact)?;
                // A whole difference that is not zero is one away from
                // it; a rational one is above or below it, strictly.
                if names_rationals(problem, &products, difference) {
                    waiting.push((derived.len(), (difference.negated(), true)));
                    derived.push((difference.clone(), true));
                } else {
                    let minus_one = Form::constant(Integer::from(-1));
                    waiting.push((
                        derived.len(),
                        (difference.negated().plus(&minus_one), false),
                    ));
                    derived.push((difference.plus(&minus_one), false));
                }
            }
            Step::Use { guarded, guards } => {
                let guarded = problem
                    .guarded
                    .get(*guarded as usize)
                    .ok_or(Unrefuted::NoSuchFact)?;
                if guards.len() != guarded.guards.len() {
                    return Err(Unrefuted::NotTheGuards);
                }
                for (fact, guard) in guards.iter().zip(&guarded.guards) {
                    let (fact, _) = fact_of(problem, &products, &derived, *fact)?;
                    if fact.terms != guard.terms || fact.constant > guard.constant {
                        return Err(Unrefuted::NotTheGuards);
                    }
                }
                derived.extend(guarded.terms.iter().cloned().map(|term| (term, false)));
            }
            Step::Product { factors } => {
                products.introduce(factors).ok_or(Unrefuted::NoSuchFact)?;
                let sorts: Vec<bool> = factors
                    .iter()
                    .map(|factor| problem.is_rational(*factor))
                    .collect();
                if sorts.windows(2).any(|pair| pair[0] != pair[1]) {
                    return Err(Unrefuted::WrongFactor);
                }
            }
            Step::Multiply { left, right } => {
                let (left, left_strict) = fact_of(problem, &products, &derived, *left)?;
                let (right, right_strict) = fact_of(problem, &products, &derived, *right)?;
                let (one, other) = (
                    names_rationals(problem, &products, &left),
                    names_rationals(problem, &products, &right),
                );
                if (!left.is_constant() && !right.is_constant()) && one != other {
                    return Err(Unrefuted::WrongFactor);
                }
                derived.push((
                    products.multiplied(&left, &right),
                    left_strict && right_strict,
                ));
            }
            Step::End { fact } => {
                let (fact, strict) = fact_of(problem, &products, &derived, *fact)?;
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
    Ok(())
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

/// The fact a step names, and whether it is strict. An unknown of the
/// rational sort is of either sign, so it has no fact of its own.
fn fact_of(
    problem: &Problem,
    products: &Products,
    derived: &[(Form, bool)],
    fact: FactRef,
) -> Result<(Form, bool), Unrefuted> {
    match fact {
        FactRef::Problem(index) => problem
            .facts
            .get(index as usize)
            .map(|form| (form.clone(), problem.is_strict(index as usize))),
        FactRef::NonNegative(unknown) => (unknown < products.unknowns
            && !products
                .factors_of(unknown)
                .first()
                .is_some_and(|factor| problem.is_rational(*factor)))
        .then(|| (Form::unknown(unknown), false)),
        FactRef::Derived(index) => derived.get(index as usize).cloned(),
    }
    .ok_or(Unrefuted::NoSuchFact)
}
