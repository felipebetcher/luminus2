//! The check of a certificate of decided arithmetic: the trusted part of
//! a decided hole (`language/proofs.md`, Decided arithmetic, The
//! certificate; `luminus_terms`, `arithmetic.rs`, gives the steps).
//!
//! It searches nothing: each step derives a fact from facts it names by
//! adding and multiplying integers, and each branch must end at a fact
//! with no unknown below zero. Why each step is sound, at natural values
//! of the unknowns:
//!
//! - `Add`: a sum of facts at least zero, each times a multiplier above
//!   zero, is at least zero.
//! - `Divide`: where `t = by·s + c` with `s` whole, `t >= 0` gives
//!   `s >= -c/by`, so `s + floor(c/by) >= 0` (Chvátal–Gomory).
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
    let mut derived: Vec<Form> = Vec::new();
    // Each branch still to read: the facts derived above it, and the one
    // it begins with.
    let mut waiting: Vec<(usize, Form)> = Vec::new();
    let mut open = true;
    for step in &certificate.steps {
        if !open {
            return Err(Unrefuted::Unended);
        }
        match step {
            Step::Add { parts } => {
                let mut sum = Form::default();
                for (fact, multiplier) in parts {
                    if !multiplier.is_positive() {
                        return Err(Unrefuted::WrongFactor);
                    }
                    sum =
                        sum.plus(&fact_of(problem, &products, &derived, *fact)?.times(multiplier));
                }
                derived.push(sum);
            }
            Step::Divide { fact, by } => {
                if !by.is_positive() {
                    return Err(Unrefuted::WrongFactor);
                }
                let fact = fact_of(problem, &products, &derived, *fact)?;
                let mut terms = Vec::with_capacity(fact.terms.len());
                for (unknown, coefficient) in &fact.terms {
                    let (quotient, remainder) = coefficient.floor_divided(by);
                    if !remainder.is_zero() {
                        return Err(Unrefuted::WrongFactor);
                    }
                    terms.push((*unknown, quotient));
                }
                derived.push(Form {
                    constant: fact.constant.floor_divided(by).0,
                    terms,
                });
            }
            Step::Split { form, at } => {
                let first = Form::constant(at.clone()).plus(&form.negated());
                let second = form.plus(&Form::constant(at.plus(&Integer::ONE).negated()));
                waiting.push((derived.len(), second));
                derived.push(first);
            }
            Step::Differ { difference } => {
                let difference = problem
                    .differences
                    .get(*difference as usize)
                    .ok_or(Unrefuted::NoSuchFact)?;
                let minus_one = Form::constant(Integer::from(-1));
                waiting.push((derived.len(), difference.negated().plus(&minus_one)));
                derived.push(difference.plus(&minus_one));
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
                    let fact = fact_of(problem, &products, &derived, *fact)?;
                    if fact.terms != guard.terms || fact.constant > guard.constant {
                        return Err(Unrefuted::NotTheGuards);
                    }
                }
                derived.extend(guarded.terms.iter().cloned());
            }
            Step::Product { factors } => {
                products.introduce(factors).ok_or(Unrefuted::NoSuchFact)?;
            }
            Step::Multiply { left, right } => {
                let left = fact_of(problem, &products, &derived, *left)?;
                let right = fact_of(problem, &products, &derived, *right)?;
                derived.push(products.multiplied(&left, &right));
            }
            Step::End { fact } => {
                let fact = fact_of(problem, &products, &derived, *fact)?;
                if !(fact.is_constant() && fact.constant.is_negative()) {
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

/// The fact a step names.
fn fact_of(
    problem: &Problem,
    products: &Products,
    derived: &[Form],
    fact: FactRef,
) -> Result<Form, Unrefuted> {
    match fact {
        FactRef::Problem(index) => problem.facts.get(index as usize).cloned(),
        FactRef::NonNegative(unknown) => {
            (unknown < products.unknowns).then(|| Form::unknown(unknown))
        }
        FactRef::Derived(index) => derived.get(index as usize).cloned(),
    }
    .ok_or(Unrefuted::NoSuchFact)
}
