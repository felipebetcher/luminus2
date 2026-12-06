//! The facts of products (`language/proofs.md`, Decided arithmetic, The
//! facts of products): where the values found give a product of unknowns
//! another value than the product of its factors, the problem is
//! searched once more with facts that each multiply two facts at least
//! zero. The set is read off the problem, not off the search:
//!
//! - each fact that names a product or one of its factors, times each
//!   proper divisor of the product: each part of its factors but none
//!   and all, itself a product where it has two factors or more;
//! - each guard of a guarded fact that names a product or a factor, times
//!   each proper divisor: a guarded fact, where the guard holds, of the
//!   guard times the divisor, which the search uses by multiplying the
//!   fact in hand for the guard (`search.rs`, `guard_times`);
//! - for each product, each bound of one factor times each bound of
//!   another, a bound being a fact over one atom, of one unknown or of the
//!   two of an integer, with no product in it, or a factor at least zero.
//!
//! It is the product of pairs of hypotheses of Rocq's `nia` and Lean's
//! `nlinarith`, cut to what a product joins. The certificate names each
//! product these bring at its root, in one order (`Product`), then
//! derives each fact as a `Multiply`, so every branch reads it and the
//! rules number the products as the search did.
//!
//! Time: O(the products times their proper divisors times the facts and
//! guards that name their factors, and the bounds of two factors
//! multiplied), each a product of two forms. Space: those facts.

use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Certificate, FactRef, Form, Guarded, Problem, Products, Step};

/// Whether values give a product of unknowns another value than the
/// product of its factors.
pub(crate) fn broken(problem: &Problem, values: &[Rational]) -> bool {
    problem.products.iter().any(|(unknown, factors)| {
        let mut product = Rational::whole(Integer::ONE);
        for factor in factors {
            product = product.times(&values[*factor as usize]);
        }
        product != values[*unknown as usize]
    })
}

/// The problem with the facts of its products; the products of facts
/// derived at the root, in order; the products the certificate names
/// first; and, for each product of a guard the problem ends with, the
/// unknown of its divisor.
pub(crate) struct Stated {
    pub(crate) problem: Problem,
    multiplied: Vec<(FactRef, FactRef)>,
    named: Vec<Vec<u32>>,
    pub(crate) guards: Vec<u32>,
}

/// The most factors of a product whose proper divisors are taken: a
/// bound of the run, past which a product brings no divisor fact.
// tidy(constant): a bound: the factors of a product whose proper divisors are taken, two to that
// many facts; past it a product brings none, and a goal it decided is LUS3008
const DIVIDED: usize = 8;

/// The proper divisors of a product, each a factor or the unknown of a
/// product of factors, the latter numbered in `table`: each part of the
/// factors but none and all, once. O(2 to the number of factors).
fn divisors(table: &mut Products, factors: &[u32]) -> Vec<u32> {
    let count = factors.len();
    if count > DIVIDED {
        return Vec::new();
    }
    let mut found: Vec<Vec<u32>> = Vec::new();
    for mask in 1..(1u32 << count) - 1 {
        let part: Vec<u32> = (0..count)
            .filter(|at| mask & (1 << at) != 0)
            .map(|at| factors[at])
            .collect();
        if !found.contains(&part) {
            found.push(part);
        }
    }
    found
        .into_iter()
        .map(|part| match part.as_slice() {
            [one] => *one,
            _ => table.number(part),
        })
        .collect()
}

/// The facts of the products of a problem; none where it has no product
/// or nothing to multiply.
pub(crate) fn stated(problem: &Problem) -> Option<Stated> {
    let mut table = Products::of(problem)?;
    let names = |form: &Form, unknown: u32| form.terms.iter().any(|(of, _)| *of == unknown);
    let is_product = |unknown: u32| problem.products.iter().any(|(of, _)| *of == unknown);
    let mut pairs: Vec<(FactRef, FactRef)> = Vec::new();
    let add = |pair: (FactRef, FactRef), pairs: &mut Vec<(FactRef, FactRef)>| {
        if !pairs.contains(&pair) && !pairs.contains(&(pair.1, pair.0)) {
            pairs.push(pair);
        }
    };
    let mut guarded: Vec<(Form, u32)> = Vec::new();
    for (product, factors) in &problem.products {
        let joins = |form: &Form| {
            names(form, *product) || factors.iter().any(|factor| names(form, *factor))
        };
        // A rational factor may be below zero: it has no fact of its own
        // to multiply by, and only two facts are multiplied.
        let rational = factors
            .first()
            .is_some_and(|factor| problem.is_rational(*factor));
        let divisors = match rational {
            true => Vec::new(),
            false => divisors(&mut table, factors),
        };
        for (index, fact) in problem.facts.iter().enumerate() {
            if joins(fact) {
                for divisor in &divisors {
                    add(
                        (
                            FactRef::Problem(index as u32),
                            FactRef::NonNegative(*divisor),
                        ),
                        &mut pairs,
                    );
                }
            }
        }
        for of in &problem.guarded {
            for guard in &of.guards {
                if joins(guard) {
                    for divisor in &divisors {
                        if !guarded.contains(&(guard.clone(), *divisor)) {
                            guarded.push((guard.clone(), *divisor));
                        }
                    }
                }
            }
        }
        // The bounds of each factor: the facts over one atom that name it,
        // with no product, and the factor at least zero.
        let bounds = |factor: u32| -> Vec<FactRef> {
            let mut found = match rational {
                true => Vec::new(),
                false => vec![FactRef::NonNegative(factor)],
            };
            for (index, fact) in problem.facts.iter().enumerate() {
                if names(fact, factor)
                    && fact.terms.len() <= 2
                    && !fact.terms.iter().any(|(of, _)| is_product(*of))
                {
                    found.push(FactRef::Problem(index as u32));
                }
            }
            found
        };
        for (at, one) in factors.iter().enumerate() {
            for other in &factors[at + 1..] {
                for left in bounds(*one) {
                    for right in bounds(*other) {
                        add((left, right), &mut pairs);
                    }
                }
            }
        }
    }
    if pairs.is_empty() && guarded.is_empty() {
        return None;
    }
    let fact_of = |fact: FactRef| match fact {
        FactRef::Problem(index) => problem.facts[index as usize].clone(),
        FactRef::NonNegative(unknown) => Form::unknown(unknown),
        FactRef::Derived(_) => Form::default(),
    };
    // A product of two facts above zero is above zero.
    let strict = |fact: FactRef| match fact {
        FactRef::Problem(index) => problem.is_strict(index as usize),
        FactRef::NonNegative(_) | FactRef::Derived(_) => false,
    };
    let mut extended = problem.clone();
    extended.strict.resize(extended.facts.len(), false);
    for (left, right) in &pairs {
        extended
            .facts
            .push(table.multiplied(&fact_of(*left), &fact_of(*right), true)?);
        extended.strict.push(strict(*left) && strict(*right));
    }
    let mut guards = Vec::with_capacity(guarded.len());
    for (guard, divisor) in &guarded {
        let term = table.multiplied(guard, &Form::unknown(*divisor), true)?;
        extended.guarded.push(Guarded {
            guards: vec![guard.clone()],
            terms: vec![term],
        });
        guards.push(*divisor);
    }
    let mut named = Vec::new();
    for unknown in problem.unknowns..table.unknowns {
        let factors = table.factors_of(unknown);
        extended.products.push((unknown, factors.clone()));
        named.push(factors);
    }
    extended.unknowns = table.unknowns;
    Some(Stated {
        problem: extended,
        multiplied: pairs,
        named,
        guards,
    })
}

impl Stated {
    /// A certificate of the problem with the facts of its products, as
    /// one of the problem: the products it brings named first, then those
    /// facts derived at the root, and each fact named renumbered.
    pub(crate) fn certificate(&self, problem: &Problem, found: Certificate) -> Certificate {
        let before = problem.facts.len() as u32;
        let made = self.multiplied.len() as u32;
        let rename = |fact: FactRef| match fact {
            FactRef::Problem(index) if index >= before => FactRef::Derived(index - before),
            FactRef::Derived(index) => FactRef::Derived(index + made),
            other @ (FactRef::Problem(_) | FactRef::NonNegative(_)) => other,
        };
        let mut steps: Vec<Step> = self
            .named
            .iter()
            .map(|factors| Step::Product {
                factors: factors.clone(),
            })
            .collect();
        steps.extend(self.multiplied.iter().map(|(left, right)| Step::Multiply {
            left: *left,
            right: *right,
        }));
        for step in found.steps {
            steps.push(match step {
                Step::Add { parts } => Step::Add {
                    parts: parts
                        .into_iter()
                        .map(|(fact, by)| (rename(fact), by))
                        .collect(),
                },
                Step::Divide { fact, by } => Step::Divide {
                    fact: rename(fact),
                    by,
                },
                Step::Use { guarded, guards } => Step::Use {
                    guarded,
                    guards: guards.into_iter().map(rename).collect(),
                },
                Step::End { fact } => Step::End { fact: rename(fact) },
                Step::Multiply { left, right } => Step::Multiply {
                    left: rename(left),
                    right: rename(right),
                },
                other @ (Step::Split { .. } | Step::Differ { .. } | Step::Product { .. }) => other,
            });
        }
        Certificate { steps }
    }
}
