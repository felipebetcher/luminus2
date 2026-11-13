//! The facts of products (`language/proofs.md`, Decided arithmetic, The
//! facts of products): where the values found give a product of unknowns
//! another value than the product of its factors, the problem is
//! searched once more with facts that each multiply two facts at least
//! zero. The set is read off the problem, not off the search:
//!
//! - each fact that names a product or one of its factors, times each
//!   factor of the product;
//! - for each product, each bound of one factor times each bound of
//!   another, a bound being a fact over one atom, of one unknown or of
//!   the two of an integer, with no product in it, or a factor at least
//!   zero.
//!
//! It is the product of pairs of hypotheses of Rocq's `nia` and Lean's
//! `nlinarith`, cut to the pairs a product joins. Each fact is a
//! `Multiply` of the certificate, at its root, so every branch reads it.
//!
//! Time: O(the products times the facts that name their factors,
//! squared), each a product of two forms. Space: those facts.

use luminus_structures::Integer;
use luminus_terms::arithmetic::{Certificate, FactRef, Form, Problem, Products, Step};

/// Whether values give a product of unknowns another value than the
/// product of its factors.
pub(crate) fn broken(problem: &Problem, values: &[Integer]) -> bool {
    problem.products.iter().any(|(unknown, factors)| {
        let mut product = Integer::ONE;
        for factor in factors {
            product = product.times(&values[*factor as usize]);
        }
        product != values[*unknown as usize]
    })
}

/// The problem with the facts of its products, and the products of facts
/// they are, in the order the certificate derives them.
pub(crate) struct Stated {
    pub(crate) problem: Problem,
    multiplied: Vec<(FactRef, FactRef)>,
}

/// The facts of the products of a problem; none where it has no product
/// or no fact to multiply.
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
    for (product, factors) in &problem.products {
        let mut distinct = factors.clone();
        distinct.dedup();
        // A fact that names the product or a factor, times each factor.
        for (index, fact) in problem.facts.iter().enumerate() {
            if names(fact, *product) || distinct.iter().any(|factor| names(fact, *factor)) {
                for factor in &distinct {
                    add(
                        (
                            FactRef::Problem(index as u32),
                            FactRef::NonNegative(*factor),
                        ),
                        &mut pairs,
                    );
                }
            }
        }
        // The bounds of each factor: the facts over one atom that name it,
        // with no product, and the factor at least zero.
        let bounds = |factor: u32| -> Vec<FactRef> {
            let mut found = vec![FactRef::NonNegative(factor)];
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
    if pairs.is_empty() {
        return None;
    }
    let mut extended = problem.clone();
    let fact_of = |fact: FactRef| match fact {
        FactRef::Problem(index) => problem.facts[index as usize].clone(),
        FactRef::NonNegative(unknown) => Form::unknown(unknown),
        FactRef::Derived(_) => Form::default(),
    };
    for (left, right) in &pairs {
        extended
            .facts
            .push(table.multiplied(&fact_of(*left), &fact_of(*right)));
    }
    for unknown in problem.unknowns..table.unknowns {
        extended.products.push((unknown, table.factors_of(unknown)));
    }
    extended.unknowns = table.unknowns;
    Some(Stated {
        problem: extended,
        multiplied: pairs,
    })
}

impl Stated {
    /// A certificate of the problem with the facts of its products, as
    /// one of the problem: those facts derived first, at the root, and
    /// each fact named renumbered.
    pub(crate) fn certificate(&self, problem: &Problem, found: Certificate) -> Certificate {
        let before = problem.facts.len() as u32;
        let made = self.multiplied.len() as u32;
        let rename = |fact: FactRef| match fact {
            FactRef::Problem(index) if index >= before => FactRef::Derived(index - before),
            FactRef::Derived(index) => FactRef::Derived(index + made),
            other => other,
        };
        let mut steps: Vec<Step> = self
            .multiplied
            .iter()
            .map(|(left, right)| Step::Multiply {
                left: *left,
                right: *right,
            })
            .collect();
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
                other @ (Step::Split { .. } | Step::Differ { .. }) => other,
            });
        }
        Certificate { steps }
    }
}
