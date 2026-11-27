//! The problem a decided hole of arithmetic is read into, and the
//! certificate that refutes it (`language/proofs.md`, Decided arithmetic).
//!
//! **The problem.** Unknowns of the integer sort, each a natural number,
//! numbered from zero; facts `t >= 0`; differences `t != 0`; and guarded
//! facts, where every guard at least zero makes every term at least
//! zero. A term is a `Form`: a constant and a coefficient for each
//! unknown. A second sort holds the unknowns of a fraction type: an
//! unknown of the rational sort stands for a rational of either sign and
//! carries no fact of its own, where one of the integer sort carries
//! `x >= 0`. A fact names unknowns of one sort and is strict only over
//! the rationals, a difference may be of either, and a guarded fact names
//! the integer sort alone. A hypothesis that is a function from facts to
//! facts, or to `Empty`, is read as a guarded fact, or as a negation.
//! The kernel reads a goal and its hypotheses into one
//! (`luminus_kernel`, `reading.rs`), the search refutes it
//! (`luminus_decide`), and the kernel checks the refutation
//! (`luminus_kernel`, `certificate.rs`).
//!
//! **The certificate** is the language of Coq's Micromega (`ZArithProof`
//! of `ZMicromega.v`: a Farkas combination, a cut, a split) cut to the
//! integer sort. It is a tree written in preorder: a branch is a run of steps that each
//! derive a fact from facts in hand, and ends at a fact with no unknown
//! and a constant below zero, or at a step that splits into two branches,
//! which follow it one after the other. A fact is named as a fact of the
//! problem, as the `x >= 0` of an unknown, or as the n-th fact derived on
//! the path from the root, so a branch names what the steps above it
//! derived and not what its sibling did. A product of two facts brings
//! the unknowns of the products it meets that the problem has none for,
//! so the facts of products need no new term (`proofs.md`, The facts of
//! products). The steps are complete for linear integer arithmetic: sums with cuts alone are (Schrijver, "On
//! cutting planes", 1980), and the splits keep a proof small.
//!
//! The certificate is held as words in a node of a term (`to_words`),
//! read back in one loop with no nesting (`from_words`).
//!
//! Time: a form is added or scaled in O(its terms); a certificate is
//! written and read in O(its words), with no nesting. Space: O(the
//! words).

use luminus_structures::{Integer, Rational, natural};

use crate::store::{head_count, head_kind, head_word};
use luminus_structures::Map;

/// `constant + Σ coefficient·unknown`: the terms sorted by unknown, with
/// no coefficient zero, so a form has one spelling.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Form {
    pub constant: Integer,
    pub terms: Vec<(u32, Integer)>,
}

impl Form {
    /// A form with no unknown.
    #[must_use]
    pub fn constant(value: Integer) -> Self {
        Self {
            constant: value,
            terms: Vec::new(),
        }
    }

    /// One unknown.
    #[must_use]
    pub fn unknown(unknown: u32) -> Self {
        Self {
            constant: Integer::ZERO,
            terms: vec![(unknown, Integer::ONE)],
        }
    }

    /// The form of a constant and terms in any order, each unknown any
    /// number of times.
    #[must_use]
    pub fn of(constant: Integer, mut terms: Vec<(u32, Integer)>) -> Self {
        terms.sort_by_key(|(unknown, _)| *unknown);
        let mut merged: Vec<(u32, Integer)> = Vec::with_capacity(terms.len());
        for (unknown, coefficient) in terms {
            match merged.last_mut() {
                Some((last, sum)) if *last == unknown => *sum = sum.plus(&coefficient),
                _ => merged.push((unknown, coefficient)),
            }
        }
        merged.retain(|(_, coefficient)| !coefficient.is_zero());
        Self {
            constant,
            terms: merged,
        }
    }

    #[must_use]
    pub fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    /// The sum of two forms. O(the terms of both).
    #[must_use]
    pub fn plus(&self, other: &Self) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut left, mut right) = (self.terms.iter().peekable(), other.terms.iter().peekable());
        loop {
            match (left.peek(), right.peek()) {
                (Some((one, a)), Some((other, b))) if one == other => {
                    let sum = a.plus(b);
                    if !sum.is_zero() {
                        terms.push((*one, sum));
                    }
                    left.next();
                    right.next();
                }
                (Some((one, a)), Some((other, _))) if one < other => {
                    terms.push((*one, a.clone()));
                    left.next();
                }
                (_, Some((other, b))) => {
                    terms.push((*other, b.clone()));
                    right.next();
                }
                (Some((one, a)), None) => {
                    terms.push((*one, a.clone()));
                    left.next();
                }
                (None, None) => break,
            }
        }
        Self {
            constant: self.constant.plus(&other.constant),
            terms,
        }
    }

    /// The form times an integer.
    #[must_use]
    pub fn times(&self, factor: &Integer) -> Self {
        if factor.is_zero() {
            return Self::default();
        }
        Self {
            constant: self.constant.times(factor),
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, coefficient.times(factor)))
                .collect(),
        }
    }

    #[must_use]
    pub fn negated(&self) -> Self {
        self.times(&Integer::from(-1))
    }

    /// The value at values of the unknowns.
    #[must_use]
    pub fn value_at(&self, values: &[Rational]) -> Rational {
        let mut sum = Rational::whole(self.constant.clone());
        for (unknown, coefficient) in &self.terms {
            sum = sum.plus(&Rational::whole(coefficient.clone()).times(&values[*unknown as usize]));
        }
        sum
    }

    /// The value at whole values of the unknowns.
    #[must_use]
    pub fn at(&self, values: &[Integer]) -> Integer {
        let mut sum = self.constant.clone();
        for (unknown, coefficient) in &self.terms {
            sum = sum.plus(&coefficient.times(&values[*unknown as usize]));
        }
        sum
    }
}

/// Where every guard is at least zero, every term is.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Guarded {
    pub guards: Vec<Form>,
    pub terms: Vec<Form>,
}

/// What a decided hole is read into: whether its facts, differences and
/// guarded facts have a solution. The goal is among them, negated.
///
/// An unknown is of the integer sort, a natural number, or of the
/// rational sort, a rational of either sign, as `rational` says (an
/// unknown past its end is of the integer sort). A fact names unknowns of
/// one sort, and may be strict, `t > 0`, as `strict` says, only over the
/// rational sort; a guarded fact names the integer sort alone. So the
/// problem is two that share no unknown. `products` says which unknowns
/// stand for a product of others: each such unknown with its factors,
/// sorted, a factor as many times as it divides, none of them a product,
/// all of one sort.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Problem {
    pub unknowns: u32,
    pub facts: Vec<Form>,
    pub differences: Vec<Form>,
    pub guarded: Vec<Guarded>,
    pub products: Vec<(u32, Vec<u32>)>,
    pub rational: Vec<bool>,
    pub strict: Vec<bool>,
}

impl Problem {
    /// Whether an unknown is of the rational sort.
    #[must_use]
    pub fn is_rational(&self, unknown: u32) -> bool {
        self.rational
            .get(unknown as usize)
            .copied()
            .unwrap_or(false)
    }

    /// Whether a fact of the problem is strict.
    #[must_use]
    pub fn is_strict(&self, fact: usize) -> bool {
        self.strict.get(fact).copied().unwrap_or(false)
    }

    /// Whether a form names the rational sort: it names one sort, so its
    /// first unknown says.
    #[must_use]
    pub fn of_rationals(&self, form: &Form) -> bool {
        form.terms
            .first()
            .is_some_and(|(unknown, _)| self.is_rational(*unknown))
    }

    /// Whether values of the unknowns meet every fact, difference and
    /// guarded fact: each value of the integer sort whole and at least
    /// zero, a strict fact above zero.
    #[must_use]
    pub fn holds(&self, values: &[Rational]) -> bool {
        values.len() == self.unknowns as usize
            && values.iter().enumerate().all(|(unknown, value)| {
                self.is_rational(unknown as u32) || (value.is_whole() && !value.is_negative())
            })
            && self.facts.iter().enumerate().all(|(at, fact)| {
                let value = fact.value_at(values);
                let below = value.is_negative() || (self.is_strict(at) && value.is_zero());
                !below
            })
            && self
                .differences
                .iter()
                .all(|difference| !difference.value_at(values).is_zero())
            && self.guarded.iter().all(|guarded| {
                guarded
                    .guards
                    .iter()
                    .any(|guard| guard.value_at(values).is_negative())
                    || guarded
                        .terms
                        .iter()
                        .all(|term| !term.value_at(values).is_negative())
            })
    }
}

/// The products a problem names and those a certificate brings: each
/// unknown that stands for a product with its factors, and the unknown of
/// each product. The check of `Multiply` and the search that writes one
/// number a new product alike through it. O(1) for each product looked
/// up.
pub struct Products {
    factors: Map<u32, Vec<u32>>,
    unknown_of: Map<Vec<u32>, u32>,
    pub unknowns: u32,
}

impl Products {
    /// The table of the problem: each product an unknown of the problem,
    /// of two factors or more, none of them a product, stated once.
    #[must_use]
    pub fn of(problem: &Problem) -> Option<Self> {
        let mut products = Self {
            factors: Map::default(),
            unknown_of: Map::default(),
            unknowns: problem.unknowns,
        };
        for (unknown, factors) in &problem.products {
            let sorted = factors.windows(2).all(|pair| pair[0] <= pair[1]);
            let plain = factors.iter().all(|factor| {
                *factor < problem.unknowns && !problem.products.iter().any(|(of, _)| of == factor)
            });
            if *unknown >= problem.unknowns
                || factors.len() < 2
                || !sorted
                || !plain
                || products.factors.insert(*unknown, factors.clone()).is_some()
                || products
                    .unknown_of
                    .insert(factors.clone(), *unknown)
                    .is_some()
            {
                return None;
            }
        }
        Some(products)
    }

    /// The factors of an unknown: itself, or those of the product it
    /// stands for.
    #[must_use]
    pub fn factors_of(&self, unknown: u32) -> Vec<u32> {
        self.factors
            .get(&unknown)
            .cloned()
            .unwrap_or_else(|| vec![unknown])
    }

    /// Numbers a product of factors, each an unknown that is no product,
    /// two or more, sorted: none where they are not, or where the table
    /// numbers it already.
    pub fn introduce(&mut self, factors: &[u32]) -> Option<u32> {
        let sorted = factors.windows(2).all(|pair| pair[0] <= pair[1]);
        let plain = factors
            .iter()
            .all(|factor| *factor < self.unknowns && !self.factors.contains_key(factor));
        if factors.len() < 2 || !sorted || !plain || self.unknown_of.contains_key(factors) {
            return None;
        }
        Some(self.number(factors.to_vec()))
    }

    /// The unknown of a product of factors, a new one where none stands
    /// for it: what a searcher numbers, and states by `Product` steps.
    pub fn number(&mut self, factors: Vec<u32>) -> u32 {
        if let [single] = factors.as_slice() {
            return *single;
        }
        if let Some(unknown) = self.unknown_of.get(&factors) {
            return *unknown;
        }
        let unknown = self.unknowns;
        self.unknowns += 1;
        self.factors.insert(unknown, factors.clone());
        self.unknown_of.insert(factors, unknown);
        unknown
    }

    /// Two forms multiplied out, each product of unknowns the one the
    /// table numbers, or, where `numbers`, a new one: none where it
    /// numbers none and may not.
    pub fn multiplied(&mut self, left: &Form, right: &Form, numbers: bool) -> Option<Form> {
        let mut terms: Vec<(u32, Integer)> = Vec::new();
        let constant = left.constant.times(&right.constant);
        let constant_terms = |form: &Form| {
            std::iter::once((None, form.constant.clone()))
                .chain(
                    form.terms
                        .iter()
                        .map(|(unknown, of)| (Some(*unknown), of.clone())),
                )
                .collect::<Vec<_>>()
        };
        for (one, of_one) in constant_terms(left) {
            for (other, of_other) in constant_terms(right) {
                let coefficient = of_one.times(&of_other);
                if coefficient.is_zero() {
                    continue;
                }
                let mut factors = Vec::new();
                for unknown in [one, other].into_iter().flatten() {
                    factors.extend(self.factors_of(unknown));
                }
                factors.sort_unstable();
                let unknown = match factors.as_slice() {
                    [] => continue,
                    [single] => *single,
                    _ if numbers => self.number(factors),
                    _ => *self.unknown_of.get(&factors)?,
                };
                terms.push((unknown, coefficient));
            }
        }
        Some(Form::of(constant, terms))
    }
}

/// A fact a step names.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FactRef {
    /// A fact of the problem, by its place.
    Problem(u32),
    /// `x >= 0` of an unknown.
    NonNegative(u32),
    /// The n-th fact derived on the path from the root.
    Derived(u32),
}

/// One step of a certificate.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Step {
    /// Derives the sum of facts, each times a multiplier above zero.
    Add { parts: Vec<(FactRef, Integer)> },
    /// Derives a fact whose coefficients `by` divides, divided by it, its
    /// constant rounded down.
    Divide { fact: FactRef, by: Integer },
    /// Two branches: the first derives `at - form >= 0`, the second
    /// `form - at - 1 >= 0`.
    Split { form: Form, at: Integer },
    /// Derives each term of a guarded fact of the problem, given for
    /// each guard a fact with the same unknowns and coefficients and a
    /// constant at most the guard's.
    Use { guarded: u32, guards: Vec<FactRef> },
    /// Two branches on a difference `t` of the problem: the first derives
    /// `t - 1 >= 0`, the second `-t - 1 >= 0`.
    Differ { difference: u32 },
    /// Ends a branch at a fact with no unknown and a constant below zero.
    End { fact: FactRef },
    /// Derives the product of two facts, multiplied out: each product of
    /// unknowns is the unknown the problem or a `Product` before it
    /// numbers.
    Multiply { left: FactRef, right: FactRef },
    /// Numbers the unknown of a product of unknowns, none of them a
    /// product, where the problem has none for it, after those of the
    /// problem and of the `Product` steps before it: it derives no fact.
    Product { factors: Vec<u32> },
}

impl Step {
    /// How many branches follow it.
    #[must_use]
    pub fn branches(&self) -> usize {
        match self {
            Self::Split { .. } | Self::Differ { .. } => 2,
            Self::End { .. } => 0,
            Self::Add { .. }
            | Self::Divide { .. }
            | Self::Use { .. }
            | Self::Multiply { .. }
            | Self::Product { .. } => 1,
        }
    }
}

/// A refutation of a problem: its steps in preorder.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Certificate {
    pub steps: Vec<Step>,
}

/// The tags of a step in words.
const ADD: u32 = 0;
const DIVIDE: u32 = 1;
const SPLIT: u32 = 2;
const USE: u32 = 3;
const DIFFER: u32 = 4;
const END: u32 = 5;
const MULTIPLY: u32 = 6;
const PRODUCT: u32 = 7;

fn push_integer(words: &mut Vec<u32>, value: &Integer) {
    let (negative, magnitude) = value.parts();
    words.push(((magnitude.len() as u32) << 1) | u32::from(negative));
    words.extend(magnitude);
}

/// A fact in one word: its number above two bits that say what it
/// names.
fn push_fact(words: &mut Vec<u32>, fact: FactRef) {
    words.push(match fact {
        FactRef::Problem(index) => head_word(index, 0),
        FactRef::NonNegative(index) => head_word(index, 1),
        FactRef::Derived(index) => head_word(index, 2),
    });
}

fn push_form(words: &mut Vec<u32>, form: &Form) {
    push_integer(words, &form.constant);
    words.push(form.terms.len() as u32);
    for (unknown, coefficient) in &form.terms {
        words.push(*unknown);
        push_integer(words, coefficient);
    }
}

/// Reads words from the front.
struct Words<'w> {
    words: &'w [u32],
}

impl Words<'_> {
    fn word(&mut self) -> Option<u32> {
        let (first, rest) = self.words.split_first()?;
        self.words = rest;
        Some(*first)
    }

    fn integer(&mut self) -> Option<Integer> {
        let head = self.word()?;
        let length = (head >> 1) as usize;
        if length > self.words.len() {
            return None;
        }
        let (magnitude, rest) = self.words.split_at(length);
        self.words = rest;
        // One spelling: no zero word at the high end, and no zero below
        // zero.
        if magnitude.last() == Some(&0) || (head & 1 == 1 && magnitude.is_empty()) {
            return None;
        }
        Some(Integer::from_parts(
            head & 1 == 1,
            natural::sum(magnitude, &[]),
        ))
    }

    fn fact(&mut self) -> Option<FactRef> {
        let word = self.word()?;
        let index = head_count(word);
        Some(match head_kind(word) {
            0 => FactRef::Problem(index),
            1 => FactRef::NonNegative(index),
            2 => FactRef::Derived(index),
            _ => return None,
        })
    }

    fn form(&mut self) -> Option<Form> {
        let constant = self.integer()?;
        let count = self.word()? as usize;
        let mut terms = Vec::with_capacity(count.min(self.words.len()));
        for _ in 0..count {
            terms.push((self.word()?, self.integer()?));
        }
        // One spelling: sorted, each once, none zero.
        let sorted = terms.windows(2).all(|pair| pair[0].0 < pair[1].0);
        if !sorted || terms.iter().any(|(_, coefficient)| coefficient.is_zero()) {
            return None;
        }
        Some(Form { constant, terms })
    }

    fn count(&mut self) -> Option<usize> {
        let count = self.word()? as usize;
        (count <= self.words.len()).then_some(count)
    }
}

impl Certificate {
    /// The words a node holds. O(the size of the certificate).
    #[must_use]
    pub fn to_words(&self) -> Vec<u32> {
        let mut words = Vec::new();
        for step in &self.steps {
            match step {
                Step::Add { parts } => {
                    words.push(ADD);
                    words.push(parts.len() as u32);
                    for (fact, multiplier) in parts {
                        push_fact(&mut words, *fact);
                        push_integer(&mut words, multiplier);
                    }
                }
                Step::Divide { fact, by } => {
                    words.push(DIVIDE);
                    push_fact(&mut words, *fact);
                    push_integer(&mut words, by);
                }
                Step::Split { form, at } => {
                    words.push(SPLIT);
                    push_form(&mut words, form);
                    push_integer(&mut words, at);
                }
                Step::Use { guarded, guards } => {
                    words.push(USE);
                    words.push(*guarded);
                    words.push(guards.len() as u32);
                    for guard in guards {
                        push_fact(&mut words, *guard);
                    }
                }
                Step::Differ { difference } => {
                    words.push(DIFFER);
                    words.push(*difference);
                }
                Step::End { fact } => {
                    words.push(END);
                    push_fact(&mut words, *fact);
                }
                Step::Multiply { left, right } => {
                    words.push(MULTIPLY);
                    push_fact(&mut words, *left);
                    push_fact(&mut words, *right);
                }
                Step::Product { factors } => {
                    words.push(PRODUCT);
                    words.push(factors.len() as u32);
                    words.extend(factors);
                }
            }
        }
        words
    }

    /// The certificate of words, none where they spell none.
    /// O(the words).
    #[must_use]
    pub fn from_words(words: &[u32]) -> Option<Self> {
        let mut read = Words { words };
        let mut steps = Vec::new();
        while let Some(tag) = read.word() {
            steps.push(match tag {
                ADD => {
                    let count = read.count()?;
                    let mut parts = Vec::with_capacity(count);
                    for _ in 0..count {
                        parts.push((read.fact()?, read.integer()?));
                    }
                    Step::Add { parts }
                }
                DIVIDE => Step::Divide {
                    fact: read.fact()?,
                    by: read.integer()?,
                },
                SPLIT => Step::Split {
                    form: read.form()?,
                    at: read.integer()?,
                },
                USE => {
                    let guarded = read.word()?;
                    let count = read.count()?;
                    let mut guards = Vec::with_capacity(count);
                    for _ in 0..count {
                        guards.push(read.fact()?);
                    }
                    Step::Use { guarded, guards }
                }
                DIFFER => Step::Differ {
                    difference: read.word()?,
                },
                END => Step::End { fact: read.fact()? },
                MULTIPLY => Step::Multiply {
                    left: read.fact()?,
                    right: read.fact()?,
                },
                PRODUCT => {
                    let count = read.count()?;
                    let mut factors = Vec::with_capacity(count);
                    for _ in 0..count {
                        factors.push(read.word()?);
                    }
                    Step::Product { factors }
                }
                _ => return None,
            });
        }
        Some(Self { steps })
    }
}
