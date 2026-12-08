//! How a hole of decided arithmetic is read into a problem
//! (`language/proofs.md`, Decided arithmetic: Goals, Terms, The problem).
//! It is one text, run by a checker to search and by the rules to
//! check: both read the same goal and the same hypotheses into the same
//! problem, its unknowns numbered in the order they are met, so a
//! certificate found over one refutes the other. Nothing of a reading is
//! stored in the term: two readers, one to search and one to check, each
//! with its own text, read two problems; one rule run by both reads one.
//!
//! **One reader, two extents.** Conversion reads a number by the same
//! text (`linear_one`, `language/theory.md`, Arithmetic), at
//! `Extent::Linear`: what keeps a form linear, sums, differences,
//! negations and a product by a closed factor, each by the role of its
//! operation whatever the system; anything else is an atom, and so is a
//! product of two factors that are not closed, which are then tested
//! apart so that no atom is compared with one of its own factors. Two
//! values convert where their polynomials are one; a value of a fraction
//! type only where the block states it read the one spelling of the
//! type, and the ratio `fraction` keeps for a function of it. Decided
//! arithmetic reads at `Extent::Whole`, all that follows. A value met
//! again at a sort is read once (`Reader::read`).
//!
//! **An atom found.** A value met as an atom is found among the atoms
//! met before by its shape (`luminus_values`, `shape.rs`): its shape as
//! met, then the shape of what it opens to, a `match` that waits read
//! by its term and what the term reads, as conversion compares two of
//! one term. A shape reads a mention by its member alone, so a value is
//! one with an atom of its shape that a comparison as written shows one
//! with it, which opens nothing (`ByShape`). A value whose shapes are
//! new is opened as far as the steps above open it, and two atoms that
//! convert are one (`language/proofs.md`, Decided arithmetic, Terms),
//! which no shape says of two values written apart: at the extent of
//! decided arithmetic it is given its key (`atom_keys.rs`), which two
//! atoms that convert share, and its opened form is compared, by
//! conversion as it stands, with the atoms of its key alone, and with
//! each whose key met an unknown, in the order they were met. At the
//! extent of conversion, whose readings hold a few atoms, it is
//! compared with each atom of its sort. A value is read once a shape
//! too (`Reader::read`): the same call written in two hypotheses is
//! read once.
//!
//!
//! **Two forms that differ by their sums.** Atoms made one add their
//! coefficients, so the constant of a linear form and the sum of the
//! coefficients of its atoms do not depend on which atoms are one.
//! `linear_one` reads both values first with no atom compared
//! (`Reader::identifies`), and two whose sums differ are not one form:
//! a value compared with a variable, as a `match` abstracts its
//! scrutinee (`luminus_rules_typing`, `quote_abstracting`), reads its atoms
//! and compares none.
//!
//! **A linear form kept.** At `Extent::Linear` a reading reads no
//! hypothesis: it walks the value as it stands, under the refinement in
//! force and the definitions the position unfolds. Read with no atom
//! compared, it is a function of the value alone, its `LinearForm`: its
//! polynomial over its own atoms, each atom as met and as opened. A
//! reading with its atoms compared meets the same atoms in the same order
//! and differs only where an atom is found among those met before
//! (`polynomials.rs`, `found_atom`). So `linear_one` keeps the form of
//! each value it reads and compares two values by their forms, the
//! atoms found in order, the left's then the right's, which gives the
//! polynomials the reading gives with no value walked again. A reading at
//! `Extent::Whole` reads the hypotheses and numbers the calls of its
//! problem, so it is its question's and is not kept. This is how z3
//! holds a term's linear form (`src/smt/theory_lra.cpp`,
//! `internalize_def`, `linearize_term`): linearized once when it is
//! internalized, found internalized (`e_internalized`) when it is met
//! again, and gone when the scope it was made in is popped. Lean's
//! `omega` keeps a cache from each subterm to its linear combination over
//! its atoms for one call of the tactic
//! (`src/Lean/Elab/Tactic/Omega/Frontend.lean`, `asLinearCombo`). Here
//! which atoms are one is found again for each comparison, as conversion
//! finds it. A form is a waiting answer (`luminus_values`, `answers.rs`):
//! a refinement that defines a variable it reads, or a definition the
//! position unfolds, may open one of its atoms, so it lives in the
//! innermost refinement it read, is not read under one that came into
//! force after it was found, and goes where the position moves and where
//! an attempt is given up. A value whose reading meets an unknown is not
//! read, and no form is kept of it. With `Shortcuts::linear_forms` off,
//! each comparison reads both values again.
//!
//! A value that meets an unknown of whoever runs the rules is not read:
//! the hypothesis that holds it states nothing (`Unread`), so what is
//! read never waits.
//!
//! Time: O(the heads read); a value met again as an atom its shape and
//! a comparison as written with each atom of that shape; a new atom, at
//! the extent of decided arithmetic, its key and one comparison of
//! opened forms with each atom of its key and each whose key met an
//! unknown, and at the extent of conversion one with each atom of its
//! sort met before, once in a reading; a product O(the monomials of
//! one times those of the other), a truncated difference O(the facts
//! made), and a function read by cases at most four cases. `linear_one`
//! reads each value once while its form holds, and finds the atoms of
//! the two forms each as a reading finds one, the polynomials renamed in
//! O(their terms). A record of a `type`
//! is compared as it stands with each record of its constructor whose
//! fields are being read around it. Taking back is O(what was read
//! since the mark). Space: the problem, the atoms, the shapes, the keys,
//! the records whose fields are being read, and one form for each value
//! `linear_one` read.
//!
//! tidy(as_it_stands): the one reader of numbers: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::arithmetic::atom_keys::{AtomKey, AtomKeys};
use crate::arithmetic::fractions::FractionSort;
use crate::arithmetic::polynomials::add;
use crate::arithmetic::polynomials::atom_polynomial;
use crate::arithmetic::polynomials::constant_of;
use crate::arithmetic::polynomials::negation;
use crate::comparison::readings::ReadingsForRules as _;
use crate::comparison::undecided::Conversion;
use crate::layer::Converting;
use crate::rules_only::KnownForRules;
use crate::value::{Elimination, Global, Head, Value};
use luminus_rules_block_in_work::certificate::Read;
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::Map;
use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Form, Guarded, Problem};
use luminus_terms::{Known, Operation};
use luminus_values::shape::Shapes;
use luminus_values::value::ValueForm;
use std::rc::Rc;

/// What each unknown of the problem stands for.
#[derive(Clone, Debug)]
pub enum StandsFor {
    /// An atom of the `Natural`.
    Natural(Value),
    /// The part above zero of an atom of the `Integer`, `u` of `u - v`.
    Above(Value),
    /// The part below zero, `v` of `u - v`.
    Below(Value),
    /// What a call of `truncated_difference` or of `half` stands for, and
    /// the half and the closed value of a fraction.
    Made,
    /// An atom of a fraction type, of the rational sort: its value
    /// `top(x) / bottom(x)`.
    Fraction(Value),
    /// A product of other unknowns, each once for each time it is a
    /// factor.
    Product(Vec<u32>),
}

/// Where a fact, a difference or a guarded fact of the problem was read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Source {
    /// The hypothesis at that place of the list.
    Hypothesis(usize),
    /// The goal, or a binder of its function type.
    Goal,
    /// What a call the problem reads states of the unknown it makes.
    Made,
}

/// A hole read: the problem, where each of its statements comes from,
/// and what each unknown stands for.
#[derive(Debug)]
pub struct Reading {
    pub problem: Problem,
    pub facts: Vec<Source>,
    pub differences: Vec<Source>,
    pub guarded: Vec<Source>,
    pub unknowns: Vec<StandsFor>,
    /// The calls read as a product, a quotient or a remainder, each as it
    /// was met: what a literal in the place of an operand reads linearly
    /// (`language/proofs.md`, Hypotheses the checker makes, group 2).
    pub calls: Vec<Value>,
    /// Whether the goal reads the `depth` of a type.
    pub depth: bool,
}

impl Reading {
    /// The places of the hypotheses whose statements a certificate read,
    /// in order (`certificate.rs`, `Read`): a hypothesis read into the
    /// problem that no step reads is not read by the proof (`decided.rs`).
    /// O(the statements read).
    #[must_use]
    pub fn named(&self, read: &Read) -> Vec<usize> {
        let mut named = Vec::new();
        let statements = [
            (&read.facts, &self.facts),
            (&read.differences, &self.differences),
            (&read.guarded, &self.guarded),
        ];
        for (read, sources) in statements {
            for index in read {
                if let Some(Source::Hypothesis(place)) = sources.get(*index as usize) {
                    named.push(*place);
                }
            }
        }
        named.sort_unstable();
        named.dedup();
        named
    }
}

/// What the reading of a value met: an unknown of whoever runs the
/// rules, so the value is not read.
#[derive(Clone, Copy, Debug)]
pub(super) struct Unread;

/// How much of a number a reading reads (`Reader::extent`), the one
/// parameter of the one reader: conversion and decided arithmetic read
/// the same heads by the same text, and differ by this alone.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Extent {
    /// What decided arithmetic reads: a product multiplied out, and a
    /// call that a new unknown stands for with the facts it states.
    Whole,
    /// What conversion reads (`language/theory.md`, Arithmetic): what
    /// keeps a form linear, sums, differences and negations, and a
    /// product only where a factor is closed; anything else is an atom.
    /// Where `opens`, a value is opened to find its head and atoms
    /// convert as they stand; otherwise each is read as written.
    Linear { opens: bool },
}

/// How two atoms of a reading compare: one atom, two atoms, or, where
/// the reading reads the whole and one waits on an unknown, not read.
#[derive(Clone, Copy)]
pub(super) enum Atoms {
    One,
    Two,
    Waits,
}

/// The sorts a number is read at: the `Natural`, the `Integer`, and a
/// fraction type, by its place among the fractions the reading met.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Sort {
    Natural,
    Integer,
    Fraction(u32),
}

/// A polynomial: a coefficient for each product of unknowns, sorted;
/// the empty product is the constant. A coefficient is rational, as the
/// value of a closed part is; a form is whole (`Reader::form`).
pub(super) type Polynomial = Map<Vec<u32>, Rational>;

/// What a proposition says.
pub(super) enum Said {
    /// Each form is at least zero.
    Facts(Vec<Form>),
    /// Each form, of the rational sort, is above zero.
    Strict(Vec<Form>),
    /// The form is not zero.
    Difference(Form),
    /// Where the guards are at least zero, so are the terms.
    Guarded(Guarded),
    /// It does not hold.
    Empty,
    /// It holds, whatever the numbers are.
    Holds,
    /// Each of these holds: the fields of a record of propositions.
    All(Vec<Said>),
    /// One proposition read two ways, each saying all of it: an order of
    /// fractions as rationals and as its cross products. As a goal each
    /// is negated.
    Same(Vec<Said>),
    /// It says nothing the problem reads.
    Nothing,
}

/// A call of an operation of the `Natural` or the `Integer` read by its
/// rule: the operation, the system, and its operands.
pub(super) type OperationCall = (Operation, Sort, Vec<Value>);

/// A function type opened: the type of each binder, under a new
/// variable for those before it, and the result.
pub(super) struct Opened {
    pub(super) binders: Vec<Value>,
    pub(super) result: Value,
}

/// The state of one reading.
pub(super) struct Reader {
    /// What it read so far.
    pub(super) reading: Reading,
    /// How much of a number it reads.
    pub(super) extent: Extent,
    /// The atoms met, each with its sort, its first unknown, and its
    /// form opened as far as the reading opens it, which a new atom is
    /// compared with.
    pub(super) atoms: Vec<(Value, Sort, u32, Value)>,
    /// Each value met as an atom, at its sort, and the first unknown of
    /// the atom it is: a value met again is found here, by what it is,
    /// and compared with no atom.
    pub(super) atoms_met: ByShape<u32>,
    /// The shapes of the values met (`luminus_values`, `shape.rs`), by
    /// which a value met again is found: exact, for what a value was
    /// read as, and by member for the atoms, among which a value is found
    /// by a comparison as written.
    // tidy(table): no answer: the shapes of the values a reading met, the numbers a value met again
    // is found by
    pub(super) shapes: Shapes,
    // tidy(table): no answer: the shapes of the atoms a reading met, by member
    pub(super) atom_shapes: Shapes,
    /// What each value met was read as, by its shape, at a sort: a
    /// value met again, as a term shared by two places of a sum or a
    /// call written in two hypotheses, is read once.
    // tidy(table): an answer read again: what each value met was read as, at a sort, in one
    // reading, which lasts no longer than its question; a value that meets an unknown is not read
    // (`Unread`), and a reading kept open takes back with its mark what it read since
    // (`held_reading.rs`, `back`)
    pub(super) read: ByShape<Result<Polynomial, Unread>>,
    // tidy(table): no answer: the unknown of the problem each product of unknowns was made, taken
    // back with the reading's mark
    pub(super) products: Map<Vec<u32>, u32>,
    /// The calls read as unknowns: which call, and its operands.
    // tidy(table): no answer: the unknown of the problem each call read as one was made, taken back
    // with the reading's mark
    pub(super) made: Map<(u8, Vec<Form>), u32>,
    /// Where what is read now comes from.
    pub(super) source: Source,
    /// A member that is not read by its rule: the one whose statement
    /// is checked (`stated_by_reading`).
    pub(super) excluded: Option<Global>,
    /// The fraction types met.
    pub(super) fractions: Vec<FractionSort>,
    /// The unknowns of the rational sort above zero: an atom of a
    /// fraction type whose top is, and a product of those.
    pub(super) positive: Vec<u32>,
    /// The goal is read: an `Equal` of two fractions is read only where
    /// its one spelling is.
    pub(super) goal: bool,
    /// Whether an atom met is compared with those before it: a reading
    /// that does not makes each atom met an unknown of its own.
    pub(super) identifies: bool,
    /// The key of each value a key was asked of (`atom_keys.rs`).
    pub(super) keys: Box<AtomKeys>,
    /// The places in `atoms` of the atoms of each key and sort, in the
    /// order they were met; and those whose key met an unknown, which
    /// every new atom of their sort is compared with.
    pub(super) keyed: ByShape<u32>,
    pub(super) unkeyed: Vec<u32>,
    /// The hypotheses read that are facts over parameters bounding a
    /// `depth`, each with where it was read: the facts the walk of a
    /// `depth` asks at a part nothing computes (`read_depth`).
    pub(super) depth_facts: Vec<Value>,
    pub(super) depth_sources: Vec<Source>,
    /// How many readings of a number are open (`read_number`).
    pub(super) level: u32,
    /// The `type` records whose fields are being read, each by its
    /// constructor and its type as it stands, the outermost first: one
    /// met again among them is not read again (`said_at`). Empty
    /// between two readings of a proposition.
    pub(super) records: Vec<(Global, Value)>,
    /// What a fact proves of a `depth` read as an atom, at the level of
    /// the reading that makes the atom, which states it once the atom
    /// is made.
    pub(super) bounded: Vec<(u32, Value, Source)>,
}

/// What a reading found of each value it met, by the shape of the value
/// (`luminus_values`, `shape.rs`) and a sort: one shape may hold values
/// two readings of a member tell apart, so a value is found among those
/// of its shape by a comparison as written (`Converting::found_by_shape`). The
/// entries only grow while a reading reads, each after the last of its
/// shape, so taking back is truncating them and pointing each shape at
/// the entry before. O(1) to add, and to take back an entry.
pub(super) struct ByShape<T> {
    /// Each entry: its shape and sort, the value, what was found, and the
    /// entry of the same shape and sort before it.
    entries: Vec<ShapeEntry<T>>,
    /// The last entry of each shape and sort.
    // tidy(table): no answer: the last entry of each shape and sort, which taking back points at
    // the entry before
    last: Map<(u32, Sort), u32>,
}

/// An entry of `ByShape`: its shape and sort, the value, what was found
/// of it, and the entry of the same shape and sort before it.
type ShapeEntry<T> = ((u32, Sort), Value, T, Option<u32>);

impl<T> Default for ByShape<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            last: Map::default(),
        }
    }
}

impl<T: Clone> ByShape<T> {
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    /// The values of a shape and sort, the last first, with what was
    /// found of each.
    pub(super) fn of(&self, key: (u32, Sort)) -> Vec<(Value, T)> {
        let mut found = Vec::new();
        let mut at = self.last.get(&key).copied();
        while let Some(place) = at {
            let (_, value, held, before) = &self.entries[place as usize];
            found.push((*value, held.clone()));
            at = *before;
        }
        found
    }

    pub(super) fn push(&mut self, key: (u32, Sort), value: Value, held: T) {
        let before = self.last.get(&key).copied();
        self.last.insert(key, self.entries.len() as u32);
        self.entries.push((key, value, held, before));
    }

    pub(super) fn truncate(&mut self, length: usize) {
        while self.entries.len() > length {
            let (key, _, _, before) = self.entries.pop().expect("an entry past the length");
            match before {
                Some(before) => {
                    self.last.insert(key, before);
                }
                None => {
                    self.last.remove(&key);
                }
            }
        }
    }
}

impl Reader {
    pub(super) fn new(excluded: Option<Global>) -> Self {
        Self {
            reading: Reading {
                problem: Problem::default(),
                facts: Vec::new(),
                differences: Vec::new(),
                guarded: Vec::new(),
                unknowns: Vec::new(),
                calls: Vec::new(),
                depth: false,
            },
            extent: Extent::Whole,
            atoms: Vec::new(),
            atoms_met: ByShape::default(),
            shapes: Shapes::exact(),
            atom_shapes: Shapes::of_atoms(),
            read: ByShape::default(),
            products: Map::default(),
            made: Map::default(),
            source: Source::Goal,
            excluded,
            fractions: Vec::new(),
            positive: Vec::new(),
            goal: false,
            identifies: true,
            keys: Box::default(),
            keyed: ByShape::default(),
            unkeyed: Vec::new(),
            depth_facts: Vec::new(),
            depth_sources: Vec::new(),
            level: 0,
            records: Vec::new(),
            bounded: Vec::new(),
        }
    }
}

impl Reader {
    /// The constant of a polynomial and the sum of the coefficients of
    /// its atoms, each atom of the `Integer` by its part above zero: what
    /// making atoms one does not change. None where it has a product or
    /// an unknown a call stands for.
    pub(super) fn sums(&self, polynomial: &Polynomial) -> Option<(Rational, Rational)> {
        let mut constant = Rational::ZERO;
        let mut sum = Rational::ZERO;
        for (monomial, coefficient) in polynomial {
            match monomial.as_slice() {
                [] => constant = coefficient.clone(),
                [unknown] => match self.reading.unknowns.get(*unknown as usize)? {
                    StandsFor::Natural(_) | StandsFor::Above(_) | StandsFor::Fraction(_) => {
                        sum = sum.plus(coefficient);
                    }
                    StandsFor::Below(_) => {}
                    StandsFor::Made | StandsFor::Product(_) => return None,
                },
                _ => return None,
            }
        }
        Some((constant, sum))
    }

    /// The places in `atoms` of the atoms of a sort a new atom of a key
    /// is compared with, in the order they were met: those of its key and
    /// those whose key met an unknown, or, where its own met one or it
    /// has none, every atom of its sort. O(those places).
    pub(super) fn candidates(&self, key: Option<AtomKey>, sort: Sort) -> Vec<usize> {
        let Some(AtomKey::Of(key)) = key else {
            return (0..self.atoms.len())
                .filter(|&place| self.atoms[place].1 == sort)
                .collect();
        };
        let mut places: Vec<usize> = self
            .keyed
            .of((key, sort))
            .into_iter()
            .map(|(_, place)| place as usize)
            .chain(
                self.unkeyed
                    .iter()
                    .map(|&place| place as usize)
                    .filter(|&place| self.atoms[place].1 == sort),
            )
            .collect();
        places.sort_unstable();
        places
    }

    /// The unknowns of a new atom of a sort: one, or two for an atom of
    /// the `Integer`, `u - v`; the first.
    pub(super) fn new_atom(&mut self, met: Value, sort: Sort) -> u32 {
        match sort {
            Sort::Natural | Sort::Fraction(_) => self.new_unknown(StandsFor::Natural(met)),
            Sort::Integer => {
                let above = self.new_unknown(StandsFor::Above(met));
                self.new_unknown(StandsFor::Below(met));
                above
            }
        }
    }

    /// A new atom, with its key where the reading keys its atoms.
    pub(super) fn push_atom(&mut self, atom: (Value, Sort, u32, Value), key: Option<AtomKey>) {
        let place = self.atoms.len() as u32;
        self.atoms.push(atom);
        match key {
            Some(AtomKey::Of(key)) => self.keyed.push((key, atom.1), atom.0, place),
            Some(AtomKey::MetAnUnknown) => self.unkeyed.push(place),
            None => {}
        }
    }

    /// What it read.
    pub(super) fn reading(self) -> Reading {
        self.reading
    }

    pub(super) fn new_unknown(&mut self, stands_for: StandsFor) -> u32 {
        let unknown = self.reading.problem.unknowns;
        self.reading.problem.unknowns += 1;
        self.reading.unknowns.push(stands_for);
        self.reading.problem.rational.push(false);
        unknown
    }

    /// A new unknown of the rational sort.
    pub(super) fn new_rational(&mut self, stands_for: StandsFor) -> u32 {
        let unknown = self.new_unknown(stands_for);
        self.reading.problem.rational[unknown as usize] = true;
        unknown
    }

    pub(super) fn fact(&mut self, form: Form) {
        self.reading.problem.facts.push(form);
        self.reading.problem.strict.push(false);
        self.reading.facts.push(self.source);
    }

    /// A fact of the rational sort above zero.
    pub(super) fn strict_fact(&mut self, form: Form) {
        self.reading.problem.facts.push(form);
        self.reading.problem.strict.push(true);
        self.reading.facts.push(self.source);
    }

    /// Where a fact does not hold. A strict fact `f > 0` fails where
    /// `-f >= 0`, at either sort, so its sort is not asked: a form whose
    /// unknowns cancelled has none to read it from, and `0 > 0` read as
    /// a whole fact would be negated to `-1 >= 0`. A fact `f >= 0` of the
    /// rational sort fails where `-f > 0`, and of the integer sort where
    /// `-f - 1 >= 0`; with no unknown its constant is whole, and the two
    /// say the same.
    pub(super) fn negated(&self, form: &Form, strict: bool) -> Said {
        if strict {
            Said::Facts(vec![form.negated()])
        } else if self.reading.problem.of_rationals(form) {
            Said::Strict(vec![form.negated()])
        } else {
            Said::Facts(vec![negation(form)])
        }
    }

    /// States what a proposition says. The fields of a record of
    /// records are taken from a stack of their own, so a record nested
    /// deep nests nothing here.
    // tidy(ends): what a proposition says, a tree it owns
    pub(super) fn say(&mut self, said: Said) {
        let mut work = vec![said];
        while let Some(said) = work.pop() {
            match said {
                Said::Facts(forms) => {
                    for form in forms {
                        self.fact(form);
                    }
                }
                Said::Strict(forms) => {
                    for form in forms {
                        self.strict_fact(form);
                    }
                }
                Said::Difference(form) => {
                    self.reading.problem.differences.push(form);
                    self.reading.differences.push(self.source);
                }
                Said::Guarded(guarded) => self.guarded_fact(guarded),
                Said::Empty => self.fact(Form::constant(Integer::from(-1))),
                Said::All(each) | Said::Same(each) => work.extend(each.into_iter().rev()),
                Said::Holds | Said::Nothing => {}
            }
        }
    }

    /// States a guarded fact. A guard with no unknown is decided as it is
    /// read: one that holds is no guard, and one that fails makes the
    /// whole say nothing, so a reading does not depend on whether a
    /// closed number was computed before it.
    fn guarded_fact(&mut self, guarded: Guarded) {
        let mut guards = Vec::with_capacity(guarded.guards.len());
        for guard in guarded.guards {
            if !guard.is_constant() {
                guards.push(guard);
            } else if guard.constant.is_negative() {
                return;
            }
        }
        if guards.is_empty() {
            for term in guarded.terms {
                self.fact(term);
            }
            return;
        }
        self.reading.problem.guarded.push(Guarded {
            guards,
            terms: guarded.terms,
        });
        self.reading.guarded.push(self.source);
    }

    /// The form of a polynomial: each product of two unknowns or more
    /// an unknown of its own.
    pub(super) fn form(&mut self, polynomial: Polynomial) -> Form {
        self.scaled_form(polynomial).0
    }

    /// The form of a polynomial and the whole number it was multiplied
    /// by: a rational coefficient is made whole by the least common
    /// multiple of the denominators, which keeps the sign of a fact and
    /// whether it is zero.
    pub(super) fn scaled_form(&mut self, polynomial: Polynomial) -> (Form, Integer) {
        let mut common = Integer::ONE;
        for coefficient in polynomial.values() {
            let denominator = coefficient.denominator();
            let gcd = common.gcd(denominator);
            common = common.times(denominator).floor_divided(&gcd).0;
        }
        let scale = common.clone();
        let common = Rational::whole(common);
        let mut entries: Vec<(Vec<u32>, Integer)> = polynomial
            .into_iter()
            .map(|(product, coefficient)| (product, coefficient.times(&common).floor()))
            .collect();
        entries.sort();
        let mut constant = Integer::ZERO;
        let mut terms = Vec::with_capacity(entries.len());
        for (product, coefficient) in entries {
            match product.as_slice() {
                [] => constant = coefficient,
                [unknown] => terms.push((*unknown, coefficient)),
                _ => {
                    let unknown = match self.products.get(&product) {
                        Some(unknown) => *unknown,
                        None => {
                            let unknown = self.new_unknown(StandsFor::Product(product.clone()));
                            self.reading
                                .problem
                                .products
                                .push((unknown, product.clone()));
                            // A product of rationals is one, and above
                            // zero where each factor is.
                            if product
                                .iter()
                                .all(|factor| self.reading.problem.is_rational(*factor))
                            {
                                self.reading.problem.rational[unknown as usize] = true;
                                if product.iter().all(|factor| self.positive.contains(factor)) {
                                    self.positive.push(unknown);
                                    let source = std::mem::replace(&mut self.source, Source::Made);
                                    self.strict_fact(Form::of(
                                        Integer::ZERO,
                                        vec![(unknown, Integer::ONE)],
                                    ));
                                    self.source = source;
                                }
                            }
                            self.products.insert(product, unknown);
                            unknown
                        }
                    };
                    terms.push((unknown, coefficient));
                }
            }
        }
        (Form::of(constant, terms), scale)
    }
}

impl<'s> Converting<'_, 's> {
    /// Whether two values are one linear form (`language/theory.md`,
    /// Arithmetic): each read by the one reader at `Extent::Linear`, at
    /// the sort a head of either gives, into one problem, and the two
    /// polynomials the same. None where neither has a head the reading
    /// reads linearly, where a reading meets an unknown, where a value of
    /// a fraction type is read whose one spelling the block does not
    /// state it read, and where each value is its one atom, which is
    /// compared as any other. `opens` says a value may be opened to find
    /// its head: without it each is read as written. Conversion asks it
    /// to accept a pair, never to refuse one.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn linear_one(
        &mut self,
        left: Value,
        right: Value,
        opens: bool,
    ) -> Result<Option<bool>, Wrong> {
        let mut reader = Reader::new(None);
        reader.extent = Extent::Linear { opens };
        let sort = match self.linear_sort(&mut reader, left)? {
            Some(sort) => sort,
            None => match self.linear_sort(&mut reader, right)? {
                Some(sort) => sort,
                None => return Ok(None),
            },
        };
        if let Sort::Fraction(fraction) = sort
            && !reader.fractions[fraction as usize].one_spelling
        {
            return Ok(None);
        }
        let lone =
            |check: &mut Self, reader: &Reader, value, read: &Polynomial| -> Result<bool, Wrong> {
                let met = check.machine.force(check.writer, value)?;
                Ok(reader.atoms.iter().any(|&(atom, of, unknown, _)| {
                    atom == met && of == sort && *read == atom_polynomial(unknown, of)
                }))
            };
        // Each value read once with no atom compared and kept, where the
        // shortcut is taken (`linear_forms.rs`); a side with no form is
        // read again.
        let forms = if self.work.limits().tuning.shortcuts.linear_forms {
            match (
                self.linear_form(left, sort, opens)?,
                self.linear_form(right, sort, opens)?,
            ) {
                (Some(one), Some(other)) => Some((one, other)),
                _ => None,
            }
        } else {
            None
        };
        // Atoms made one add their coefficients, so the constant of a
        // form and the sum of the coefficients of its atoms are the same
        // whichever atoms are one: each value is read first with no atom
        // compared, and two whose sums differ are not one form.
        let sums = match &forms {
            Some((one, other)) => (one.sums.clone(), other.sums.clone()),
            None => {
                let mut unmatched = Box::new(Reader::new(None));
                unmatched.extent = reader.extent;
                unmatched.identifies = false;
                unmatched.fractions.clone_from(&reader.fractions);
                let (Ok(one), Ok(other)) = (
                    self.read_number(&mut unmatched, left, sort)?,
                    self.read_number(&mut unmatched, right, sort)?,
                ) else {
                    return Ok(None);
                };
                (unmatched.sums(&one), unmatched.sums(&other))
            }
        };
        if let (Some(one), Some(other)) = sums
            && one != other
        {
            return Ok(Some(false));
        }
        let (left_form, right_form) = match &forms {
            Some((one, other)) => (Some(&**one), Some(&**other)),
            None => (None, None),
        };
        let Ok(one) = self.side_read(&mut reader, left, sort, left_form)? else {
            return Ok(None);
        };
        // Two values that are each their one atom are compared as any
        // others, and not here again: so the right one is read apart
        // first, before its atom is compared with the left one's, which
        // would ask this of the same pair.
        if lone(self, &reader, left, &one)? {
            let mut apart = Reader::new(None);
            apart.extent = reader.extent;
            apart.fractions.clone_from(&reader.fractions);
            match self.side_read(&mut apart, right, sort, right_form)? {
                Ok(other) if !lone(self, &apart, right, &other)? => {}
                _ => return Ok(None),
            }
        }
        let Ok(other) = self.side_read(&mut reader, right, sort, right_form)? else {
            return Ok(None);
        };
        Ok(Some(one == other))
    }

    /// One side of `linear_one` read into `reader` with its atoms
    /// compared: from its form where one is kept (`linear_forms.rs`),
    /// which gives what reading the value gives, and else by reading it.
    fn side_read(
        &mut self,
        reader: &mut Reader,
        value: Value,
        sort: Sort,
        form: Option<&LinearForm>,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        match form {
            Some(form) => self.form_read(reader, form),
            None => self.read_number(reader, value, sort),
        }
    }

    /// The number `high - low` is, where the two values of the `Natural`
    /// are one linear form but for their constants, `high`'s the larger
    /// (`language/theory.md`, Arithmetic): each read as `linear_one` reads
    /// it, into one problem, so an atom met in both is one unknown. So a
    /// difference conversion would read is written as the number it is:
    /// `.Successor(i)` less `i` is `1`. None where either is not read,
    /// where they differ in an atom, and where `low` is the larger. A
    /// reading that makes nothing, O(the two values read).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn linear_difference(
        &mut self,
        high: Value,
        low: Value,
    ) -> Result<Option<Vec<u32>>, Wrong> {
        let mut reader = Reader::new(None);
        reader.extent = Extent::Linear { opens: true };
        let natural = |sort: Option<Sort>| matches!(sort, Some(Sort::Natural));
        if !natural(self.linear_sort(&mut reader, high)?)
            && !natural(self.linear_sort(&mut reader, low)?)
        {
            return Ok(None);
        }
        let (Ok(mut difference), Ok(less)) = (
            self.read_number(&mut reader, high, Sort::Natural)?,
            self.read_number(&mut reader, low, Sort::Natural)?,
        ) else {
            return Ok(None);
        };
        add(&mut difference, less, &Integer::from(-1));
        Ok(match constant_of(&difference) {
            Some(number) if number.is_whole() && !number.is_negative() => {
                Some(number.numerator().magnitude())
            }
            Some(_) | None => None,
        })
    }

    /// Whether a value, as it stands, has a head the reading reads
    /// linearly: a number, a constructor of a number, or a call of an
    /// operation conversion reads (`linear_one`). O(1).
    pub(crate) fn is_arithmetic(&mut self, value: Value) -> bool {
        match value.as_it_stands() {
            ValueForm::Literal(_) => self.is_natural_literal(value),
            ValueForm::Rigid(_) | ValueForm::Constructed(_) => {
                self.machine.layer(self.writer, value).of().is_some()
                    || self.integer_constructor(value).is_some()
            }
            ValueForm::Neutral(neutral) => matches!(self.linear_operation(neutral), Ok(Some(_))),
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_) => false,
        }
    }

    /// The sort a value is read at by conversion, by its head; none where
    /// its head is none the reading reads linearly.
    fn linear_sort(&mut self, reader: &mut Reader, value: Value) -> Result<Option<Sort>, Wrong> {
        let value = self.machine.force(self.writer, value)?;
        Ok(match value.as_it_stands() {
            ValueForm::Literal(_) if self.is_natural_literal(value) => Some(Sort::Natural),
            ValueForm::Rigid(_) | ValueForm::Constructed(_)
                if self.machine.layer(self.writer, value).of().is_some() =>
            {
                Some(Sort::Natural)
            }
            ValueForm::Rigid(_) | ValueForm::Constructed(_)
                if self.integer_constructor(value).is_some() =>
            {
                Some(Sort::Integer)
            }
            ValueForm::Neutral(neutral) => match self.linear_operation(neutral)? {
                Some((Operation::SignedDifference { .. }, _)) => Some(Sort::Integer),
                Some((_, of)) => match self.known_name(of) {
                    Some(Known::Natural) => Some(Sort::Natural),
                    Some(Known::Integer { .. }) => Some(Sort::Integer),
                    Some(Known::Fraction { of: former, .. }) => {
                        let former = self.companion(of, former)?;
                        self.fraction_sort_of(reader, former)?.map(Sort::Fraction)
                    }
                    _ => None,
                },
                None => None,
            },
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => None,
        })
    }

    /// Whether a value is a call of an operation of a number system,
    /// which a reading reads by its role whatever its body
    /// (`Known::Operation`): decided equality takes it as one number of
    /// the arithmetic and does not open it (`language/proofs.md`, Decided
    /// equality, Two procedures). O(1).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn is_number_operation(&mut self, value: Value) -> Result<bool, Wrong> {
        let Some(neutral) = self.force(value)?.as_it_stands().neutral() else {
            return Ok(false);
        };
        let node = self.machine.region()[neutral];
        let Some(_) = node.elimination().and_then(Elimination::arguments) else {
            return Ok(false);
        };
        let global = match (node.head(), node.of()) {
            (Head::Definition(mention), Some(of)) => {
                let below = self.machine.region()[of];
                if below.of().is_some() || below.elimination().is_some() {
                    return Ok(false);
                }
                mention.global()
            }
            (Head::Member(rigid), None) => self.machine.region()[rigid].global(),
            _ => return Ok(false),
        };
        Ok(matches!(
            self.known_name(global),
            Some(Known::Operation { .. })
        ))
    }

    /// Whether decided arithmetic reads a value of a type as more than an
    /// atom of its own: a closed number, a constructor of one, an
    /// operation, a quotient, a half, a `depth`. The reading of the value
    /// alone answers, at the sort of its type, so what a term is to the
    /// arithmetic is said in this module alone. Decided equality shares
    /// such a node with the arithmetic, as it does an atom the arithmetic
    /// read (`luminus_checker_theories`, `equality/`, the shared terms of
    /// Nelson and Oppen). No for a value of a type that is no number, and
    /// for one that meets an unknown. O(what the reading reads of it).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_as_more_than_an_atom(&mut self, of: Value, value: Value) -> Result<bool, Wrong> {
        let mut reader = Reader::new(None);
        let of = self.weak_head(of)?;
        if self.machine.flexible(of).is_some() {
            return Ok(false);
        }
        let read = self.weak_head(of)?.as_it_stands();
        let sort = match self.known_head_of(read) {
            Some(Known::Natural) => Sort::Natural,
            Some(Known::Integer { .. }) => Sort::Integer,
            _ => match self.fraction_sort(&mut reader, of)? {
                Some(sort) => Sort::Fraction(sort),
                None => return Ok(false),
            },
        };
        let Ok(read) = self.read_number(&mut reader, value, sort)? else {
            return Ok(false);
        };
        Ok(match reader.atoms.as_slice() {
            [(_, _, unknown, _)] => {
                read != atom_polynomial(*unknown, sort) || !reader.made.is_empty()
            }
            _ => true,
        })
    }

    /// How two atoms of a reading compare: as they stand, solving nothing,
    /// for decided arithmetic, where one that waits is not read; for
    /// conversion, as they stand where it opens and as written where it
    /// does not, one that waits being another atom.
    pub(super) fn atoms_one(
        &mut self,
        extent: Extent,
        left: Value,
        right: Value,
    ) -> Result<Atoms, Wrong> {
        let compared = match extent {
            Extent::Whole | Extent::Linear { opens: true } => self.atoms_compared(left, right)?,
            Extent::Linear { opens: false } => self.as_written(left, right)?,
        };
        Ok(match (compared, extent) {
            (Conversion::Equal, _) => Atoms::One,
            (Conversion::Blocked(_), Extent::Whole) => Atoms::Waits,
            _ => Atoms::Two,
        })
    }

    /// A member called at values.
    pub(super) fn member_called(
        &mut self,
        member: Global,
        values: &[Value],
    ) -> Result<Value, Wrong> {
        let function = self.machine.defined(member)?;
        let arguments = self.machine.run_of(values);
        Ok(self.machine.applied(self.writer, function, arguments)?)
    }

    /// What was found of a value met before, among the values of its
    /// shape: the value itself, or one the comparison as written shows
    /// one with it. O(the values of the shape), each a comparison that
    /// opens nothing.
    pub(super) fn found_by_shape<T: Clone>(
        &mut self,
        by_shape: &ByShape<T>,
        key: (u32, Sort),
        value: Value,
    ) -> Result<Option<T>, Wrong> {
        for (before, held) in by_shape.of(key) {
            if self.one_as_written(before, value)? {
                return Ok(Some(held));
            }
        }
        Ok(None)
    }

    /// The key of a value a head of a number system reads
    /// (`atom_keys.rs`): its linear form, read as conversion reads it
    /// (`linear_one`), over the keys of its atoms, each atom by its key
    /// and the part of it read. One atom alone is its own key; a form the
    /// linear reading does not make of atoms alone, as a product of two
    /// atoms, is the one key `Arithmetic`. None where the reading or a
    /// key meets an unknown. O(what the reading reads) beside the keys of
    /// the atoms.
    pub(super) fn linear_key(
        &mut self,
        keys: &mut AtomKeys,
        value: Value,
    ) -> Result<Option<u32>, Wrong> {
        let mut reader = Reader::new(None);
        reader.extent = Extent::Linear { opens: true };
        let Some(sort) = self.linear_sort(&mut reader, value)? else {
            return Ok(Some(keys.arithmetic()));
        };
        let Ok(polynomial) = self.read_number(&mut reader, value, sort)? else {
            return Ok(None);
        };
        // Each unknown the part of an atom it reads: the whole, or the
        // part above or below zero of an integer.
        let mut parts: Map<u32, (Value, u8)> = Map::default();
        for &(_, of, first, opened) in &reader.atoms {
            if let Sort::Integer = of {
                parts.insert(first, (opened, 1));
                parts.insert(first + 1, (opened, 2));
            } else {
                parts.insert(first, (opened, 0));
            }
        }
        let mut constant = Rational::ZERO;
        let mut terms: Vec<(u32, u8, Rational)> = Vec::with_capacity(polynomial.len());
        for (monomial, coefficient) in &polynomial {
            match monomial.as_slice() {
                [] => constant = coefficient.clone(),
                [unknown] => {
                    let Some(&(atom, part)) = parts.get(unknown) else {
                        return Ok(Some(keys.arithmetic()));
                    };
                    // An atom the reading reads as a number of its own,
                    // as a product of two atoms, is no key of its own.
                    let atom = self.machine.force(self.writer, atom)?;
                    if self.is_arithmetic(atom) {
                        return Ok(Some(keys.arithmetic()));
                    }
                    let Some(key) = self.nested(|check| check.key_of(keys, atom))? else {
                        return Ok(None);
                    };
                    terms.push((key, part, coefficient.clone()));
                }
                _ => return Ok(Some(keys.arithmetic())),
            }
        }
        Ok(Some(keys.linear(terms, constant)))
    }
}

/// A value read at a sort with no atom compared: what its atoms make
/// one does not change, and each atom to be found where it is compared.
pub(crate) struct LinearForm {
    /// Its constant and the sum of the coefficients of its atoms, each
    /// atom of the `Integer` by its part above zero (`Reader::sums`).
    pub(super) sums: Option<(Rational, Rational)>,
    /// Its polynomial over the unknowns of its own atoms.
    // tidy(table): no answer: the coefficients of the form, each by the atoms it multiplies
    polynomial: Polynomial,
    /// Its atoms in the order met: as met, its first unknown, and as
    /// opened.
    atoms: Vec<(Value, u32, Value)>,
    /// The sort it was read at.
    sort: Sort,
}

impl<'s> Converting<'_, 's> {
    /// The linear form of `value` at `sort`, read with no atom compared,
    /// or kept from a reading before that still holds. None where the
    /// reading meets an unknown, or makes an unknown that is no atom.
    pub(super) fn linear_form(
        &mut self,
        value: Value,
        sort: Sort,
        opens: bool,
    ) -> Result<Option<Rc<LinearForm>>, Wrong> {
        let sort_key = match sort {
            Sort::Natural => 0,
            Sort::Integer => 2,
            Sort::Fraction(_) => return Ok(None),
        };
        let met = self.machine.force(self.writer, value)?;
        let key = (met, sort_key + u8::from(opens));
        if let Some(kept) = self.kept_answer::<crate::memos::LinearForms>(key) {
            let at = self.machine.values().answer(kept);
            return Ok(Some(self.kept.memos_mut().form(at)));
        }
        let start = self.reading_starts();
        let mut reader = Reader::new(None);
        reader.extent = Extent::Linear { opens };
        reader.identifies = false;
        let Ok(polynomial) = self.read_number(&mut reader, met, sort)? else {
            return Ok(None);
        };
        let atoms: Vec<(Value, u32, Value)> = reader
            .atoms
            .iter()
            .map(|&(atom, _, first, opened)| (atom, first, opened))
            .collect();
        let parts = match sort {
            Sort::Integer => 2,
            Sort::Natural | Sort::Fraction(_) => 1,
        };
        if reader.reading.problem.unknowns as usize != atoms.len() * parts {
            return Ok(None);
        }
        let form = Rc::new(LinearForm {
            sums: reader.sums(&polynomial),
            polynomial,
            atoms,
            sort,
        });
        let reads = self.reads_since(start);
        let memos = self.kept.memos_mut();
        let at = memos.keep_form(form.clone());
        memos.keep_answer::<crate::memos::LinearForms>(key, at, reads);
        Ok(Some(form))
    }

    /// The polynomial `form` is in `reader`, its atoms found among those
    /// the reader met, in order, as a reading finds each it meets
    /// (`found_atom`).
    pub(super) fn form_read(
        &mut self,
        reader: &mut Reader,
        form: &LinearForm,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        let mut renamed: Map<u32, u32> = Map::default();
        for &(met, first, opened) in &form.atoms {
            let found = match self.found_atom(reader, met, opened, form.sort)? {
                Ok(found) => found,
                Err(unread) => return Ok(Err(unread)),
            };
            renamed.insert(first, found);
            if let Sort::Integer = form.sort {
                renamed.insert(first + 1, found + 1);
            }
        }
        let mut polynomial = Polynomial::default();
        for (monomial, coefficient) in &form.polynomial {
            let mut named = Vec::with_capacity(monomial.len());
            for unknown in monomial {
                named.push(*renamed.get(unknown).ok_or(Wrong::malformed())?);
            }
            named.sort_unstable();
            let mut term = Polynomial::default();
            term.insert(named, coefficient.clone());
            add(&mut polynomial, term, &Integer::ONE);
        }
        Ok(Ok(polynomial))
    }
}
