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
//! **A proposition** is read by its head as it stands, before it is
//! computed: `m <= n` at the `Natural` (the member stated `LessOrEqual`)
//! is the fact `n - m >= 0`, an `Equal` at the `Natural` or the `Integer`
//! two facts, `Empty` a fact below zero. A function type whose binders
//! are facts is a guarded fact, its result the terms; to `Empty` it is
//! the negation, and a negation of one `Equal` a difference. Where the
//! head is none of those it is opened one step and read again, so
//! `a < b` is read through its definition as `.Successor(a) <= b`, and
//! `Not(P)` as the function type it is. A record says what its fields
//! say, each read under a new variable for those before it, so a `type`
//! met again inside its own fields at the same parameters, as they
//! stand, says again what it said over new variables: it counts once
//! (`language/theory.md`, What a type is made of, Cycles), and a record
//! that holds itself is read to its first return. A proposition that
//! comes to none states nothing.
//!
//! **A number** is read the same way into a polynomial over atoms: a
//! closed number is its value, `.Successor` one more, the sum and the
//! signed difference their parts, `.NonNegative(n)` the `n` and
//! `.Negative(p)` `-1 - p`, a product the product of its two
//! polynomials, multiplied out. The difference of the `Natural` that
//! holds the proof that `b <= a` is `a - b`, whatever the proof, and at
//! the extent of decided arithmetic a fact made that it is not below
//! zero; on closed operands it is what it computes to. Its role is
//! checked by its body, under its proof read as a fact
//! (`stated_guarded_difference`), as the difference of a fraction type
//! with no sign is. `truncated_difference(a, b)` is an
//! unknown `d` with two guarded facts, `d = a - b` where `a >= b` and
//! `d = 0` where `a < b`, or `a - b` itself where that is never below
//! zero or a fact the reading made states it; `half(n)` an unknown `h`
//! with `2h <= n <= 2h + 1`, and two calls on the same polynomials are
//! one unknown.
//!
//! **A quotient** of `a` by `n`, rounded down, is an unknown `q` with
//! `n·q <= a <= n·q + n - 1`, guarded by `a >= 0` and `n >= 1` where
//! those are not known, and `q = 0` where `n <= 0`; the remainder of the
//! same `a` and `n` is `a - n·q`, so the two share `q`. Of two closed
//! forms each is its number, as any closed number is read. `quotient_count`
//! and `remainder_count`, which the quotients of the `Natural` are
//! defined by, are read the same way where their countdown starts at
//! most at the divisor. A function of the `Integer` that reads the signs
//! of its operands (a quotient, a remainder, the minimum and the maximum)
//! is read in a case for each sign that is not known, each case the
//! polynomial its definition gives of the magnitudes; one case is that
//! polynomial, and several a new integer with a guarded fact for each.
//! So where its operands are constructors it is one polynomial, which is
//! what `stated_by_reading` compares with its definition. Anything
//! else is opened one step; where it is stuck it is an atom, the value as
//! it was met, and two atoms are one where they convert as they stand.
//! An atom of the `Natural` is an unknown, one of the `Integer` two,
//! `u - v`. A monomial of two unknowns or more is an unknown of its own,
//! the same for the same factors.
//!
//! **A fraction type** (`Known::Fraction`, `Part` and `Rational`) is read
//! at the rational sort: the value of `x` is `top(x) / bottom(x)`. What
//! the reading reads of it rests on the laws the block in work states its
//! holes read (`Check::stated_mention`), each checked by
//! reading its type (`stated_law`), so a law not stated reads less. With
//! the bottoms above zero an order of the type is the fact of the
//! difference, strict for `<`, read also as what its definition says of
//! the cross products (`Said::Same`), since the two say the same; with
//! every top above zero each atom is an unknown above zero, and so is a
//! product of those; with the ratio `fraction` keeps, a function of the
//! type is its rule over its operands (`Operation`, checked by its
//! body), the half `x · 1/2`, a quotient by a number its inverse times the
//! dividend and by another value a new unknown `d` with `d · y = x`, above
//! zero where every top is, and of a type with a sign only where the call
//! is given that its divisor is not zero; a difference of a type with no
//! sign, as `part_rest`, only where the call is given that its second
//! value is below its first, which its body is checked under; an inverse a new unknown above
//! zero with `d · x = 1`, of a type whose every top is above zero, its
//! statement checked at each constructor for a type with a sign; a
//! negation, checked at
//! each constructor of the type to negate the top and keep the bottom,
//! needs only the bottoms above zero; a value written with
//! constructors whose top and bottom compute to closed numbers is their
//! ratio, a rational constant (a form is made whole by the least common
//! multiple of its denominators), and one whose top and bottom are those of
//! a field of another fraction type, or their negation, is that field,
//! as `.Negative(p)` is `-p`. An `Equal` of two values is two facts, and
//! a goal only with their one spelling. The negation of a goal over
//! rationals is strict where the fact was not, and a guarded fact names
//! the integer sort alone.
//!
//! **`depth(P)`** (`Known::Depth`) is the largest of the bounds of a mask
//! `P` reaches (`judgment.rs`, `reach`), each read as a number and a part
//! that nothing computes as `depth` of it, an atom, folded as
//! `natural_maximum`: `b + (a - b)`, the difference truncated. A goal
//! `depth(P) < level` is then refuted case by case, each bound below the
//! level. Where `P` reaches only itself, a mask at `.Top`, or a bound that
//! names a binder inside `P`, it is an atom. A part a fact over parameters
//! bounds, a hypothesis read before (`Reader::depth_facts`), is the atom
//! of its `depth` too, and what the fact proves of it at the part is
//! stated, at the fact's place, once the reading of that atom made it
//! (`Reader::bounded`): the term then holds the fact. A part that names
//! a binder inside `P` is `depth` of it at a value of the binder, and is
//! read so only where its bound reads to atoms that name no binder
//! inside `P` (`free_of`): every value of the binder is then below that
//! bound, so the largest of them is too.
//!
//! A value that meets an unknown of whoever runs the rules is not read:
//! the hypothesis that holds it states nothing (`Unread`), so what is
//! read never waits.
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
//! **Two forms that differ by their sums.** Atoms made one add their
//! coefficients, so the constant of a linear form and the sum of the
//! coefficients of its atoms do not depend on which atoms are one.
//! `linear_one` reads both values first with no atom compared
//! (`Reader::identifies`), and two whose sums differ are not one form:
//! a value compared with a variable, as a `match` abstracts its
//! scrutinee (`luminus_typing`, `quote_abstracting`), reads its atoms
//! and compares none.
//!
//! **A reading kept open** (`HeldReading`): one question's hypotheses
//! are read into one problem as they come, each once, and a goal is
//! stated inside `aside`, which takes it back (`read_held_goal`). Every
//! part of a reader only grows while it reads, so a mark is its lengths
//! and taking back truncates them. What a reading reads of a value
//! stays: a goal whose numbers were read first (`read_held_terms`) reads
//! only its statement after the mark. `read_hole` is a reading kept
//! open over its hypotheses and its goal, so the two read one problem.
//!
//! Time: O(the heads read); a value met again as an atom its shape and
//! a comparison as written with each atom of that shape; a new atom, at
//! the extent of decided arithmetic, its key and one comparison of
//! opened forms with each atom of its key and each whose key met an
//! unknown, and at the extent of conversion one with each atom of its
//! sort met before, once in a reading; a product O(the monomials of
//! one times those of the other), a truncated difference O(the facts
//! made), and a function read by cases at most four cases. `linear_one`
//! reads each value twice where their sums agree. A record of a `type`
//! is compared as it stands with each record of its constructor whose
//! fields are being read around it. Taking back is O(what was read
//! since the mark). Space: the problem, the atoms, the shapes, the keys,
//! and the records whose fields are being read.
//!
//! tidy(as_it_stands): the one reader of numbers: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Region::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::enumerations::{IntegerForm, NaturalForm};
use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Form, Guarded, Problem};
use luminus_terms::{FractionLaw, Known, LawKind, Operation, Stating};
use luminus_work::for_rules::WorkForRules;

use crate::arithmetic::atom_keys::{AtomKey, AtomKeys};
use crate::comparison::undecided::Conversion;
use crate::layer::{Aside, Converting};
use crate::types::goals::GoalHead;
use crate::types::judgment::{Bound, Reached};
use crate::value::{Elimination, Global, Head, Local, Value};
use luminus_structures::Map;
use luminus_values::numbers::Computed;
use luminus_values::shape::Shapes;
use luminus_work::certificate::Read;
use luminus_work::layer::Nesting;
use luminus_work::run::Wrong;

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

/// A reading kept open (`read_held_hypothesis`): the hypotheses of one
/// question read into one problem as each comes, each once, and a goal
/// stated over them and taken back (`aside`), as an incremental
/// solver asserts and retracts (de Moura and Bjørner, "Z3: An Efficient
/// SMT Solver", 2008, its push and pop). What a reading reads of a value
/// stays read: an atom met, the unknown a call stands for and what it
/// states of it, so a goal asked again meets them and reads only its
/// statement. Read the same, in the same order, it is the problem
/// `read_hole` reads, the one the rules check a certificate against.
pub struct HeldReading {
    reader: Reader,
    /// The hypotheses read, the place of the next.
    hypotheses: usize,
}

/// A goal opened once (`Converting::held_goal`): the binders of its
/// function types, in order, and the goal under them.
pub struct HeldGoal {
    binders: Vec<Value>,
    result: Value,
}

/// Where a reading kept open stood (`HeldReading::aside`): the length of
/// each of its parts, every one of which only grows while it is read.
struct HeldMark {
    unknowns: u32,
    facts: usize,
    differences: usize,
    guarded: usize,
    products: usize,
    calls: usize,
    depth: bool,
    atoms: usize,
    atoms_met: usize,
    keyed: usize,
    unkeyed: usize,
    read: usize,
    products_read: usize,
    made: usize,
    fractions: usize,
    positive: usize,
    depth_facts: usize,
    hypotheses: usize,
}

impl Default for HeldReading {
    fn default() -> Self {
        Self::new()
    }
}

impl HeldReading {
    /// A reading of nothing yet.
    #[must_use]
    pub fn new() -> Self {
        Self {
            reader: Reader::new(None),
            hypotheses: 0,
        }
    }

    /// What it read so far. O(1).
    #[must_use]
    pub fn reading(&self) -> &Reading {
        &self.reader.reading
    }

    /// Runs `aside` on the reading and takes back what it read there, on
    /// every path: a goal read over the hypotheses is the goal's alone.
    /// O(what `aside` read) beside `aside`.
    // tidy(handed_code): a reading kept open is a structure its driver holds, not the check: the
    // code is given that reading alone, and what it read there is taken back on every path, a `?`
    // included, as an incremental solver pops what it pushed
    pub fn aside<T>(&mut self, aside: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.mark();
        let answer = aside(self);
        self.back(mark);
        answer
    }

    /// Where it stands now. O(1).
    fn mark(&self) -> HeldMark {
        let reader = &self.reader;
        let reading = &reader.reading;
        HeldMark {
            unknowns: reading.problem.unknowns,
            facts: reading.problem.facts.len(),
            differences: reading.problem.differences.len(),
            guarded: reading.problem.guarded.len(),
            products: reading.problem.products.len(),
            calls: reading.calls.len(),
            depth: reading.depth,
            atoms: reader.atoms.len(),
            atoms_met: reader.atoms_met.len(),
            keyed: reader.keyed.len(),
            unkeyed: reader.unkeyed.len(),
            read: reader.read.len(),
            products_read: reader.products.len(),
            made: reader.made.len(),
            fractions: reader.fractions.len(),
            positive: reader.positive.len(),
            depth_facts: reader.depth_facts.len(),
            hypotheses: self.hypotheses,
        }
    }

    /// Takes back what was read since a mark. O(what was read since).
    fn back(&mut self, mark: HeldMark) {
        let reader = &mut self.reader;
        let reading = &mut reader.reading;
        let problem = &mut reading.problem;
        problem.unknowns = mark.unknowns;
        problem.rational.truncate(mark.unknowns as usize);
        problem.facts.truncate(mark.facts);
        problem.strict.truncate(mark.facts);
        problem.differences.truncate(mark.differences);
        problem.guarded.truncate(mark.guarded);
        problem.products.truncate(mark.products);
        reading.unknowns.truncate(mark.unknowns as usize);
        reading.facts.truncate(mark.facts);
        reading.differences.truncate(mark.differences);
        reading.guarded.truncate(mark.guarded);
        reading.calls.truncate(mark.calls);
        reading.depth = mark.depth;
        reader.atoms.truncate(mark.atoms);
        reader.atoms_met.truncate(mark.atoms_met);
        reader.keyed.truncate(mark.keyed);
        reader.unkeyed.truncate(mark.unkeyed);
        reader.read.truncate(mark.read);
        reader.products.truncate(mark.products_read);
        reader.made.truncate(mark.made);
        reader.fractions.truncate(mark.fractions);
        reader.positive.truncate(mark.positive);
        reader.depth_facts.truncate(mark.depth_facts);
        reader.depth_sources.truncate(mark.depth_facts);
        self.hypotheses = mark.hypotheses;
    }
}

/// How a hypothesis relates two values of one type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Relation {
    /// `a == b`.
    Equal,
    /// `Not(a == b)`.
    Differ,
    /// `Not(Not(a == b))`.
    NotDiffer,
}

/// A hypothesis of two values of one type: how it relates them, their
/// type and the two values.
#[derive(Clone, Copy, Debug)]
pub struct Related {
    pub relation: Relation,
    pub of: Value,
    pub left: Value,
    pub right: Value,
}

/// What the reading of a value met: an unknown of whoever runs the
/// rules, so the value is not read.
#[derive(Clone, Copy, Debug)]
pub struct Unread;

/// How much of a number a reading reads (`Reader::extent`), the one
/// parameter of the one reader: conversion and decided arithmetic read
/// the same heads by the same text, and differ by this alone.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Extent {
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
enum Atoms {
    One,
    Two,
    Waits,
}

/// The sorts a number is read at: the `Natural`, the `Integer`, and a
/// fraction type, by its place among the fractions the reading met.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Sort {
    Natural,
    Integer,
    Fraction(u32),
}

/// A fraction type a reading met (`Known::Fraction`), and the laws the
/// block in work states its holes read of it (`Check::stated_mention`).
#[derive(Clone, Copy, Debug)]
struct FractionSort {
    former: Global,
    /// Its member stated `Fraction`, which its laws, functions and
    /// orders name.
    fraction: Global,
    top: Global,
    bottom: Global,
    signed: bool,
    /// Its order is that of the cross products.
    bottom_positive: bool,
    /// Each atom is above zero.
    top_positive: bool,
    /// A function of it is read by its rule.
    functions: bool,
    /// An `Equal` of two values is read as a goal.
    one_spelling: bool,
}

/// A polynomial: a coefficient for each product of unknowns, sorted;
/// the empty product is the constant. A coefficient is rational, as the
/// value of a closed part is; a form is whole (`Reader::form`).
type Polynomial = Map<Vec<u32>, Rational>;

/// What a proposition says.
enum Said {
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
type OperationCall = (Operation, Sort, Vec<Value>);

/// A function type opened: the type of each binder, under a new
/// variable for those before it, and the result.
struct Opened {
    binders: Vec<Value>,
    result: Value,
}

/// The state of one reading.
struct Reader {
    /// What it read so far.
    reading: Reading,
    /// How much of a number it reads.
    extent: Extent,
    /// The atoms met, each with its sort, its first unknown, and its
    /// form opened as far as the reading opens it, which a new atom is
    /// compared with.
    atoms: Vec<(Value, Sort, u32, Value)>,
    /// Each value met as an atom, at its sort, and the first unknown of
    /// the atom it is: a value met again is found here, by what it is,
    /// and compared with no atom.
    atoms_met: ByShape<u32>,
    /// The shapes of the values met (`luminus_values`, `shape.rs`), by
    /// which a value met again is found: exact, for what a value was
    /// read as, and by member for the atoms, among which a value is found
    /// by a comparison as written.
    shapes: Shapes,
    atom_shapes: Shapes,
    /// What each value met was read as, by its shape, at a sort: a
    /// value met again, as a term shared by two places of a sum or a
    /// call written in two hypotheses, is read once.
    read: ByShape<Result<Polynomial, Unread>>,
    products: Map<Vec<u32>, u32>,
    /// The calls read as unknowns: which call, and its operands.
    made: Map<(u8, Vec<Form>), u32>,
    /// Where what is read now comes from.
    source: Source,
    /// A member that is not read by its rule: the one whose statement
    /// is checked (`stated_by_reading`).
    excluded: Option<Global>,
    /// The fraction types met.
    fractions: Vec<FractionSort>,
    /// The unknowns of the rational sort above zero: an atom of a
    /// fraction type whose top is, and a product of those.
    positive: Vec<u32>,
    /// The goal is read: an `Equal` of two fractions is read only where
    /// its one spelling is.
    goal: bool,
    /// Whether an atom met is compared with those before it: a reading
    /// that does not makes each atom met an unknown of its own.
    identifies: bool,
    /// The key of each value a key was asked of (`atom_keys.rs`).
    keys: Box<AtomKeys>,
    /// The places in `atoms` of the atoms of each key and sort, in the
    /// order they were met; and those whose key met an unknown, which
    /// every new atom of their sort is compared with.
    keyed: ByShape<u32>,
    unkeyed: Vec<u32>,
    /// The hypotheses read that are facts over parameters bounding a
    /// `depth`, each with where it was read: the facts the walk of a
    /// `depth` asks at a part nothing computes (`read_depth`).
    depth_facts: Vec<Value>,
    depth_sources: Vec<Source>,
    /// How many readings of a number are open (`read_number`).
    level: u32,
    /// The `type` records whose fields are being read, each by its
    /// constructor and its type as it stands, the outermost first: one
    /// met again among them is not read again (`said_at`). Empty
    /// between two readings of a proposition.
    records: Vec<(Global, Value)>,
    /// What a fact proves of a `depth` read as an atom, at the level of
    /// the reading that makes the atom, which states it once the atom
    /// is made.
    bounded: Vec<(u32, Value, Source)>,
}

/// What a reading found of each value it met, by the shape of the value
/// (`luminus_values`, `shape.rs`) and a sort: one shape may hold values
/// two readings of a member tell apart, so a value is found among those
/// of its shape by a comparison as written (`Converting::found_by_shape`). The
/// entries only grow while a reading reads, each after the last of its
/// shape, so taking back is truncating them and pointing each shape at
/// the entry before. O(1) to add, and to take back an entry.
struct ByShape<T> {
    /// Each entry: its shape and sort, the value, what was found, and the
    /// entry of the same shape and sort before it.
    entries: Vec<ShapeEntry<T>>,
    /// The last entry of each shape and sort.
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
    fn len(&self) -> usize {
        self.entries.len()
    }

    /// The values of a shape and sort, the last first, with what was
    /// found of each.
    fn of(&self, key: (u32, Sort)) -> Vec<(Value, T)> {
        let mut found = Vec::new();
        let mut at = self.last.get(&key).copied();
        while let Some(place) = at {
            let (_, value, held, before) = &self.entries[place as usize];
            found.push((*value, held.clone()));
            at = *before;
        }
        found
    }

    fn push(&mut self, key: (u32, Sort), value: Value, held: T) {
        let before = self.last.get(&key).copied();
        self.last.insert(key, self.entries.len() as u32);
        self.entries.push((key, value, held, before));
    }

    fn truncate(&mut self, length: usize) {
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
    fn new(excluded: Option<Global>) -> Self {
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
    fn sums(&self, polynomial: &Polynomial) -> Option<(Rational, Rational)> {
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
    fn candidates(&self, key: Option<AtomKey>, sort: Sort) -> Vec<usize> {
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
    fn new_atom(&mut self, met: Value, sort: Sort) -> u32 {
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
    fn push_atom(&mut self, atom: (Value, Sort, u32, Value), key: Option<AtomKey>) {
        let place = self.atoms.len() as u32;
        self.atoms.push(atom);
        match key {
            Some(AtomKey::Of(key)) => self.keyed.push((key, atom.1), atom.0, place),
            Some(AtomKey::MetAnUnknown) => self.unkeyed.push(place),
            None => {}
        }
    }

    /// What it read.
    fn reading(self) -> Reading {
        self.reading
    }

    fn new_unknown(&mut self, stands_for: StandsFor) -> u32 {
        let unknown = self.reading.problem.unknowns;
        self.reading.problem.unknowns += 1;
        self.reading.unknowns.push(stands_for);
        self.reading.problem.rational.push(false);
        unknown
    }

    /// A new unknown of the rational sort.
    fn new_rational(&mut self, stands_for: StandsFor) -> u32 {
        let unknown = self.new_unknown(stands_for);
        self.reading.problem.rational[unknown as usize] = true;
        unknown
    }

    fn fact(&mut self, form: Form) {
        self.reading.problem.facts.push(form);
        self.reading.problem.strict.push(false);
        self.reading.facts.push(self.source);
    }

    /// A fact of the rational sort above zero.
    fn strict_fact(&mut self, form: Form) {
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
    fn negated(&self, form: &Form, strict: bool) -> Said {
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
    fn say(&mut self, said: Said) {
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
    fn form(&mut self, polynomial: Polynomial) -> Form {
        self.scaled_form(polynomial).0
    }

    /// The form of a polynomial and the whole number it was multiplied
    /// by: a rational coefficient is made whole by the least common
    /// multiple of the denominators, which keeps the sign of a fact and
    /// whether it is zero.
    fn scaled_form(&mut self, polynomial: Polynomial) -> (Form, Integer) {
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

fn constant(value: Integer) -> Polynomial {
    ratio(Rational::whole(value))
}

/// A rational constant.
fn ratio(value: Rational) -> Polynomial {
    let mut polynomial = Polynomial::default();
    if !value.is_zero() {
        polynomial.insert(Vec::new(), value);
    }
    polynomial
}

/// Whether a polynomial is a constant.
fn is_constant(polynomial: &Polynomial) -> bool {
    polynomial.keys().all(Vec::is_empty)
}

/// A product read linearly: of two polynomials where one is a constant,
/// none otherwise, and the call is an atom.
fn product_by_closed(left: &Polynomial, right: &Polynomial) -> Option<Polynomial> {
    (is_constant(left) || is_constant(right)).then(|| multiplied(left, right))
}

/// The polynomial of an atom of a sort: its unknown, and for the
/// `Integer` the difference of its two.
fn atom_polynomial(unknown: u32, sort: Sort) -> Polynomial {
    match sort {
        Sort::Natural | Sort::Fraction(_) => single(unknown),
        Sort::Integer => {
            let mut difference = single(unknown);
            add(&mut difference, single(unknown + 1), &Integer::from(-1));
            difference
        }
    }
}

fn single(unknown: u32) -> Polynomial {
    let mut polynomial = Polynomial::default();
    polynomial.insert(vec![unknown], Rational::whole(Integer::ONE));
    polynomial
}

fn add(polynomial: &mut Polynomial, other: Polynomial, times: &Integer) {
    let times = Rational::whole(times.clone());
    for (product, coefficient) in other {
        let sum = polynomial.get(&product).map_or_else(
            || coefficient.times(&times),
            |known| known.plus(&coefficient.times(&times)),
        );
        if sum.is_zero() {
            polynomial.remove(&product);
        } else {
            polynomial.insert(product, sum);
        }
    }
}

fn multiplied(left: &Polynomial, right: &Polynomial) -> Polynomial {
    let mut product = Polynomial::default();
    for (one, of_one) in left {
        for (other, of_other) in right {
            let mut factors = one.clone();
            factors.extend_from_slice(other);
            factors.sort_unstable();
            let mut term = Polynomial::default();
            term.insert(factors, of_one.times(of_other));
            add(&mut product, term, &Integer::ONE);
        }
    }
    product
}

/// The tags of the calls read as unknowns.
// tidy(constant): which call a reading made an unknown of, in the key of the calls read
const TRUNCATED: u8 = 0;
const HALF: u8 = 1;
const QUOTIENT: u8 = 2;
const REMAINDER: u8 = 3;
const EXACT_QUOTIENT: u8 = 4;
/// A function read in cases, by its place among them above this
/// (`cases_tag`).
const CASES: u8 = 5;

impl<'s> Converting<'s> {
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
                let met = check.evaluating(|machine, work| machine.force(work, value))?;
                Ok(reader.atoms.iter().any(|&(atom, of, unknown, _)| {
                    atom == met && of == sort && *read == atom_polynomial(unknown, of)
                }))
            };
        // Atoms made one add their coefficients, so the constant of a
        // form and the sum of the coefficients of its atoms are the same
        // whichever atoms are one: each value is read first with no atom
        // compared, and two whose sums differ are not one form.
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
        if let (Some(one), Some(other)) = (unmatched.sums(&one), unmatched.sums(&other))
            && one != other
        {
            return Ok(Some(false));
        }
        let Ok(one) = self.read_number(&mut reader, left, sort)? else {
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
            match self.read_number(&mut apart, right, sort)? {
                Ok(other) if !lone(self, &apart, right, &other)? => {}
                _ => return Ok(None),
            }
        }
        let Ok(other) = self.read_number(&mut reader, right, sort)? else {
            return Ok(None);
        };
        Ok(Some(one == other))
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
        match value {
            Value::Literal(_) => self.is_natural_literal(value),
            Value::Rigid(_) | Value::Constructed(_) => {
                self.evaluating(|machine, work| machine.layer(work, value))
                    .of()
                    .is_some()
                    || self.integer_constructor(value).is_some()
            }
            Value::Neutral(neutral) => matches!(self.linear_operation(neutral), Ok(Some(_))),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_) => false,
        }
    }

    /// The sort a value is read at by conversion, by its head; none where
    /// its head is none the reading reads linearly.
    fn linear_sort(&mut self, reader: &mut Reader, value: Value) -> Result<Option<Sort>, Wrong> {
        let value = self.evaluating(|machine, work| machine.force(work, value))?;
        Ok(match value {
            Value::Literal(_) if self.is_natural_literal(value) => Some(Sort::Natural),
            Value::Rigid(_) | Value::Constructed(_)
                if self
                    .evaluating(|machine, work| machine.layer(work, value))
                    .of()
                    .is_some() =>
            {
                Some(Sort::Natural)
            }
            Value::Rigid(_) | Value::Constructed(_)
                if self.integer_constructor(value).is_some() =>
            {
                Some(Sort::Integer)
            }
            Value::Neutral(neutral) => match self.linear_operation(neutral)? {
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
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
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
        let node = self.state().region()[neutral];
        let Some(_) = node.elimination().and_then(Elimination::arguments) else {
            return Ok(false);
        };
        let global = match (node.head(), node.of()) {
            (Head::Definition(mention), Some(of)) => {
                let below = self.state().region()[of];
                if below.of().is_some() || below.elimination().is_some() {
                    return Ok(false);
                }
                mention.global()
            }
            (Head::Member(rigid), None) => self.state().region()[rigid].global(),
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
    /// read (`luminus_checker_search`, `equality.rs`, the shared terms of
    /// Nelson and Oppen). No for a value of a type that is no number, and
    /// for one that meets an unknown. O(what the reading reads of it).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_as_more_than_an_atom(&mut self, of: Value, value: Value) -> Result<bool, Wrong> {
        let mut reader = Reader::new(None);
        let of = self.weak_head(of)?;
        if self.state().flexible(of).is_some() {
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

    /// A call of an operation conversion reads, with every operand: the
    /// operation and the member of the system it is stated of. Of the
    /// `Natural`, a call the machine computes (`State::computed_call`),
    /// which a check of its own equations does not, or the difference
    /// that holds its proof. O(1).
    fn linear_operation(
        &mut self,
        neutral: crate::value::Neutral,
    ) -> Result<Option<(Operation, Global)>, Wrong> {
        if let Some(call) = self.evaluating(|machine, work| machine.computed_call(work, neutral)) {
            return Ok(match call.computed() {
                Computed::Operation(
                    operation @ (Operation::Sum
                    | Operation::Product { .. }
                    | Operation::SignedDifference { .. }),
                ) => Some((
                    operation,
                    self.evaluating(|machine, work| machine.call_system(work, &call))?,
                )),
                Computed::Operation(_) | Computed::NumberOf(_) => None,
            });
        }
        let node = self.state().region()[neutral];
        let Some(arguments) = node.elimination().and_then(Elimination::arguments) else {
            return Ok(None);
        };
        let global = match (node.head(), node.of()) {
            (Head::Definition(mention), Some(of)) => {
                let below = self.state().region()[of];
                if below.of().is_some() || below.elimination().is_some() {
                    return Ok(None);
                }
                mention.global()
            }
            _ => return Ok(None),
        };
        let Some(Known::Operation { operation, of }) = self.known_name(global) else {
            return Ok(None);
        };
        let of = self.companion(global, of)?;
        let operands = match (operation, self.known_name(of)) {
            // The difference of the `Natural` that holds its proof; the
            // truncated one is a call the machine computes, above.
            (Operation::Difference, Some(Known::Natural)) => 3,
            (Operation::Sum | Operation::Product { .. }, Some(Known::Integer { .. })) => 2,
            (Operation::Negation, Some(Known::Integer { .. })) => 1,
            (Operation::Sum | Operation::Product { .. }, Some(Known::Fraction { .. })) => 2,
            (Operation::Difference, Some(Known::Fraction { signed, .. })) => {
                if signed {
                    2
                } else {
                    3
                }
            }
            (Operation::Negation | Operation::Half, Some(Known::Fraction { .. })) => 1,
            _ => return Ok(None),
        };
        Ok((arguments.count() == operands).then_some((operation, of)))
    }

    /// A value read as a closed integer: whether it is below zero, and
    /// its magnitude; none where it is not closed. O(what the reading
    /// reads).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn closed_integer(
        &mut self,
        value: Value,
    ) -> Result<Option<(bool, Vec<u32>)>, Wrong> {
        let mut reader = Reader::new(None);
        reader.extent = Extent::Linear { opens: true };
        let Ok(read) = self.read_number(&mut reader, value, Sort::Integer)? else {
            return Ok(None);
        };
        Ok(constant_of(&read).and_then(|constant| {
            constant
                .is_whole()
                .then(|| constant.numerator().clone())
                .map(|top| (top.is_negative(), top.magnitude()))
        }))
    }

    /// Whether a factor of a product is closed, each read apart: so a
    /// product conversion reads as an atom has registered no atom of its
    /// own factors, which it would be compared with.
    fn closed_factor(
        &mut self,
        reader: &Reader,
        factors: &[Value],
        sort: Sort,
    ) -> Result<bool, Wrong> {
        for &factor in factors {
            let mut apart = Reader::new(None);
            apart.extent = reader.extent;
            apart.fractions.clone_from(&reader.fractions);
            if let Ok(read) = self.nested(|check| check.read_number(&mut apart, factor, sort))?
                && is_constant(&read)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// How two atoms of a reading compare: as they stand, solving nothing,
    /// for decided arithmetic, where one that waits is not read; for
    /// conversion, as they stand where it opens and as written where it
    /// does not, one that waits being another atom.
    fn atoms_one(&mut self, extent: Extent, left: Value, right: Value) -> Result<Atoms, Wrong> {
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

    /// Reads a hole: the types of its hypotheses, in order, then its goal,
    /// negated. None where the goal is no goal form, or meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_hole(
        &mut self,
        hypotheses: &[Value],
        goal: Value,
    ) -> Result<Option<Reading>, Wrong> {
        let mut held = HeldReading::new();
        for hypothesis in hypotheses {
            self.read_held_hypothesis(&mut held, *hypothesis)?;
        }
        let opened = self.held_goal(goal)?;
        Ok(match self.read_held_goal(&mut held, &opened)? {
            true => Some(held.reader.reading()),
            false => None,
        })
    }

    /// Reads one more hypothesis into a reading kept open, at the next
    /// place: what it states, or nothing where it meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_held_hypothesis(
        &mut self,
        held: &mut HeldReading,
        hypothesis: Value,
    ) -> Result<(), Wrong> {
        let reader = &mut held.reader;
        reader.source = Source::Hypothesis(held.hypotheses);
        held.hypotheses += 1;
        if let Ok(said) = self.proposition(reader, hypothesis)? {
            reader.say(said);
        }
        // A fact over parameters that bounds a `depth` states nothing
        // alone: the walk of a `depth` asks it at each part.
        match self.bounds_depth_over(hypothesis) {
            Ok(true) => {
                reader.depth_facts.push(hypothesis);
                reader.depth_sources.push(reader.source);
            }
            Ok(false) | Err(luminus_work::run::Refusal::Stuck(_)) => {}
            Err(
                luminus_work::run::Refusal::Wrong(wrong)
                | luminus_work::run::Refusal::Differs(wrong, _),
            ) => return Err(wrong),
        }
        Ok(())
    }

    /// A goal opened: the binders of each function type it is, each a new
    /// variable, and the goal under them. A goal read twice into one
    /// reading is opened once, so the second reading meets the values of
    /// the first and reads nothing new of them (`Reader::read`).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn held_goal(&mut self, goal: Value) -> Result<HeldGoal, Wrong> {
        let mut binders = Vec::new();
        let mut result = goal;
        while let Some(Opened {
            binders: more,
            result: under,
        }) = self.goal_function(result)?
        {
            binders.extend(more);
            result = under;
        }
        Ok(HeldGoal { binders, result })
    }

    /// Reads the numbers of an opened goal into a reading kept open and
    /// states nothing of it: what it reads stays, so a goal asked after
    /// reads only its statement. False where it meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_held_terms(
        &mut self,
        held: &mut HeldReading,
        goal: &HeldGoal,
    ) -> Result<bool, Wrong> {
        let reader = &mut held.reader;
        let source = std::mem::replace(&mut reader.source, Source::Goal);
        let mut read = true;
        for binder in &goal.binders {
            if self.proposition(reader, *binder)?.is_err() {
                read = false;
                break;
            }
        }
        if read {
            reader.goal = true;
            read = self.proposition(reader, goal.result)?.is_ok();
            reader.goal = false;
        }
        reader.source = source;
        Ok(read)
    }

    /// States an opened goal into a reading kept open: the binders of its
    /// function types as hypotheses read after every other, and its
    /// result negated. False where the goal is no goal form, or meets an
    /// unknown; what it stated is then taken back by whoever marked the
    /// reading before (`HeldReading::back`).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_held_goal(
        &mut self,
        held: &mut HeldReading,
        goal: &HeldGoal,
    ) -> Result<bool, Wrong> {
        let reader = &mut held.reader;
        reader.source = Source::Goal;
        for binder in &goal.binders {
            match self.proposition(reader, *binder)? {
                Ok(said) => reader.say(said),
                Err(Unread) => return Ok(false),
            }
        }
        reader.goal = true;
        let said = match self.proposition(reader, goal.result)? {
            Ok(said) => facts_of(said),
            Err(Unread) => {
                reader.goal = false;
                return Ok(false);
            }
        };
        reader.goal = false;
        match said {
            Said::Facts(forms) => match forms.as_slice() {
                [form] => {
                    let negated = reader.negated(form, false);
                    reader.say(negated);
                }
                [one, other] if *other == one.negated() => {
                    reader.say(Said::Difference(one.clone()))
                }
                // A guarded fact names the integer sort alone.
                _ if forms
                    .iter()
                    .any(|form| reader.reading.problem.of_rationals(form)) =>
                {
                    return Ok(false);
                }
                _ => reader.say(Said::Guarded(Guarded {
                    guards: forms,
                    terms: vec![Form::constant(Integer::from(-1))],
                })),
            },
            Said::Strict(forms) => match forms.as_slice() {
                [form] => {
                    let negated = reader.negated(form, true);
                    reader.say(negated);
                }
                _ => return Ok(false),
            },
            // Each reading of one proposition is negated.
            Said::Same(each) => {
                let mut read = false;
                for said in each {
                    let negated = match said {
                        Said::Facts(forms) if forms.len() == 1 => reader.negated(&forms[0], false),
                        Said::Strict(forms) if forms.len() == 1 => reader.negated(&forms[0], true),
                        Said::Facts(_)
                        | Said::Strict(_)
                        | Said::Difference(_)
                        | Said::Guarded(_)
                        | Said::Empty
                        | Said::Holds
                        | Said::All(_)
                        | Said::Same(_)
                        | Said::Nothing => continue,
                    };
                    reader.say(negated);
                    read = true;
                }
                if !read {
                    return Ok(false);
                }
            }
            Said::Empty => {}
            Said::Difference(_) | Said::Guarded(_) | Said::All(_) | Said::Holds | Said::Nothing => {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A value of a number type as a form, read into a reading kept
    /// open and stated nowhere, at the sort its type is read at as an
    /// equation of the type reads it (a fraction type only where its one
    /// spelling is). None where the type is no number type the reading
    /// reads, or the value meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_held_number(
        &mut self,
        held: &mut HeldReading,
        of: Value,
        value: Value,
    ) -> Result<Option<Form>, Wrong> {
        let reader = &mut held.reader;
        let of = self.weak_head(of)?;
        if self.state().flexible(of).is_some() {
            return Ok(None);
        }
        let read = self.weak_head(of)?.as_it_stands();
        let sort = match self.known_head_of(read) {
            Some(Known::Natural) => Sort::Natural,
            Some(Known::Integer { .. }) => Sort::Integer,
            _ => match self.fraction_sort(reader, of)? {
                Some(sort) if reader.fractions[sort as usize].one_spelling => Sort::Fraction(sort),
                _ => return Ok(None),
            },
        };
        let source = std::mem::replace(&mut reader.source, Source::Goal);
        let read = self.read_number(reader, value, sort);
        reader.source = source;
        Ok(match read? {
            Ok(polynomial) => Some(reader.form(polynomial)),
            Err(Unread) => None,
        })
    }

    /// What one proposition says as a hypothesis of a hole, read alone:
    /// the problem of its facts, with no goal. None where it meets an
    /// unknown of whoever runs the rules.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn read_fact(&mut self, proposition: Value) -> Result<Option<Reading>, Wrong> {
        let mut reader = Reader::new(None);
        reader.source = Source::Hypothesis(0);
        match self.proposition(&mut reader, proposition)? {
            Ok(said) => reader.say(said),
            Err(Unread) => return Ok(None),
        }
        Ok(Some(reader.reading()))
    }

    /// What a hypothesis says of two values of one type, for the
    /// hypotheses the checker makes through a view (`language/proofs.md`,
    /// Hypotheses the checker makes, group 1) and for a niche: an `Equal`,
    /// its negation, or the negation of that, with the type and the two
    /// sides. None for any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn relation(&mut self, type_: Value) -> Result<Option<Related>, Wrong> {
        let mut negations = 0;
        let mut at = type_;
        loop {
            let read = self.weak_head(at)?.as_it_stands();
            if let Some(equality) = self.equality_read(read) {
                let relation = match negations {
                    0 => Relation::Equal,
                    1 => Relation::Differ,
                    2 => Relation::NotDiffer,
                    _ => return Ok(None),
                };
                return Ok(Some(Related {
                    relation,
                    of: equality.of,
                    left: equality.left,
                    right: equality.right,
                }));
            }
            match self.negated(at)? {
                Some(inner) if negations < 2 => {
                    negations += 1;
                    at = inner;
                }
                _ => return Ok(None),
            }
        }
    }

    /// `P` of a function type from one `P` to `Empty`.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn negated(&mut self, type_: Value) -> Result<Option<Value>, Wrong> {
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() != 1 {
            return Ok(None);
        }
        let binder = self.parameter(&telescope)?;
        self.bind(&mut telescope)?;
        let result = self.result(&telescope)?;
        let Some(node) = self
            .weak_head(result)?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            return Ok(None);
        };
        Ok(matches!(self.known_name(node.global()), Some(Known::Empty)).then_some(binder))
    }

    /// The binders and the result of a goal that is a function type to a
    /// goal, each binder a new variable. None for any other type.
    fn goal_function(&mut self, goal: Value) -> Result<Option<Opened>, Wrong> {
        let mut opened: Option<Opened> = None;
        self.goal_head(
            goal,
            &mut |check, function| {
                if opened.is_some() {
                    return Ok::<_, Wrong>(None);
                }
                let Some(closure) = function.as_it_stands().function_type() else {
                    return Ok(None);
                };
                let mut telescope = check.telescope_of(closure)?;
                let mut binders = Vec::with_capacity(telescope.count() as usize);
                for _ in 0..telescope.count() {
                    binders.push(check.parameter(&telescope)?);
                    check.bind(&mut telescope)?;
                }
                let result = check.result(&telescope)?;
                opened = Some(Opened { binders, result });
                // The first function type is the goal's: what is under it
                // is read as its result.
                Ok(None)
            },
            &mut |check, head| Ok(check.is_goal_form(head)?.then_some(())),
        )?;
        Ok(opened)
    }

    /// Whether a value, as it stands, has the head of a goal form.
    fn is_goal_form(&mut self, value: Value) -> Result<bool, Wrong> {
        if let Some(neutral) = value.as_it_stands().neutral()
            && let Some(call) =
                self.evaluating(|machine, work| machine.computed_call(work, neutral))
        {
            return Ok(matches!(
                call.computed(),
                Computed::Operation(Operation::LessOrEqual { .. })
            ));
        }
        if let Some(node) = value.as_it_stands().member_applied(self.state().region()) {
            return Ok(matches!(
                self.known_name(node.global()),
                Some(Known::Equal { .. } | Known::Empty)
            ));
        }
        Ok(false)
    }

    /// What a proposition says, read by its head.
    fn proposition(
        &mut self,
        reader: &mut Reader,
        type_: Value,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let read = self.goal_head(type_, &mut |_, _| Ok(None), &mut |check, value| {
            check.state_mut().step()?;
            check.said_at(reader, value)
        })?;
        Ok(match read {
            GoalHead::Stopped(said, _) => said,
            GoalHead::Waits(_) => Err(Unread),
            GoalHead::Result(_) => Ok(Said::Nothing),
        })
    }

    /// What a proposition read to a head says there: an order, `Empty`,
    /// `Unit`, an equation, a guarded fact, or the facts of a record of
    /// propositions. None at any other head, which is opened a step.
    fn said_at(
        &mut self,
        reader: &mut Reader,
        value: Value,
    ) -> Result<Option<Result<Said, Unread>>, Wrong> {
        match value {
            Value::Neutral(neutral) => {
                if let Some(said) = self.fraction_order(reader, neutral)? {
                    return Ok(Some(said));
                }
                if let Some(call) =
                    self.evaluating(|machine, work| machine.computed_call(work, neutral))
                    && matches!(
                        call.computed(),
                        Computed::Operation(Operation::LessOrEqual { .. })
                    )
                {
                    let (low, high) = (
                        self.state().operand(&call, 0)?,
                        self.state().operand(&call, 1)?,
                    );
                    let low = match self.read_number(reader, low, Sort::Natural)? {
                        Ok(low) => low,
                        Err(unread) => return Ok(Some(Err(unread))),
                    };
                    let mut high = match self.read_number(reader, high, Sort::Natural)? {
                        Ok(high) => high,
                        Err(unread) => return Ok(Some(Err(unread))),
                    };
                    add(&mut high, low, &Integer::from(-1));
                    return Ok(Some(Ok(Said::Facts(vec![reader.form(high)]))));
                }
                if let Some((Operation::LessOrEqual { .. }, Sort::Integer, operands)) =
                    self.operation_call(reader, neutral)?
                {
                    let low = match self.read_number(reader, operands[0], Sort::Integer)? {
                        Ok(low) => low,
                        Err(unread) => return Ok(Some(Err(unread))),
                    };
                    let mut high = match self.read_number(reader, operands[1], Sort::Integer)? {
                        Ok(high) => high,
                        Err(unread) => return Ok(Some(Err(unread))),
                    };
                    add(&mut high, low, &Integer::from(-1));
                    return Ok(Some(Ok(Said::Facts(vec![reader.form(high)]))));
                }
            }
            Value::Rigid(rigid) => {
                let node = self.state().region()[rigid];
                match self.known_name(node.global()) {
                    Some(Known::Empty) => return Ok(Some(Ok(Said::Empty))),
                    Some(Known::Unit) => return Ok(Some(Ok(Said::Holds))),
                    Some(Known::Equal { .. }) => return self.equation(reader, value).map(Some),
                    _ => {}
                }
            }
            Value::FunctionType(closure) => return self.guarded_fact(reader, closure).map(Some),
            Value::Sort(..)
            | Value::Constructed(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => {}
        }
        if !(value.as_it_stands().tuple_type().is_some()
            || value
                .as_it_stands()
                .member_applied(self.state().region())
                .is_some())
        {
            return Ok(None);
        }
        let type_ = self.weak_head(value)?;
        let Some(record) = self.record_read(type_.as_it_stands())? else {
            return Ok(None);
        };
        let Some(mut telescope) = record.telescope else {
            return Ok(None);
        };
        let Some(constructor) = record.constructor else {
            return self.read_fields(reader, &mut telescope).map(Some);
        };
        let constructor = constructor.global();
        for &(other, before) in &reader.records {
            if self.state().same_global(other, constructor)
                && self.converts_as_it_stands(before, type_)?
            {
                return Ok(Some(Ok(Said::Nothing)));
            }
        }
        reader.records.push((constructor, type_));
        let said = self.read_fields(reader, &mut telescope);
        reader.records.pop();
        said.map(Some)
    }

    /// What the fields of a record of propositions say, each under a new
    /// variable for those before it: all of it.
    fn read_fields(
        &mut self,
        reader: &mut Reader,
        telescope: &mut crate::types::telescope::Telescope,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let mut each = Vec::new();
        while telescope.given() < telescope.count() {
            let field = self.parameter(telescope)?;
            match self.nested(|check| check.proposition(reader, field))? {
                Ok(said) => each.push(said),
                Err(unread) => return Ok(Err(unread)),
            }
            self.bind(telescope)?;
        }
        Ok(Ok(Said::All(each)))
    }

    /// What an `Equal` says: two facts at the `Natural` or the
    /// `Integer`, and nothing at any other type.
    fn equation(
        &mut self,
        reader: &mut Reader,
        type_: Value,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let read = self.weak_head(type_)?.as_it_stands();
        let Some(equality) = self.equality_read(read) else {
            return Ok(Ok(Said::Nothing));
        };
        let of = self.weak_head(equality.of)?;
        if self.state().flexible(of).is_some() {
            return Ok(Err(Unread));
        }
        let read = self.weak_head(of)?.as_it_stands();
        let sort = match self.known_head_of(read) {
            Some(Known::Natural) => Sort::Natural,
            Some(Known::Integer { .. }) => Sort::Integer,
            // A fraction type: two values of one ratio are one only by
            // their one spelling.
            _ => match self.fraction_sort(reader, of)? {
                Some(sort) if !reader.goal || reader.fractions[sort as usize].one_spelling => {
                    Sort::Fraction(sort)
                }
                _ => return Ok(Ok(Said::Nothing)),
            },
        };
        let mut left = match self.read_number(reader, equality.left, sort)? {
            Ok(left) => left,
            Err(unread) => return Ok(Err(unread)),
        };
        let right = match self.read_number(reader, equality.right, sort)? {
            Ok(right) => right,
            Err(unread) => return Ok(Err(unread)),
        };
        add(&mut left, right, &Integer::from(-1));
        let form = reader.form(left);
        Ok(Ok(Said::Facts(vec![form.negated(), form])))
    }

    /// What a function type says: where its binders are facts, a guarded
    /// fact whose terms are what its result says; to `Empty` from one
    /// fact, that fact's negation, and from one `Equal`, a difference.
    fn guarded_fact(
        &mut self,
        reader: &mut Reader,
        closure: crate::value::Closure,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let mut telescope = self.telescope_of(closure)?;
        let mut guards = Vec::new();
        let mut strict = Vec::new();
        let mut differences = Vec::new();
        for _ in 0..telescope.count() {
            let binder = self.parameter(&telescope)?;
            match self
                .nested(|check| check.proposition(reader, binder))?
                .map(facts_of)
                .map(crossed)
            {
                Ok(Said::Facts(forms)) => guards.extend(forms),
                Ok(Said::Strict(forms)) => strict.extend(forms),
                Ok(Said::Difference(form)) => differences.push(form),
                Ok(_) => return Ok(Ok(Said::Nothing)),
                Err(unread) => return Ok(Err(unread)),
            }
            self.bind(&mut telescope)?;
        }
        // A strict fact is a guard of nothing: its negation alone is read.
        if !strict.is_empty() {
            let result = self.result(&telescope)?;
            let said = match self.nested(|check| check.proposition(reader, result))? {
                Ok(said) => facts_of(said),
                Err(unread) => return Ok(Err(unread)),
            };
            return Ok(Ok(match (said, guards.as_slice(), strict.as_slice()) {
                (Said::Empty, [], [fact]) => reader.negated(fact, true),
                _ => Said::Nothing,
            }));
        }
        // A guarded fact names the integer sort alone.
        if guards
            .iter()
            .any(|guard| reader.reading.problem.of_rationals(guard))
        {
            let result = self.result(&telescope)?;
            let said = match self.nested(|check| check.proposition(reader, result))? {
                Ok(said) => facts_of(said),
                Err(unread) => return Ok(Err(unread)),
            };
            return Ok(Ok(match (said, guards.as_slice()) {
                (Said::Empty, [fact]) => reader.negated(fact, false),
                (Said::Empty, [one, other]) if *other == one.negated() => {
                    Said::Difference(one.clone())
                }
                _ => Said::Nothing,
            }));
        }
        let result = self.result(&telescope)?;
        let said = match self.nested(|check| check.proposition(reader, result))? {
            Ok(said) => crossed(facts_of(said)),
            Err(unread) => return Ok(Err(unread)),
        };
        Ok(Ok(
            match (said, guards.as_slice(), differences.as_slice()) {
                // A negation of a negation of a difference.
                (Said::Empty, [], [difference]) => {
                    Said::Facts(vec![difference.clone(), difference.negated()])
                }
                (_, _, [_, ..]) => Said::Nothing,
                (Said::Empty, [fact], []) => Said::Facts(vec![negation(fact)]),
                (Said::Empty, [one, other], []) if *other == one.negated() => {
                    Said::Difference(one.clone())
                }
                (Said::Empty, [], []) => Said::Empty,
                (Said::Empty, _, []) => Said::Guarded(Guarded {
                    guards,
                    terms: vec![Form::constant(Integer::from(-1))],
                }),
                (Said::Facts(terms), [], []) => Said::Facts(terms),
                // A guarded fact names the integer sort alone.
                (Said::Facts(terms), _, [])
                    if terms
                        .iter()
                        .any(|term| reader.reading.problem.of_rationals(term)) =>
                {
                    Said::Nothing
                }
                (Said::Facts(terms), _, []) => Said::Guarded(Guarded { guards, terms }),
                _ => Said::Nothing,
            },
        ))
    }

    /// A call, with every operand, of a member stated to be a function
    /// of the `Integer` read by its rule, but the member whose statement
    /// is checked. O(1).
    fn operation_call(
        &mut self,
        reader: &Reader,
        neutral: crate::value::Neutral,
    ) -> Result<Option<OperationCall>, Wrong> {
        let Some((global, operands)) = self.defined_call(reader, neutral)? else {
            return Ok(None);
        };
        let Some(Known::Operation { operation, of }) = self.known_name(global) else {
            return Ok(None);
        };
        let of = self.companion(global, of)?;
        let system = match self.known_name(of) {
            Some(Known::Natural) => Sort::Natural,
            Some(Known::Integer { .. }) => Sort::Integer,
            _ => return Ok(None),
        };
        match sorts(operation, system) {
            Some(sorts) if sorts.len() + proofs(operation, system) == operands.len() => {
                let mut operands = operands;
                operands.truncate(sorts.len());
                Ok(Some((operation, system, operands)))
            }
            _ => Ok(None),
        }
    }

    /// A call of a definition at its operands, but of the member whose
    /// statement is checked. O(the operands).
    fn defined_call(
        &mut self,
        reader: &Reader,
        neutral: crate::value::Neutral,
    ) -> Result<Option<(Global, Vec<Value>)>, Wrong> {
        let node = self.state().region()[neutral];
        let Some(arguments) = node.elimination().and_then(Elimination::arguments) else {
            return Ok(None);
        };
        let global = match (node.head(), node.of()) {
            (Head::Definition(mention), Some(of)) => {
                let below = self.state().region()[of];
                if below.of().is_some() || below.elimination().is_some() {
                    return Ok(None);
                }
                mention.global()
            }
            _ => return Ok(None),
        };
        if reader
            .excluded
            .is_some_and(|excluded| self.state().same_global(excluded, global))
        {
            return Ok(None);
        }
        let operands = (0..arguments.count())
            .map(|position| {
                self.state()
                    .region()
                    .argument(arguments, position)
                    .ok_or(Wrong::malformed())
            })
            .collect::<Result<_, _>>()?;
        Ok(Some((global, operands)))
    }

    /// The fraction type a type is, as a sort of the reading: met once,
    /// with the laws the block in work states its holes read of it
    /// (`Check::stated_mention`). None for another type. O(the fractions met).
    fn fraction_sort(&mut self, reader: &mut Reader, type_: Value) -> Result<Option<u32>, Wrong> {
        let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            return Ok(None);
        };
        self.fraction_sort_of(reader, node.global())
    }

    /// The fraction type of a former a reading met, as `fraction_sort`.
    fn fraction_sort_of(
        &mut self,
        reader: &mut Reader,
        former: Global,
    ) -> Result<Option<u32>, Wrong> {
        for (place, met) in reader.fractions.iter().enumerate() {
            if self.state().same_global(met.former, former) {
                return Ok(Some(place as u32));
            }
        }
        // The member stated `Fraction` of it that the block states it
        // read.
        let Some(block) = self.state().block_of(former) else {
            return Ok(None);
        };
        let Some((fraction, _)) =
            self.stated_mention(Stating::Fraction, Some((block, former.member())))?
        else {
            return Ok(None);
        };
        let Some((_, top, bottom, signed)) = self.fraction_parts(fraction)? else {
            return Ok(None);
        };
        let block = self.state().block_of(fraction);
        let law = |check: &mut Self, kind| -> Result<Option<FractionLaw>, Wrong> {
            let Some(block) = block else {
                return Ok(None);
            };
            Ok(
                match check.stated_mention(Stating::Law(kind), Some((block, fraction.member())))? {
                    Some((law, _)) => match check.known_name(law) {
                        Some(Known::FractionLaw { law, .. }) => Some(law),
                        _ => None,
                    },
                    None => None,
                },
            )
        };
        let bottom_positive = law(self, LawKind::BottomPositive)?.is_some();
        let top_positive = bottom_positive && law(self, LawKind::TopPositive)?.is_some();
        let functions = bottom_positive
            && match law(self, LawKind::KeepsRatio)? {
                Some(FractionLaw::KeepsRatio { above }) => !above || top_positive,
                _ => false,
            };
        let one_spelling = bottom_positive && law(self, LawKind::OneSpelling)?.is_some();
        reader.fractions.push(FractionSort {
            former,
            fraction,
            top,
            bottom,
            signed,
            bottom_positive,
            top_positive,
            functions,
            one_spelling,
        });
        Ok(Some((reader.fractions.len() - 1) as u32))
    }

    /// An order of a fraction type at two values, where its bottoms are
    /// above zero: the difference of the two, at least or above zero.
    // tidy(decides opened_value): an operand of an order of a fraction type read as a number
    fn fraction_order(
        &mut self,
        reader: &mut Reader,
        neutral: crate::value::Neutral,
    ) -> Result<Option<Result<Said, Unread>>, Wrong> {
        let Some((global, operands)) = self.defined_call(reader, neutral)? else {
            return Ok(None);
        };
        let (strict, of) = match self.known_name(global) {
            Some(Known::Operation {
                operation: Operation::Less,
                of,
            }) => (true, of),
            Some(Known::Operation {
                operation: Operation::LessOrEqual { .. },
                of,
            }) => (false, of),
            _ => return Ok(None),
        };
        let [low, high] = operands[..] else {
            return Ok(None);
        };
        let of = self.companion(global, of)?;
        let Some((former, ..)) = self.fraction_parts(of)? else {
            return Ok(None);
        };
        let type_ = Value::Rigid(self.state_mut().bare(former)?);
        let Some(sort) = self.fraction_sort(reader, type_)? else {
            return Ok(None);
        };
        if !self
            .state()
            .same_global(reader.fractions[sort as usize].fraction, of)
        {
            return Ok(None);
        }
        if !reader.fractions[sort as usize].bottom_positive {
            return Ok(None);
        }
        let low = match self.read_fraction(reader, low, sort)? {
            Ok(low) => low,
            Err(unread) => return Ok(Some(Err(unread))),
        };
        let mut high = match self.read_fraction(reader, high, sort)? {
            Ok(high) => high,
            Err(unread) => return Ok(Some(Err(unread))),
        };
        add(&mut high, low, &Integer::from(-1));
        let form = reader.form(high);
        let rational = if strict {
            Said::Strict(vec![form])
        } else {
            Said::Facts(vec![form])
        };
        // What its definition says of the cross products, which the
        // statement of the order shows to say the same.
        let crossed = match self.opened_value(Value::Neutral(neutral))? {
            Some(next) => {
                let next = self.evaluating(|machine, work| machine.force(work, next))?;
                self.nested(|check| check.proposition(reader, next))?
            }
            None => Ok(Said::Nothing),
        };
        Ok(Some(Ok(match crossed {
            Ok(crossed) => Said::Same(vec![rational, facts_of(crossed)]),
            Err(Unread) => rational,
        })))
    }

    /// A value of a fraction type as a polynomial over unknowns of the
    /// rational sort: a function of it by its rule, where the ratio of
    /// `fraction` is read; a value written with a constructor whose top
    /// and bottom compute to closed numbers, their ratio, a new unknown
    /// `c` with `bottom · c = top`; and an atom otherwise, above zero
    /// where every top is.
    fn read_fraction(
        &mut self,
        reader: &mut Reader,
        value: Value,
        sort: u32,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        self.state_mut().step()?;
        let fraction = reader.fractions[sort as usize];
        let met = self.evaluating(|machine, work| machine.force(work, value))?;
        if self.state().flexible(met).is_some() {
            return Ok(Err(Unread));
        }
        if let Some(neutral) = met.as_it_stands().neutral()
            && let Some((global, operands)) = self.defined_call(reader, neutral)?
            && let Some(Known::Operation {
                operation: function,
                of,
            }) = self.known_name(global)
            && let of = self.companion(global, of)?
            && self.state().same_global(of, fraction.fraction)
            && arity(function, fraction.signed) == Some(operands.len())
            // A negation keeps the bottom, and reads no ratio `fraction`
            // keeps; every other function does.
            && (fraction.functions
                || (function == Operation::Negation && fraction.bottom_positive))
            // A quotient and an inverse read the top of the divisor above
            // zero, but a quotient that is given its divisor is not zero;
            // an inverse of a type with a sign is read inside such a
            // quotient alone.
            && match function {
                // Conversion reads no quotient and no inverse: each is a
                // new unknown with what it states.
                Operation::Quotient | Operation::Inverse if reader.extent != Extent::Whole => false,
                Operation::Quotient => fraction.top_positive || fraction.signed,
                Operation::Inverse => fraction.top_positive,
                Operation::Sum | Operation::Difference | Operation::SignedDifference { .. } | Operation::Negation | Operation::Product { .. } | Operation::Half | Operation::Remainder | Operation::FlooredQuotient | Operation::Modulo | Operation::Minimum | Operation::Maximum | Operation::PowerOfTwo { .. } | Operation::QuotientCount | Operation::RemainderCount | Operation::LessOrEqual { .. } | Operation::Less => true,
            }
        {
            if reader.extent != Extent::Whole
                && matches!(function, Operation::Product { .. })
                && !self.closed_factor(reader, &operands, Sort::Fraction(sort))?
            {
                return self.fraction_atom(reader, met, sort);
            }
            let mut read = Vec::with_capacity(operands.len());
            // The proof a quotient is given is no number.
            let numbers = operands.len().min(2);
            for operand in operands.into_iter().take(numbers) {
                match self.nested(|check| check.read_fraction(reader, operand, sort))? {
                    Ok(polynomial) => read.push(polynomial),
                    Err(unread) => return Ok(Err(unread)),
                }
            }
            return Ok(Ok(match function {
                Operation::Sum => {
                    let mut sum = read[0].clone();
                    add(&mut sum, read[1].clone(), &Integer::ONE);
                    sum
                }
                Operation::Product { .. } if reader.extent != Extent::Whole => {
                    match product_by_closed(&read[0], &read[1]) {
                        Some(product) => product,
                        None => return self.fraction_atom(reader, met, sort),
                    }
                }
                Operation::Product { .. } => multiplied(&read[0], &read[1]),
                Operation::Inverse => {
                    let one = constant(Integer::ONE);
                    inverse_of(reader, &one, &read[0], true)
                }
                // Given its divisor is not zero: `q` with `q · y = x`.
                Operation::Quotient if fraction.signed => {
                    inverse_of(reader, &read[0], &read[1], false)
                }
                Operation::Quotient => inverse_of(reader, &read[0], &read[1], true),
                Operation::Negation => {
                    let mut negation = constant(Integer::ZERO);
                    add(&mut negation, read[0].clone(), &Integer::from(-1));
                    negation
                }
                Operation::Difference => {
                    let mut difference = read[0].clone();
                    add(&mut difference, read[1].clone(), &Integer::from(-1));
                    difference
                }
                Operation::Half => multiplied(
                    &read[0],
                    &ratio(Rational::new(Integer::ONE, Integer::from(2))),
                ),
                // `arity` reads no other.
                Operation::SignedDifference { .. }
                | Operation::Remainder
                | Operation::FlooredQuotient
                | Operation::Modulo
                | Operation::Minimum
                | Operation::Maximum
                | Operation::PowerOfTwo { .. }
                | Operation::QuotientCount
                | Operation::RemainderCount
                | Operation::LessOrEqual { .. }
                | Operation::Less => return Ok(Err(Unread)),
            }));
        }
        // A value written with a constructor, of a closed ratio.
        let weak = self.weak_head(met)?;

        if fraction.bottom_positive
            && weak
                .as_it_stands()
                .constructor_applied(self.state().region())
                .is_some()
        {
            let number = if fraction.signed {
                Sort::Integer
            } else {
                Sort::Natural
            };
            let top = self.member_called(fraction.top, &[weak])?;
            let bottom = self.member_called(fraction.bottom, &[weak])?;
            // A closed ratio: the top and the bottom computed to numbers.
            let top_closed = self.nested(|check| check.closed_integer(top))?;
            let bottom_closed = self.nested(|check| check.closed_integer(bottom))?;
            if let (Some((negative, top)), Some((false, bottom))) = (top_closed, bottom_closed)
                && !bottom.is_empty()
            {
                let mut top = Integer::from_natural(&top);
                if negative {
                    top = top.negated();
                }
                let bottom = Integer::from_natural(&bottom);
                return Ok(Ok(ratio(Rational::new(top, bottom))));
            }
            let top = self.nested(|check| check.read_number(reader, top, number))?;
            let bottom = self.nested(|check| check.read_number(reader, bottom, Sort::Natural))?;
            if let (Ok(top), Ok(bottom)) = (top, bottom)
                && let Some(field) = self.fraction_field(reader, weak, fraction, &top, &bottom)?
            {
                return Ok(Ok(field));
            }
        }
        self.fraction_atom(reader, met, sort)
    }

    /// A value of a fraction type as an atom: the value as it was met,
    /// above zero where every top is.
    fn fraction_atom(
        &mut self,
        reader: &mut Reader,
        met: Value,
        sort: u32,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        let fraction = reader.fractions[sort as usize];
        let shape = self
            .evaluating(|machine, work| machine.shape_number(work, &mut reader.atom_shapes, met))?;
        if reader.identifies
            && let Some(unknown) =
                self.found_by_shape(&reader.atoms_met, (shape, Sort::Fraction(sort)), met)?
        {
            return Ok(Ok(single(unknown)));
        }
        let key = match reader.extent {
            Extent::Whole => Some(self.atom_key(&mut reader.keys, met)?),
            Extent::Linear { .. } => None,
        };
        let candidates = if reader.identifies {
            reader.candidates(key, Sort::Fraction(sort))
        } else {
            Vec::new()
        };
        for place in candidates {
            let (atom, _, unknown, _) = reader.atoms[place];
            match self.atoms_one(reader.extent, atom, met)? {
                Atoms::One => {
                    reader
                        .atoms_met
                        .push((shape, Sort::Fraction(sort)), met, unknown);
                    return Ok(Ok(single(unknown)));
                }
                Atoms::Waits => return Ok(Err(Unread)),
                Atoms::Two => {}
            }
        }
        let unknown = reader.new_rational(StandsFor::Fraction(met));
        reader.push_atom((met, Sort::Fraction(sort), unknown, met), key);
        reader
            .atoms_met
            .push((shape, Sort::Fraction(sort)), met, unknown);
        if fraction.top_positive {
            reader.positive.push(unknown);
            let source = std::mem::replace(&mut reader.source, Source::Made);
            reader.strict_fact(Form::of(Integer::ZERO, vec![(unknown, Integer::ONE)]));
            reader.source = source;
        }
        Ok(Ok(single(unknown)))
    }

    /// A value written with a constructor whose top and bottom computed
    /// to those of a field of another fraction type, or to their
    /// negation and those: the value is that field's, or its negation, as
    /// `.Positive(p)` and `.Negative(p)` of a rational are the part `p`.
    /// None where no field is so. O(the fields, each read once).
    fn fraction_field(
        &mut self,
        reader: &mut Reader,
        value: Value,
        fraction: FractionSort,
        top: &Polynomial,
        bottom: &Polynomial,
    ) -> Result<Option<Polynomial>, Wrong> {
        let Some(written) = self.evaluating(|machine, work| machine.constructor_of(work, value))?
        else {
            return Ok(None);
        };
        let former = self.state_mut().bare(fraction.former)?;
        let former = self.state().region()[former];
        let (Some(mut telescope), _) = self.fields_of(former, written.mention())? else {
            return Ok(None);
        };
        let given = written.fields();
        let (top, bottom) = (reader.form(top.clone()), reader.form(bottom.clone()));
        for position in 0..given.count() {
            let field_type = self.parameter(&telescope)?;
            let field = self
                .state()
                .region()
                .argument(given, position)
                .ok_or(Wrong::malformed())?;
            if self.give(&mut telescope, field).is_err() {
                return Ok(None);
            }
            let Some(other) = self.fraction_sort(reader, field_type)? else {
                continue;
            };
            let other_sort = reader.fractions[other as usize];
            if self.state().same_global(other_sort.former, fraction.former)
                || !other_sort.bottom_positive
            {
                continue;
            }
            let number = if other_sort.signed {
                Sort::Integer
            } else {
                Sort::Natural
            };
            let field_top = self.member_called(other_sort.top, &[field])?;
            let field_bottom = self.member_called(other_sort.bottom, &[field])?;
            let (Ok(field_top), Ok(field_bottom)) = (
                self.nested(|check| check.read_number(reader, field_top, number))?,
                self.nested(|check| check.read_number(reader, field_bottom, Sort::Natural))?,
            ) else {
                continue;
            };
            let (field_top, field_bottom) = (reader.form(field_top), reader.form(field_bottom));
            if field_bottom != bottom {
                continue;
            }
            let negated = if field_top == top {
                false
            } else if field_top.negated() == top {
                true
            } else {
                continue;
            };
            let Ok(mut read) = self.nested(|check| check.read_fraction(reader, field, other))?
            else {
                return Ok(None);
            };
            if negated {
                let mut negation = constant(Integer::ZERO);
                add(&mut negation, read, &Integer::from(-1));
                read = negation;
            }
            return Ok(Some(read));
        }
        Ok(None)
    }

    /// A member called at values.
    fn member_called(&mut self, member: Global, values: &[Value]) -> Result<Value, Wrong> {
        let function = self.state_mut().defined(member)?;
        let arguments = self.state_mut().run_of(values);
        Ok(self.evaluating(|machine, work| machine.applied(work, function, arguments))?)
    }

    /// Whether a member computes what a function read by its rule is: at
    /// each operand of the `Integer` `.NonNegative(n)` or `.Negative(n)`,
    /// and of the `Natural` `.Zero` or `.Successor(n)`, `n` a new
    /// variable, its call, opened through its definition and read without
    /// its own rule, is the polynomial the rule gives of the operands, or
    /// for the order the fact. Every number is one of the two, so these
    /// cases fix the function; where the operands are constructors their
    /// signs are known, and the rule is one polynomial. O(the cases, each
    /// a reading).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn stated_by_reading(
        &mut self,
        global: Global,
        operation: Operation,
        number: Global,
    ) -> Result<bool, Wrong> {
        // The `Integer` with its `Natural`, or the `Natural` alone.
        let (natural, integer, system) = match self.known_name(number) {
            Some(Known::Integer { natural }) => match self.companion(number, natural) {
                Ok(natural) => (natural, number, Sort::Integer),
                Err(_) => return Ok(false),
            },
            Some(Known::Natural) => (number, number, Sort::Natural),
            _ => return Ok(false),
        };
        if (operation, system) == (Operation::Difference, Sort::Natural) {
            return self.stated_guarded_difference(global, natural);
        }
        let Some(sorts) = sorts(operation, system) else {
            return Ok(false);
        };
        let integer = self.state_mut().bare(integer)?;
        let natural = self.state_mut().bare(natural)?;
        for case in 0..1u32 << sorts.len() {
            let mut reader = Reader::new(Some(global));
            let mut values = Vec::with_capacity(sorts.len());
            let mut read = Vec::with_capacity(sorts.len());
            for (position, sort) in sorts.iter().enumerate() {
                // The first constructor of its sort where the bit of the
                // position is clear, the second where it is set.
                let second = (case >> position) & 1 == 1;
                // Each constructor but zero has one field, a `Natural`.
                let (former, constructor, field) = match (sort, second) {
                    (Sort::Natural, false) => (natural, NaturalForm::Zero.number(), false),
                    (Sort::Natural, true) => (natural, NaturalForm::Successor.number(), true),
                    (_, false) => (integer, IntegerForm::NonNegative.number(), true),
                    (_, true) => (integer, IntegerForm::Negative.number(), true),
                };
                let arguments = if field {
                    let variable =
                        Value::from(self.state_mut().values().local(Value::Rigid(natural)));
                    self.state_mut().run_of(&[variable])
                } else {
                    self.state_mut().run_of(&[])
                };
                let former = self.state().region()[former];
                let value = self.evaluating(|machine, work| {
                    machine.constructed(work, former, constructor, arguments)
                })?;
                match self.read_number(&mut reader, value, *sort)? {
                    Ok(polynomial) => read.push(polynomial),
                    Err(Unread) => return Ok(false),
                }
                values.push(value);
            }
            let member = self.state_mut().defined(global)?;
            let arguments = self.state_mut().run_of(&values);
            let call = self.evaluating(|machine, work| machine.applied(work, member, arguments))?;
            let holds = match operation {
                Operation::LessOrEqual { .. } => {
                    let mut fact = read[1].clone();
                    add(&mut fact, read[0].clone(), &Integer::from(-1));
                    let fact = reader.form(fact);
                    let always = never_negative(&fact);
                    let never = always_negative(&fact);
                    match self.proposition(&mut reader, call)? {
                        Ok(Said::Facts(found)) => found == [fact],
                        Ok(Said::Holds) => always,
                        Ok(Said::Empty) => never,
                        _ => false,
                    }
                }
                Operation::Sum
                | Operation::Difference
                | Operation::SignedDifference { .. }
                | Operation::Negation
                | Operation::Product { .. }
                | Operation::Half
                | Operation::Quotient
                | Operation::Remainder
                | Operation::FlooredQuotient
                | Operation::Modulo
                | Operation::Minimum
                | Operation::Maximum
                | Operation::Inverse
                | Operation::PowerOfTwo { .. }
                | Operation::QuotientCount
                | Operation::RemainderCount
                | Operation::Less => {
                    let rule = interpret(&mut reader, operation, system, read);
                    match self.read_number(&mut reader, call, result_sort(operation, system))? {
                        // A product is one unknown in either.
                        Ok(found) => reader.form(found) == reader.form(rule),
                        Err(Unread) => false,
                    }
                }
            };
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a member is the difference of the `Natural` that holds the
    /// proof that its second operand is at most its first: of two
    /// binders of the `Natural` and a third its guard, which is read as
    /// a fact, its body at new variables is their difference, as the
    /// difference of a fraction type with no sign is checked
    /// (`stated_fraction_function`). Its body reads the truncated
    /// difference, which the fact makes exact, so the reading rests on
    /// the equations of that one (`luminus_rules`, `stated_computed`).
    /// O(one reading of its body).
    fn stated_guarded_difference(
        &mut self,
        global: Global,
        natural: Global,
    ) -> Result<bool, Wrong> {
        let of_type = Value::Rigid(self.state_mut().bare(natural)?);
        let type_ = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() != 3 {
            return Ok(false);
        }
        let mut reader = Reader::new(Some(global));
        let mut values = Vec::with_capacity(3);
        let mut read = Vec::with_capacity(2);
        for _ in 0..2 {
            let binder = self.parameter(&telescope)?;
            if !self.converts_as_it_stands(binder, of_type)? {
                return Ok(false);
            }
            let value = Value::from(self.bind(&mut telescope)?);
            let Ok(polynomial) = self.read_number(&mut reader, value, Sort::Natural)? else {
                return Ok(false);
            };
            values.push(value);
            read.push(polynomial);
        }
        if !self.guard_said(&mut reader, global, &values)? {
            return Ok(false);
        }
        values.extend(
            self.open_binders(&mut telescope)?
                .into_iter()
                .map(|(_, variable)| Value::from(variable)),
        );
        let result = self.result(&telescope)?;
        if !self.converts_as_it_stands(result, of_type)? {
            return Ok(false);
        }
        // The reading excludes the member, so it opens the call to its
        // body.
        let call = self.member_called(global, &values)?;
        let Ok(found) = self.read_number(&mut reader, call, Sort::Natural)? else {
            return Ok(false);
        };
        let mut difference = read[0].clone();
        add(&mut difference, read[1].clone(), &Integer::from(-1));
        Ok(reader.form(found) == reader.form(difference))
    }

    /// What the fraction member `fraction` is stated with: its type, its
    /// `top`, its `bottom`, and whether its top has a sign.
    fn fraction_parts(
        &mut self,
        fraction: Global,
    ) -> Result<Option<(Global, Global, Global, bool)>, Wrong> {
        let Some(Known::Fraction {
            of,
            top,
            bottom,
            signed,
        }) = self.known_name(fraction)
        else {
            return Ok(None);
        };
        Ok(Some((
            self.companion(fraction, of)?,
            self.companion(fraction, top)?,
            self.companion(fraction, bottom)?,
            signed,
        )))
    }

    /// Whether a member states a law of the fraction type `of`, read by
    /// the reading itself: at new variables for its binders, each binder
    /// that is a fact and its result say what the law says of the top, the
    /// bottom and the fraction of `of` (`luminus_terms`, `FractionLaw`).
    /// O(one reading of its type).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides spine_step): a binding of a fraction type, no spine
    pub(crate) fn stated_law(
        &mut self,
        global: Global,
        law: FractionLaw,
        of: Global,
    ) -> Result<bool, Wrong> {
        let fraction = of;
        let Some((former, top, bottom, signed)) = self.fraction_parts(fraction)? else {
            return Ok(false);
        };
        let number = if signed { Sort::Integer } else { Sort::Natural };
        let of_type = Value::Rigid(self.state_mut().bare(former)?);
        let type_ = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        let (mut types, mut values) = (Vec::new(), Vec::new());
        for (type_, variable) in self.open_binders(&mut telescope)? {
            types.push(type_);
            values.push(Value::from(variable));
        }
        let result = self.result(&telescope)?;
        let mut reader = Reader::new(Some(global));
        let reader = &mut reader;
        // What a binder or the result says, as facts.
        let says = |check: &mut Self, reader: &mut Reader, value| {
            Ok::<_, Wrong>(match check.proposition(reader, value)? {
                Ok(said) => match facts_of(said) {
                    Said::Facts(forms) => Some(forms),
                    Said::Strict(_)
                    | Said::Difference(_)
                    | Said::Guarded(_)
                    | Said::Empty
                    | Said::Holds
                    | Said::All(_)
                    | Said::Same(_)
                    | Said::Nothing => None,
                },
                Err(Unread) => None,
            })
        };
        // The polynomial of a member at values, at a sort.
        let read = |check: &mut Self, reader: &mut Reader, member, at: &[Value], sort| {
            let value = check.member_called(member, at)?;
            Ok::<_, Wrong>(check.read_number(reader, value, sort)?.ok())
        };
        // `p - 1 >= 0`.
        let positive = |reader: &mut Reader, polynomial: &Polynomial| {
            let mut fact = polynomial.clone();
            add(&mut fact, constant(Integer::ONE), &Integer::from(-1));
            reader.form(fact)
        };
        // `left - right` and its negation, as an `Equal` says.
        let equal = |reader: &mut Reader, mut left: Polynomial, right: Polynomial| {
            add(&mut left, right, &Integer::from(-1));
            let form = reader.form(left);
            vec![form.negated(), form]
        };
        Ok(match law {
            FractionLaw::BottomPositive | FractionLaw::TopPositive => {
                let ([x_type], [x]) = (types.as_slice(), values.as_slice()) else {
                    return Ok(false);
                };
                let (x_type, x) = (*x_type, *x);
                let (member, sort) = if law == FractionLaw::TopPositive {
                    (top, number)
                } else {
                    (bottom, Sort::Natural)
                };
                if !self.converts_as_it_stands(x_type, of_type)? {
                    return Ok(false);
                }
                let Some(read) = read(self, reader, member, &[x], sort)? else {
                    return Ok(false);
                };
                let expected = positive(reader, &read);
                says(self, reader, result)? == Some(vec![expected])
            }
            FractionLaw::KeepsRatio { above } => {
                if values.len() != 3 + usize::from(above) {
                    return Ok(false);
                }
                let (t, b) = (values[0], values[1]);
                let (Ok(Some(t_read)), Ok(Some(b_read))) = (
                    self.read_number(reader, t, number).map(Result::ok),
                    self.read_number(reader, b, Sort::Natural).map(Result::ok),
                ) else {
                    return Ok(false);
                };
                let mut facts = Vec::new();
                if above {
                    facts.push((types[2], positive(reader, &t_read)));
                }
                facts.push((types[types.len() - 1], positive(reader, &b_read)));
                for (binder, expected) in facts {
                    if says(self, reader, binder)? != Some(vec![expected]) {
                        return Ok(false);
                    }
                }
                let made = self.member_called(fraction, &[t, b])?;
                let (Some(top_made), Some(bottom_made)) = (
                    read(self, reader, top, &[made], number)?,
                    read(self, reader, bottom, &[made], Sort::Natural)?,
                ) else {
                    return Ok(false);
                };
                let expected = equal(
                    reader,
                    multiplied(&top_made, &b_read),
                    multiplied(&t_read, &bottom_made),
                );
                says(self, reader, result)? == Some(expected)
            }
            FractionLaw::OneSpelling => {
                let ([a_type, b_type, cross], [a, b, _]) = (types.as_slice(), values.as_slice())
                else {
                    return Ok(false);
                };
                let (a_type, b_type, cross, a, b) = (*a_type, *b_type, *cross, *a, *b);
                if !(self.converts_as_it_stands(a_type, of_type)?
                    && self.converts_as_it_stands(b_type, of_type)?)
                {
                    return Ok(false);
                }
                let (Some(top_a), Some(bottom_b), Some(top_b), Some(bottom_a)) = (
                    read(self, reader, top, &[a], number)?,
                    read(self, reader, bottom, &[b], Sort::Natural)?,
                    read(self, reader, top, &[b], number)?,
                    read(self, reader, bottom, &[a], Sort::Natural)?,
                ) else {
                    return Ok(false);
                };
                let expected = equal(
                    reader,
                    multiplied(&top_a, &bottom_b),
                    multiplied(&top_b, &bottom_a),
                );
                if says(self, reader, cross)? != Some(expected) {
                    return Ok(false);
                }
                let read = self.weak_head(result)?.as_it_stands();
                let Some(equality) = self.equality_read(read) else {
                    return Ok(false);
                };
                self.converts_as_it_stands(equality.of, of_type)?
                    && self.converts_as_it_stands(equality.left, a)?
                    && self.converts_as_it_stands(equality.right, b)?
            }
        })
    }

    /// The tops and the bottoms of new variables of a fraction type, read
    /// at their sorts, and the variables: what a function or an order of
    /// it is checked at.
    #[expect(clippy::type_complexity, reason = "the parts of each variable")]
    // tidy(decides opened_value): a value read as a variable of a fraction type
    fn fraction_variables(
        &mut self,
        reader: &mut Reader,
        global: Global,
        of: Global,
        count: u32,
    ) -> Result<Option<(Vec<Value>, Vec<(Polynomial, Polynomial)>, Value)>, Wrong> {
        let Some((former, top, bottom, signed)) = self.fraction_parts(of)? else {
            return Ok(None);
        };
        let number = if signed { Sort::Integer } else { Sort::Natural };
        let of_type = Value::Rigid(self.state_mut().bare(former)?);
        let type_ = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() < count {
            return Ok(None);
        }
        let mut values = Vec::new();
        let mut parts = Vec::new();
        for _ in 0..count {
            let binder = self.parameter(&telescope)?;
            if !self.converts_as_it_stands(binder, of_type)? {
                return Ok(None);
            }
            let value = Value::from(self.bind(&mut telescope)?);
            let top_value = self.member_called(top, &[value])?;
            let bottom_value = self.member_called(bottom, &[value])?;
            let (Ok(top_read), Ok(bottom_read)) = (
                self.read_number(reader, top_value, number)?,
                self.read_number(reader, bottom_value, Sort::Natural)?,
            ) else {
                return Ok(None);
            };
            values.push(value);
            parts.push((top_read, bottom_read));
        }
        // The binders after them, as the proof a quotient is given, are
        // new variables that nothing reads.
        let mut given = values.clone();
        given.extend(
            self.open_binders(&mut telescope)?
                .into_iter()
                .map(|(_, variable)| Value::from(variable)),
        );
        let call = self.member_called(global, &given)?;
        // The body at the variables, one step opened.
        let Some(opened) = self.opened_value(call)? else {
            return Ok(None);
        };
        let opened = self.evaluating(|machine, work| machine.force(work, opened))?;
        Ok(Some((values, parts, opened)))
    }

    /// Whether a member is the function of a fraction type its rule says:
    /// its body, at new variables, is `fraction` of the cross products of
    /// the rule (`luminus_terms`, `Operation`). O(one reading of
    /// its body).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides spine_step): a binding of a fraction type, no spine
    pub(crate) fn stated_fraction_function(
        &mut self,
        global: Global,
        function: Operation,
        of: Global,
    ) -> Result<bool, Wrong> {
        let fraction = of;
        let Some((_, _, _, signed)) = self.fraction_parts(fraction)? else {
            return Ok(false);
        };
        match function {
            Operation::Negation => return self.stated_negation(global, of),
            Operation::Difference if signed => return self.stated_difference(global, of),
            Operation::Inverse if signed => return self.stated_signed_inverse(global, of),
            Operation::Quotient if signed => return self.stated_signed_quotient(global, of),
            Operation::Sum
            | Operation::Difference
            | Operation::SignedDifference { .. }
            | Operation::Product { .. }
            | Operation::Half
            | Operation::Quotient
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum
            | Operation::Inverse
            | Operation::PowerOfTwo { .. }
            | Operation::QuotientCount
            | Operation::RemainderCount
            | Operation::LessOrEqual { .. }
            | Operation::Less => {}
        }
        let Some(count) = arity(function, signed) else {
            return Ok(false);
        };
        if telescope_count(self, global)? != count {
            return Ok(false);
        }
        let number = if signed { Sort::Integer } else { Sort::Natural };
        let mut reader = Reader::new(Some(global));
        // The difference of a type with no sign is given the proof that
        // its second value is below its first, a fact of the reading.
        let guarded = function == Operation::Difference;
        let count = if guarded { 2 } else { count as u32 };
        let Some((values, parts, opened)) =
            self.fraction_variables(&mut reader, global, of, count)?
        else {
            return Ok(false);
        };
        if guarded && !self.guard_said(&mut reader, global, &values)? {
            return Ok(false);
        }
        let Some(neutral) = opened.as_it_stands().neutral() else {
            return Ok(false);
        };
        let Some((called, operands)) = self.defined_call(&reader, neutral)? else {
            return Ok(false);
        };
        let [made_top, made_bottom] = operands[..] else {
            return Ok(false);
        };
        if !self.state().same_global(called, fraction) {
            return Ok(false);
        }
        let (Ok(made_top), Ok(made_bottom)) = (
            self.read_number(&mut reader, made_top, number)?,
            self.read_number(&mut reader, made_bottom, Sort::Natural)?,
        ) else {
            return Ok(false);
        };
        let (expected_top, expected_bottom) = match function {
            Operation::Difference => {
                let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
                let mut top = multiplied(top_x, bottom_y);
                add(&mut top, multiplied(top_y, bottom_x), &Integer::from(-1));
                (top, multiplied(bottom_x, bottom_y))
            }
            Operation::Sum => {
                let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
                let mut top = multiplied(top_x, bottom_y);
                add(&mut top, multiplied(top_y, bottom_x), &Integer::ONE);
                (top, multiplied(bottom_x, bottom_y))
            }
            Operation::Half => {
                let (top_x, bottom_x) = &parts[0];
                let mut bottom = constant(Integer::ZERO);
                add(&mut bottom, bottom_x.clone(), &Integer::from(2));
                (top_x.clone(), bottom)
            }
            Operation::Product { .. } => {
                let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
                (multiplied(top_x, top_y), multiplied(bottom_x, bottom_y))
            }
            Operation::Quotient => {
                let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
                (multiplied(top_x, bottom_y), multiplied(bottom_x, top_y))
            }
            Operation::Inverse => {
                let (top_x, bottom_x) = &parts[0];
                (bottom_x.clone(), top_x.clone())
            }
            Operation::SignedDifference { .. }
            | Operation::Negation
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum
            | Operation::PowerOfTwo { .. }
            | Operation::QuotientCount
            | Operation::RemainderCount
            | Operation::LessOrEqual { .. }
            | Operation::Less => return Ok(false),
        };
        Ok(reader.form(made_top) == reader.form(expected_top)
            && reader.form(made_bottom) == reader.form(expected_bottom))
    }

    /// Reads the binder after the values of a guarded function, at them,
    /// as a fact the reading made: whether it says something.
    fn guard_said(
        &mut self,
        reader: &mut Reader,
        global: Global,
        values: &[Value],
    ) -> Result<bool, Wrong> {
        let type_ = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        for &value in values {
            self.give(&mut telescope, value)?;
        }
        let guard = self.parameter(&telescope)?;
        let source = std::mem::replace(&mut reader.source, Source::Made);
        let said = self.proposition(reader, guard)?;
        let read = match said {
            Ok(said) => {
                reader.say(said);
                true
            }
            Err(Unread) => false,
        };
        reader.source = source;
        Ok(read)
    }

    /// Whether a member is the negation of a fraction type: at each
    /// constructor of the type over new variables for its fields, the top
    /// of its result is the negated top of the value and its bottom the
    /// same bottom. Every value is written with a constructor, so these
    /// fix the ratio. O(the constructors, each a reading).
    fn stated_negation(&mut self, global: Global, of: Global) -> Result<bool, Wrong> {
        let Some((former, top, bottom, signed)) = self.fraction_parts(of)? else {
            return Ok(false);
        };
        let number = if signed { Sort::Integer } else { Sort::Natural };
        let mut reader = Reader::new(Some(global));
        if telescope_count(self, global)? != 1
            || self
                .fraction_variables(&mut reader, global, of, 1)?
                .is_none()
        {
            return Ok(false);
        }
        let former = self.state_mut().bare(former)?;
        let former = self.state().region()[former];
        for constructor in self
            .state()
            .constructor_mentions(self.work(), former.mention())
        {
            let (telescope, _) = self.fields_of(former, constructor)?;
            let mut fields = Vec::new();
            if let Some(mut telescope) = telescope {
                fields.extend(
                    self.open_binders(&mut telescope)?
                        .into_iter()
                        .map(|(_, variable)| Value::from(variable)),
                );
            }
            let arguments = (!fields.is_empty()).then(|| self.state_mut().run_of(&fields));
            let value = self.evaluating(|machine, work| {
                machine.member_at(work, crate::value::RigidNode::new(constructor, arguments))
            })?;
            let negated = self.member_called(global, &[value])?;
            let mut reader = Reader::new(Some(global));
            let mut read = |check: &mut Self, member, at, sort| {
                let called = check.member_called(member, &[at])?;
                Ok::<_, Wrong>(check.read_number(&mut reader, called, sort)?.ok())
            };
            let (Some(top_value), Some(bottom_value), Some(top_negated), Some(bottom_negated)) = (
                read(self, top, value, number)?,
                read(self, bottom, value, Sort::Natural)?,
                read(self, top, negated, number)?,
                read(self, bottom, negated, Sort::Natural)?,
            ) else {
                return Ok(false);
            };
            let mut negation = constant(Integer::ZERO);
            add(&mut negation, top_value, &Integer::from(-1));
            if reader.form(top_negated) != reader.form(negation)
                || reader.form(bottom_negated) != reader.form(bottom_value)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a member is the difference of a fraction type: its body, at
    /// two new variables, is the sum of the type at the first and the
    /// negation of the type at the second. O(1) past opening the body.
    fn stated_difference(&mut self, global: Global, of: Global) -> Result<bool, Wrong> {
        if telescope_count(self, global)? != 2 {
            return Ok(false);
        }
        let mut reader = Reader::new(Some(global));
        let Some((values, _, opened)) = self.fraction_variables(&mut reader, global, of, 2)? else {
            return Ok(false);
        };
        let stated = |check: &mut Self, value, is: fn(Operation) -> bool| {
            check.stated_call(&reader, value, is, of)
        };
        let Some(sum) = stated(self, opened, |found| found == Operation::Sum)? else {
            return Ok(false);
        };
        let [first, second] = sum[..] else {
            return Ok(false);
        };
        let Some(negation) = stated(self, second, |found| found == Operation::Negation)? else {
            return Ok(false);
        };
        let [negated] = negation[..] else {
            return Ok(false);
        };
        Ok(self.converts_as_it_stands(first, values[0])?
            && self.converts_as_it_stands(negated, values[1])?)
    }

    /// The operands of a value that is a call of a member stated a
    /// function of the fraction type of the member `of`. O(1).
    fn stated_call(
        &mut self,
        reader: &Reader,
        value: Value,
        is: fn(Operation) -> bool,
        of: Global,
    ) -> Result<Option<Vec<Value>>, Wrong> {
        let Some(neutral) = self
            .evaluating(|machine, work| machine.force(work, value))?
            .as_it_stands()
            .neutral()
        else {
            return Ok(None);
        };
        let Some((called, operands)) = self.defined_call(reader, neutral)? else {
            return Ok(None);
        };
        let Some(Known::Operation {
            operation: found,
            of: stated,
        }) = self.known_name(called)
        else {
            return Ok(None);
        };
        let stated = self.companion(called, stated)?;
        Ok((is(found) && self.state().same_global(stated, of)).then_some(operands))
    }

    /// Whether a member is the quotient of a fraction type with a sign: of
    /// two values and the proof that the second is not zero, its body is
    /// the product of the type at the first and its inverse at the second.
    /// O(1) past opening the body.
    fn stated_signed_quotient(&mut self, global: Global, of: Global) -> Result<bool, Wrong> {
        let mut reader = Reader::new(Some(global));
        if telescope_count(self, global)? != 3 {
            return Ok(false);
        }
        let Some((values, _, opened)) = self.fraction_variables(&mut reader, global, of, 2)? else {
            return Ok(false);
        };
        let product = |found| matches!(found, Operation::Product { .. });
        let Some(product) = self.stated_call(&reader, opened, product, of)? else {
            return Ok(false);
        };
        let [first, second] = product[..] else {
            return Ok(false);
        };
        let inverse = |found| found == Operation::Inverse;
        let Some(inverse) = self.stated_call(&reader, second, inverse, of)? else {
            return Ok(false);
        };
        let [inverted] = inverse[..] else {
            return Ok(false);
        };
        Ok(self.converts_as_it_stands(first, values[0])?
            && self.converts_as_it_stands(inverted, values[1])?)
    }

    /// Whether a member is the inverse of a fraction type with a sign: at
    /// each constructor over new variables for its fields, one whose top
    /// is zero aside, the value is a field of another fraction type, or its
    /// negation, and the result the same constructor over the inverse of
    /// that type at the field. Every value is written with a constructor,
    /// so these fix the inverse wherever the value is not zero, the only
    /// place a quotient reads it. O(the constructors, each a reading).
    fn stated_signed_inverse(&mut self, global: Global, of: Global) -> Result<bool, Wrong> {
        let Some((former, top, bottom, _)) = self.fraction_parts(of)? else {
            return Ok(false);
        };
        let mut reader = Reader::new(Some(global));
        if telescope_count(self, global)? != 1
            || self
                .fraction_variables(&mut reader, global, of, 1)?
                .is_none()
        {
            return Ok(false);
        }
        let former = self.state_mut().bare(former)?;
        let former = self.state().region()[former];
        for constructor in self
            .state()
            .constructor_mentions(self.work(), former.mention())
        {
            let (telescope, _) = self.fields_of(former, constructor)?;
            let mut types = Vec::new();
            let mut fields = Vec::new();
            if let Some(mut telescope) = telescope {
                for (type_, variable) in self.open_binders(&mut telescope)? {
                    types.push(type_);
                    fields.push(Value::from(variable));
                }
            }
            let arguments = (!fields.is_empty()).then(|| self.state_mut().run_of(&fields));
            let value = self.evaluating(|machine, work| {
                machine.member_at(work, crate::value::RigidNode::new(constructor, arguments))
            })?;
            let mut reader = Reader::new(Some(global));
            // A value whose top is zero is where no quotient reads it.
            let value_top = self.member_called(top, &[value])?;
            if let Ok(read) = self.read_number(&mut reader, value_top, Sort::Integer)?
                && reader.form(read).is_constant()
            {
                continue;
            }
            let ([field_type], [field]) = (types.as_slice(), fields.as_slice()) else {
                return Ok(false);
            };
            let (field_type, field) = (*field_type, *field);
            // The fraction type of the field, by the inverse the result
            // names.
            let inverted = self.member_called(global, &[value])?;
            let inverted = self.weak_head(inverted)?;
            let Some(result) = inverted
                .as_it_stands()
                .constructor_applied(self.state().region())
            else {
                return Ok(false);
            };
            if !self
                .state()
                .same_global(result.global(), constructor.global())
            {
                return Ok(false);
            }
            let given = result.fields();
            if given.count() != 1 {
                return Ok(false);
            }
            let inner = self
                .state()
                .region()
                .argument(given, 0)
                .ok_or(Wrong::malformed())?;
            let Some(neutral) = self
                .evaluating(|machine, work| machine.force(work, inner))?
                .as_it_stands()
                .neutral()
            else {
                return Ok(false);
            };
            let Some((called, operands)) = self.defined_call(&reader, neutral)? else {
                return Ok(false);
            };
            let Some(Known::Operation {
                operation: Operation::Inverse,
                of: inner_of,
            }) = self.known_name(called)
            else {
                return Ok(false);
            };
            let inner_of = self.companion(called, inner_of)?;
            let Some((inner_former, inner_top, inner_bottom, inner_signed)) =
                self.fraction_parts(inner_of)?
            else {
                return Ok(false);
            };
            let inner_type = Value::Rigid(self.state_mut().bare(inner_former)?);
            let [argument] = operands[..] else {
                return Ok(false);
            };
            if inner_signed
                || !self.converts_as_it_stands(field_type, inner_type)?
                || !self.converts_as_it_stands(argument, field)?
            {
                return Ok(false);
            }
            // The value is the field, or its negation, by its top and its
            // bottom.
            let mut read = |check: &mut Self, member, at, sort| {
                let called = check.member_called(member, &[at])?;
                Ok::<_, Wrong>(check.read_number(&mut reader, called, sort)?.ok())
            };
            let (Some(top_value), Some(bottom_value), Some(top_field), Some(bottom_field)) = (
                read(self, top, value, Sort::Integer)?,
                read(self, bottom, value, Sort::Natural)?,
                read(self, inner_top, field, Sort::Natural)?,
                read(self, inner_bottom, field, Sort::Natural)?,
            ) else {
                return Ok(false);
            };
            if reader.form(bottom_value) != reader.form(bottom_field.clone()) {
                return Ok(false);
            }
            let (top_value, top_field) = (reader.form(top_value), reader.form(top_field));
            if top_value != top_field && top_value != top_field.negated() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a member is an order of a fraction type: its body, at two
    /// new variables, says the cross products are in that order
    /// (`luminus_terms`, `Operation::Less`, `Operation::LessOrEqual`).
    /// O(one reading of its
    /// body).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn stated_fraction_order(
        &mut self,
        global: Global,
        strict: bool,
        of: Global,
    ) -> Result<bool, Wrong> {
        let mut reader = Reader::new(Some(global));
        if telescope_count(self, global)? != 2 {
            return Ok(false);
        }
        let Some((_, parts, opened)) = self.fraction_variables(&mut reader, global, of, 2)? else {
            return Ok(false);
        };
        let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
        let mut fact = multiplied(top_y, bottom_x);
        add(&mut fact, multiplied(top_x, bottom_y), &Integer::from(-1));
        if strict {
            add(&mut fact, constant(Integer::ONE), &Integer::from(-1));
        }
        let expected = reader.form(fact);
        Ok(match self.proposition(&mut reader, opened)? {
            Ok(said) => matches!(facts_of(said), Said::Facts(found) if found == [expected]),
            Err(Unread) => false,
        })
    }

    /// Whether `nodes` reads a value of a type by its constructors: a
    /// `type` that is no proposition and no quotient. Two proofs of one
    /// proposition are one value, and so are two related classes, so
    /// reading their constructors would give one value two numbers.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn counts_nodes(&mut self, type_: Value) -> Result<bool, Wrong> {
        let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            return Ok(false);
        };
        if !self
            .state()
            .declaration(self.work(), node.global())
            .and_then(luminus_terms::Declaration::former)
            .is_some()
            || self.values_of(node.global()).by_constructors().is_none()
        {
            return Ok(false);
        }
        Ok(match self.class_of(type_) {
            Ok(class) => !class.proposition,
            Err(_) => false,
        })
    }

    /// `nodes(T, v)` (`language/values.md`, How it ends): one for the
    /// constructor `v` is written with and the `nodes` of each of its
    /// fields, and `n + 1` for a closed `Natural` `n`. None where the value
    /// is no `nodes`, or where it stays an atom: `T` is no `type` its
    /// constructors count (`counts_nodes`), or `v` is written with none.
    /// There is a model, the count of constructors of a closed value, so
    /// the reading is sound.
    fn read_nodes(
        &mut self,
        reader: &mut Reader,
        value: Value,
    ) -> Result<Option<Result<Polynomial, Unread>>, Wrong> {
        let Some(node) = value.as_it_stands().member_applied(self.state().region()) else {
            return Ok(None);
        };
        let (Some(Known::Nodes { .. }), Some(arguments)) =
            (self.known_name(node.global()), node.arguments())
        else {
            return Ok(None);
        };
        let at = |check: &mut Self, position: u32| {
            check
                .state()
                .region()
                .argument(arguments, position)
                .ok_or(Wrong::malformed())
        };
        if arguments.count() != 2 {
            return Ok(None);
        }
        let (of, counted) = (at(self, 0)?, at(self, 1)?);
        if !self.counts_nodes(of)? {
            return Ok(None);
        }
        let counted = self.weak_head(counted)?;
        if self.state().flexible(counted).is_some() {
            return Ok(Some(Err(Unread)));
        }
        let nodes_of = |check: &mut Self, type_, value| {
            let run = check.values(&[type_, value]);
            check.evaluating(|machine, work| machine.member_at(work, node.at(Some(run))))
        };
        // A closed number, or one more than a value, read in one step.
        let layer = self.evaluating(|machine, work| machine.layer(work, counted));
        if layer.of().is_some() {
            let mut read = constant(Integer::from_natural(layer.closed()));
            let rest = match layer.rest() {
                None => constant(Integer::ONE),
                Some(rest) => {
                    let part = nodes_of(self, of, rest)?;
                    match self.nested(|check| check.read_number(reader, part, Sort::Natural))? {
                        Ok(rest) => rest,
                        Err(unread) => return Ok(Some(Err(unread))),
                    }
                }
            };
            add(&mut read, rest, &Integer::ONE);
            return Ok(Some(Ok(read)));
        }
        let Some((number, fields)) =
            self.evaluating(|machine, work| machine.taken(work, counted))?
        else {
            return Ok(None);
        };
        let Some(former) = self
            .weak_head(of)?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            return Ok(None);
        };
        let constructors = self
            .state()
            .constructor_mentions(self.work(), former.mention());
        let constructor = *number.item(&constructors).ok_or(Wrong::malformed())?;
        let mut read = constant(Integer::ONE);
        if let (Some(mut telescope), _) = self.fields_of(former, constructor)? {
            for position in 0..fields.count() {
                let field_type = self.parameter(&telescope)?;
                let field = self
                    .state()
                    .region()
                    .argument(fields, position)
                    .ok_or(Wrong::malformed())?;
                self.give(&mut telescope, field)?;
                let part = nodes_of(self, field_type, field)?;
                match self.nested(|check| check.read_number(reader, part, Sort::Natural))? {
                    Ok(part) => add(&mut read, part, &Integer::ONE),
                    Err(unread) => return Ok(Some(Err(unread))),
                }
            }
        }
        Ok(Some(Ok(read)))
    }

    /// `depth(P)` (`language/proofs.md`, Depth): the largest of the
    /// bounds `P` reaches, read as nested `natural_maximum`, `0` where it
    /// reaches none; each bound a part reaches is `depth` of that part,
    /// an atom, and what a fact over parameters proves of it where one
    /// bounds it is stated once the atom is made. None where the value
    /// is no `depth`, or where it is one that stays an atom: `P` reaches
    /// only itself, a mask at `.Top`, or a bound that names a binder
    /// inside `P`, but for a part a fact bounds by a number that names
    /// none.
    fn read_depth(
        &mut self,
        reader: &mut Reader,
        value: Value,
    ) -> Result<Option<Result<Polynomial, Unread>>, Wrong> {
        let Some(node) = value.as_it_stands().member_applied(self.state().region()) else {
            return Ok(None);
        };
        let (Some(Known::Depth { .. }), Some(arguments)) =
            (self.known_name(node.global()), node.arguments())
        else {
            return Ok(None);
        };
        if arguments.count() != 1 {
            return Ok(None);
        }
        let of = self
            .state()
            .region()
            .argument(arguments, 0)
            .ok_or(Wrong::malformed())?;
        let Reached { bounds, inside } = match self.reach_of(of, &reader.depth_facts) {
            Ok(Some(reached)) => reached,
            // A bound under a binder of `P`: an atom, and still a `depth`.
            Ok(None) => {
                reader.reading.depth = true;
                return Ok(None);
            }
            Err(luminus_work::run::Refusal::Stuck(_)) => return Ok(Some(Err(Unread))),
            Err(
                luminus_work::run::Refusal::Wrong(wrong)
                | luminus_work::run::Refusal::Differs(wrong, _),
            ) => return Err(wrong),
        };
        reader.reading.depth = true;
        let mut largest: Option<Form> = None;
        for bound in bounds {
            let read = match bound {
                Bound::Top => return Ok(None),
                Bound::Number(number) => {
                    self.nested(|check| check.read_number(reader, number, Sort::Natural))?
                }
                Bound::Part(part) | Bound::Bounded { part, .. } => {
                    let one = self.state().region().argument(arguments, 0);
                    if bounds_itself(self, one, part)? {
                        if let Bound::Bounded { fact, proved, .. } = bound {
                            let source =
                                *reader.depth_sources.get(fact).ok_or(Wrong::malformed())?;
                            if !reader.bounded.contains(&(reader.level, proved, source)) {
                                reader.bounded.push((reader.level, proved, source));
                            }
                        }
                        return Ok(None);
                    }
                    // A part that names a binder inside `P` is `depth` of
                    // it at a value of the binder, which is no more than
                    // the bound its fact proves, where that bound names
                    // no binder inside `P`: the largest over every value.
                    if let Bound::Bounded { bound: higher, .. } = bound
                        && self.may_name_any(part, &inside)?
                    {
                        match self.nested(|check| check.free_of(reader, higher, &inside))? {
                            Ok(true) => {}
                            Ok(false) => return Ok(None),
                            Err(unread) => return Ok(Some(Err(unread))),
                        }
                    }
                    let run = self.values(&[part]);
                    let part_depth = self
                        .evaluating(|machine, work| machine.member_at(work, node.at(Some(run))))?;
                    self.nested(|check| check.read_number(reader, part_depth, Sort::Natural))?
                }
            };
            let read = match read {
                Ok(read) => reader.form(read),
                Err(unread) => return Ok(Some(Err(unread))),
            };
            largest = Some(match largest {
                None => read,
                Some(before) => natural_extreme(reader, false, before, read),
            });
        }
        Ok(Some(Ok(match largest {
            None => Polynomial::default(),
            Some(largest) => polynomial_of(reader, &largest),
        })))
    }

    /// Whether a number, read, is over atoms that name none of `locals`:
    /// an unknown a call stands for, or a product, is not. O(the terms
    /// of the number read, and a walk of each atom for each local).
    fn free_of(
        &mut self,
        reader: &mut Reader,
        number: Value,
        locals: &[Local],
    ) -> Result<Result<bool, Unread>, Wrong> {
        let read = match self.read_number(reader, number, Sort::Natural)? {
            Ok(read) => read,
            Err(unread) => return Ok(Err(unread)),
        };
        for unknown in read.keys().flatten() {
            let atom = match reader.reading.unknowns.get(*unknown as usize) {
                Some(
                    StandsFor::Natural(atom)
                    | StandsFor::Above(atom)
                    | StandsFor::Below(atom)
                    | StandsFor::Fraction(atom),
                ) => *atom,
                Some(StandsFor::Made | StandsFor::Product(_)) | None => return Ok(Ok(false)),
            };
            if self.may_name_any(atom, locals)? {
                return Ok(Ok(false));
            }
        }
        Ok(Ok(true))
    }

    /// What was found of a value met before, among the values of its
    /// shape: the value itself, or one the comparison as written shows
    /// one with it. O(the values of the shape), each a comparison that
    /// opens nothing.
    fn found_by_shape<T: Clone>(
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

    /// A number read at a sort, or what it was read as where it was met
    /// before (`Reader::read`).
    fn read_number(
        &mut self,
        reader: &mut Reader,
        value: Value,
        sort: Sort,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        let met = self.evaluating(|machine, work| machine.force(work, value))?;
        let shape =
            self.evaluating(|machine, work| machine.shape_number(work, &mut reader.shapes, met))?;
        if let Some((_, read)) = reader.read.of((shape, sort)).into_iter().next() {
            return Ok(read);
        }
        reader.level += 1;
        let read = self.read_number_once(reader, met, sort);
        reader.level -= 1;
        let read = read?;
        reader.read.push((shape, sort), met, read.clone());
        self.state_bounded(reader)?;
        Ok(read)
    }

    /// States what the facts prove of the `depth`s this reading made
    /// atoms of (`Reader::bounded`), each where its fact was read: the
    /// atom is read now, so reading the statement reads it as met.
    fn state_bounded(&mut self, reader: &mut Reader) -> Result<(), Wrong> {
        let mut pending = Vec::new();
        while let Some(&(level, proved, source)) = reader.bounded.last()
            && level > reader.level
        {
            reader.bounded.pop();
            pending.push((proved, source));
        }
        for (proved, source) in pending.into_iter().rev() {
            let around = std::mem::replace(&mut reader.source, source);
            let stated = match self.proposition(reader, proved) {
                Ok(Ok(said)) => {
                    reader.say(said);
                    Ok(())
                }
                Ok(Err(Unread)) => Ok(()),
                Err(wrong) => Err(wrong),
            };
            reader.source = around;
            stated?;
        }
        Ok(())
    }

    // tidy(decides opened_value): a value read as a number
    fn read_number_once(
        &mut self,
        reader: &mut Reader,
        value: Value,
        sort: Sort,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        if let Sort::Fraction(fraction) = sort {
            return self.read_fraction(reader, value, fraction);
        }
        let mut met = self.evaluating(|machine, work| machine.force(work, value))?;
        let mut value = met;
        let (linear, opens) = match reader.extent {
            Extent::Whole => (false, true),
            Extent::Linear { opens } => (true, opens),
        };
        // A value that computes is read at its weak head, which its cell
        // keeps; one that waits is opened a step at a time below.
        if linear && opens {
            let weak = self.weak_head(value)?;
            if weak.as_it_stands().neutral().is_none() {
                value = weak;
            }
        }
        loop {
            self.state_mut().step()?;
            if self.state().flexible(value).is_some() {
                return Ok(Err(Unread));
            }
            // A number of the `Natural`, or one more than a value.
            let layer = self.evaluating(|machine, work| machine.layer(work, value));
            if layer.of().is_some() {
                let closed = constant(Integer::from_natural(layer.closed()));
                return Ok(match layer.rest() {
                    None => Ok(closed),
                    Some(rest) => {
                        match self.nested(|check| check.read_number(reader, rest, sort))? {
                            Ok(mut rest) => {
                                add(&mut rest, closed, &Integer::ONE);
                                Ok(rest)
                            }
                            Err(unread) => Err(unread),
                        }
                    }
                });
            }
            if let Some((number, field)) = self.integer_constructor(value) {
                let field =
                    match self.nested(|check| check.read_number(reader, field, Sort::Natural))? {
                        Ok(field) => field,
                        Err(unread) => return Ok(Err(unread)),
                    };
                if number == crate::enumerations::IntegerForm::Negative {
                    let mut negative = constant(Integer::from(-1));
                    add(&mut negative, field, &Integer::from(-1));
                    return Ok(Ok(negative));
                }
                return Ok(Ok(field));
            }
            if let Some(neutral) = value.as_it_stands().neutral()
                && let Some(call) =
                    self.evaluating(|machine, work| machine.computed_call(work, neutral))
            {
                let operands: Vec<Value> = (0..call.operands())
                    .map(|position| self.state().operand(&call, position))
                    .collect::<Result<_, _>>()?;
                let mut read = Vec::with_capacity(operands.len());
                // Conversion reads what keeps a form linear; the rest of
                // what the `Natural` computes is an atom to it.
                if linear
                    && !matches!(
                        call.computed(),
                        Computed::Operation(
                            Operation::Sum
                                | Operation::SignedDifference { .. }
                                | Operation::Product { .. }
                        )
                    )
                {
                    break;
                }
                if linear
                    && matches!(
                        call.computed(),
                        Computed::Operation(Operation::Product { .. })
                    )
                    && !self.closed_factor(reader, &operands, Sort::Natural)?
                {
                    break;
                }
                if matches!(
                    call.computed(),
                    Computed::Operation(Operation::Sum)
                        | Computed::Operation(Operation::SignedDifference { .. })
                        | Computed::Operation(Operation::Product { .. })
                        | Computed::Operation(Operation::Difference)
                        | Computed::Operation(Operation::Half)
                        | Computed::Operation(Operation::QuotientCount)
                        | Computed::Operation(Operation::RemainderCount)
                ) {
                    for operand in &operands {
                        match self
                            .nested(|check| check.read_number(reader, *operand, Sort::Natural))?
                        {
                            Ok(polynomial) => read.push(polynomial),
                            Err(unread) => return Ok(Err(unread)),
                        }
                    }
                }
                let mut read = read.into_iter();
                let mut next = || read.next().unwrap_or_default();
                match call.computed() {
                    Computed::Operation(Operation::Sum) => {
                        let mut sum = next();
                        add(&mut sum, next(), &Integer::ONE);
                        return Ok(Ok(sum));
                    }
                    Computed::Operation(Operation::SignedDifference { .. }) => {
                        let mut difference = next();
                        add(&mut difference, next(), &Integer::from(-1));
                        return Ok(Ok(difference));
                    }
                    Computed::Operation(Operation::Product { .. }) => {
                        let (left, right) = (next(), next());
                        if linear {
                            match product_by_closed(&left, &right) {
                                Some(product) => return Ok(Ok(product)),
                                None => break,
                            }
                        }
                        reader.reading.calls.push(value);
                        return Ok(Ok(multiplied(&left, &right)));
                    }
                    // On closed numbers each is the number it computes
                    // to, whether or not it was computed before.
                    Computed::Operation(Operation::Difference) => {
                        let (left, right) = (next(), next());
                        let (left, right) = (reader.form(left), reader.form(right));
                        if left.is_constant() && right.is_constant() {
                            let difference = left.constant.minus(&right.constant);
                            return Ok(Ok(constant(if difference.is_negative() {
                                Integer::ZERO
                            } else {
                                difference
                            })));
                        }
                        let difference = truncated(reader, left, right);
                        return Ok(Ok(polynomial_of(reader, &difference)));
                    }
                    Computed::Operation(Operation::Half) => {
                        let whole = reader.form(next());
                        if whole.is_constant() {
                            return Ok(Ok(constant(
                                whole.constant.floor_divided(&Integer::from(2)).0,
                            )));
                        }
                        return Ok(Ok(single(half(reader, whole))));
                    }
                    Computed::Operation(Operation::QuotientCount) => {
                        let forms: Vec<Form> = (0..4).map(|_| reader.form(next())).collect();
                        if let Some(read) = counted(reader, &forms, true) {
                            return Ok(Ok(read));
                        }
                    }
                    Computed::Operation(Operation::RemainderCount) => {
                        let forms: Vec<Form> = (0..3).map(|_| reader.form(next())).collect();
                        let forms = [
                            forms[0].clone(),
                            forms[1].clone(),
                            Form::default(),
                            forms[2].clone(),
                        ];
                        if let Some(read) = counted(reader, &forms, false) {
                            return Ok(Ok(read));
                        }
                    }
                    Computed::Operation(_) | Computed::NumberOf(_) => {}
                }
            }
            if let Some(neutral) = value.as_it_stands().neutral()
                && let Some((operation, system, operands)) = self.operation_call(reader, neutral)?
                && !matches!(operation, Operation::LessOrEqual { .. })
            {
                let linear_operation = matches!(
                    (operation, system),
                    (
                        Operation::Sum | Operation::Negation | Operation::Product { .. },
                        _
                    ) | (Operation::Difference, Sort::Natural)
                );
                if linear && !linear_operation {
                    break;
                }
                if linear
                    && matches!(operation, Operation::Product { .. })
                    && !self.closed_factor(reader, &operands, system)?
                {
                    break;
                }
                if !linear
                    && matches!(
                        operation,
                        Operation::Product { .. }
                            | Operation::Quotient
                            | Operation::Remainder
                            | Operation::FlooredQuotient
                            | Operation::Modulo
                    )
                {
                    reader.reading.calls.push(value);
                }
                let mut read = Vec::with_capacity(operands.len());
                let sorts = sorts(operation, system).unwrap_or_default();
                for (operand, sort) in operands.into_iter().zip(sorts) {
                    match self.nested(|check| check.read_number(reader, operand, *sort))? {
                        Ok(polynomial) => read.push(polynomial),
                        Err(unread) => return Ok(Err(unread)),
                    }
                }
                if linear && let Operation::Product { .. } = operation {
                    match product_by_closed(&read[0], &read[1]) {
                        Some(product) => return Ok(Ok(product)),
                        None => break,
                    }
                }
                return Ok(Ok(interpret(reader, operation, system, read)));
            }
            if !linear {
                if let Some(read) = self.read_depth(reader, value)? {
                    return Ok(read);
                }
                if let Some(read) = self.read_nodes(reader, value)? {
                    return Ok(read);
                }
            }
            if !opens {
                break;
            }
            // A call that waits and that a rule of computation reads is
            // what the rule gives: met there, an atom as the rule wrote it.
            if let Some(neutral) = value.as_it_stands().neutral()
                && let Some(read) = self.rule_step_where_stuck(neutral)?
            {
                value = self.evaluating(|machine, work| machine.force(work, read))?;
                met = value;
                continue;
            }
            // What evaluation does not open, a rule that compares may: a
            // declared function whose result names its value, a cast, a
            // checked call (`convert.rs`, `compared_step`). So a closed
            // number is read as what it computes to, as conversion has it.
            let next = match self.opened_value(value)? {
                Some(next) => Some(next),
                None => match value.as_it_stands().neutral() {
                    Some(neutral) => self.compared_step(neutral)?,
                    None => None,
                },
            };
            match next {
                Some(next) => value = self.evaluating(|machine, work| machine.force(work, next))?,
                None => break,
            }
        }
        // An atom: the value as it was met, or as a rule gave it, found by
        // its shape as met, then by the shape of what it opens to.
        if !reader.identifies {
            let first = reader.new_atom(met, sort);
            return Ok(Ok(atom_polynomial(first, sort)));
        }
        let met_shape = self
            .evaluating(|machine, work| machine.shape_number(work, &mut reader.atom_shapes, met))?;
        let mut by_shape = self.found_by_shape(&reader.atoms_met, (met_shape, sort), met)?;
        let shape = match (by_shape, met == value) {
            (None, false) => {
                let shape = self.evaluating(|machine, work| {
                    machine.shape_number(work, &mut reader.atom_shapes, value)
                })?;
                by_shape = self.found_by_shape(&reader.atoms_met, (shape, sort), value)?;
                Some(shape)
            }
            _ => None,
        };
        let mut found = by_shape;
        // A value new by its shape is compared by conversion with the
        // atoms of its key (`atom_keys.rs`).
        let key = match (found, reader.extent) {
            (None, Extent::Whole) => Some(self.atom_key(&mut reader.keys, value)?),
            _ => None,
        };
        if found.is_none() {
            for place in reader.candidates(key, sort) {
                let (_, _, unknown, opened) = reader.atoms[place];
                match self.atoms_one(reader.extent, opened, value)? {
                    Atoms::One => {
                        found = Some(unknown);
                        break;
                    }
                    Atoms::Waits => return Ok(Err(Unread)),
                    Atoms::Two => {}
                }
            }
        }
        let first = match found {
            Some(first) => first,
            None => {
                let first = reader.new_atom(met, sort);
                reader.push_atom((met, sort, first, value), key);
                first
            }
        };
        if by_shape.is_none() {
            reader.atoms_met.push((met_shape, sort), met, first);
            if let Some(shape) = shape {
                reader.atoms_met.push((shape, sort), value, first);
            }
        }
        Ok(Ok(atom_polynomial(first, sort)))
    }
}

/// Whether a part `P` reaches is `P` itself, so that `depth(P)` is an
/// atom.
fn bounds_itself<'s>(
    check: &mut Converting<'s>,
    of: Option<Value>,
    part: Value,
) -> Result<bool, Wrong> {
    let of = of.ok_or(Wrong::malformed())?;
    let of = check.weak_head(of)?;
    check.converts_as_it_stands(of, part)
}

/// `x / y` where `y` is not zero: by a number its inverse times `x`, and
/// otherwise a new unknown `d` with `d · y = x`, above zero where
/// `positive`. Two quotients of the same polynomials are one unknown:
/// each is keyed by the forms of its operands and what each was
/// multiplied by to be whole, so the key is exact.
fn inverse_of(
    reader: &mut Reader,
    dividend: &Polynomial,
    divisor: &Polynomial,
    positive: bool,
) -> Polynomial {
    if let Some(by) = constant_of(divisor)
        && !by.is_zero()
    {
        return multiplied(dividend, &ratio(Rational::whole(Integer::ONE).divided(&by)));
    }
    let (top, top_scale) = reader.scaled_form(dividend.clone());
    let (bottom, bottom_scale) = reader.scaled_form(divisor.clone());
    let key = (
        EXACT_QUOTIENT,
        vec![
            top,
            bottom,
            Form::constant(top_scale),
            Form::constant(bottom_scale),
        ],
    );
    let quotient = match reader.made.get(&key) {
        Some(quotient) => *quotient,
        None => {
            let quotient = reader.new_rational(StandsFor::Made);
            reader.made.insert(key, quotient);
            let mut scaled = multiplied(&single(quotient), divisor);
            add(&mut scaled, dividend.clone(), &Integer::from(-1));
            let form = reader.form(scaled);
            let source = std::mem::replace(&mut reader.source, Source::Made);
            reader.fact(form.negated());
            reader.fact(form);
            reader.source = source;
            quotient
        }
    };
    if positive && !reader.positive.contains(&quotient) {
        let source = std::mem::replace(&mut reader.source, Source::Made);
        reader.positive.push(quotient);
        reader.strict_fact(Form::of(Integer::ZERO, vec![(quotient, Integer::ONE)]));
        reader.source = source;
    }
    single(quotient)
}

/// The constant a polynomial is, where it is one.
fn constant_of(polynomial: &Polynomial) -> Option<Rational> {
    match polynomial.len() {
        0 => Some(Rational::ZERO),
        1 => polynomial.get(&Vec::new()).cloned(),
        _ => None,
    }
}

/// How many binders the declared type of a member has; zero for one that
/// is no function type.
fn telescope_count<'s>(check: &mut Converting<'s>, global: Global) -> Result<usize, Wrong> {
    let type_ = check.evaluating(|machine, work| machine.type_by_rule(work, global))?;
    Ok(
        match check.weak_head(type_)?.as_it_stands().function_type() {
            Some(closure) => check.telescope_of(closure)?.count() as usize,
            None => 0,
        },
    )
}

/// How many operands a function of a fraction type takes: a quotient of a
/// type with a sign takes the proof that its divisor is not zero too.
/// None for an operation no fraction type has.
fn arity(function: Operation, signed: bool) -> Option<usize> {
    Some(match function {
        Operation::Half | Operation::Negation | Operation::Inverse => 1,
        Operation::Quotient if signed => 3,
        // The difference of a type with no sign is given the proof that
        // its second value is below its first.
        Operation::Difference if !signed => 3,
        Operation::Sum
        | Operation::Product { .. }
        | Operation::Quotient
        | Operation::Difference => 2,
        Operation::SignedDifference { .. }
        | Operation::Remainder
        | Operation::FlooredQuotient
        | Operation::Modulo
        | Operation::Minimum
        | Operation::Maximum
        | Operation::PowerOfTwo { .. }
        | Operation::QuotientCount
        | Operation::RemainderCount
        | Operation::LessOrEqual { .. }
        | Operation::Less => return None,
    })
}

/// One proposition read two ways as the last of them, what its definition
/// says; any other as it is.
fn crossed(said: Said) -> Said {
    match said {
        Said::Same(mut each) => each.pop().unwrap_or(Said::Nothing),
        other @ (Said::Facts(_)
        | Said::Strict(_)
        | Said::Difference(_)
        | Said::Guarded(_)
        | Said::Empty
        | Said::Holds
        | Said::All(_)
        | Said::Nothing) => other,
    }
}

/// What a record of propositions says, as facts where each field says
/// facts or holds; anything else as it is. A loop over a stack of its
/// own.
fn facts_of(said: Said) -> Said {
    let Said::All(each) = said else {
        return said;
    };
    let mut facts = Vec::new();
    let mut work: Vec<Said> = each.into_iter().rev().collect();
    while let Some(said) = work.pop() {
        match said {
            Said::Facts(forms) => facts.extend(forms),
            Said::Holds => {}
            Said::All(inner) => work.extend(inner.into_iter().rev()),
            other @ (Said::Strict(_)
            | Said::Difference(_)
            | Said::Guarded(_)
            | Said::Empty
            | Said::Same(_)
            | Said::Nothing) => {
                work.push(other);
                work.push(Said::Facts(facts));
                work.reverse();
                return Said::All(work);
            }
        }
    }
    Said::Facts(facts)
}

/// What an operation of the `Natural` or the `Integer` read by its rule
/// gives of the polynomials of its operands.
fn interpret(
    reader: &mut Reader,
    operation: Operation,
    system: Sort,
    operands: Vec<Polynomial>,
) -> Polynomial {
    let mut operands = operands.into_iter();
    let mut next = || operands.next().unwrap_or_default();
    match (operation, system) {
        (Operation::Negation, _) => {
            let mut negated = Polynomial::default();
            add(&mut negated, next(), &Integer::from(-1));
            negated
        }
        (Operation::Sum, _) => {
            let mut sum = next();
            add(&mut sum, next(), &Integer::ONE);
            sum
        }
        (Operation::Product { .. }, _) => {
            let left = next();
            multiplied(&left, &next())
        }
        // The difference that holds the proof that `b <= a` is `a - b`
        // (`language/theory.md`, Arithmetic), a fact of decided
        // arithmetic; of closed operands it is what it computes to.
        (Operation::Difference, Sort::Natural) => {
            let (a, b) = (reader.form(next()), reader.form(next()));
            if a.is_constant() && b.is_constant() {
                let computed = truncated_of(reader, a, b);
                return polynomial_of(reader, &computed);
            }
            let difference = a.plus(&b.negated());
            if reader.extent == Extent::Whole {
                let source = std::mem::replace(&mut reader.source, Source::Made);
                reader.fact(difference.clone());
                reader.source = source;
            }
            polynomial_of(reader, &difference)
        }
        (Operation::Quotient, Sort::Natural) => {
            let (a, n) = (reader.form(next()), reader.form(next()));
            quotient(reader, a, n)
        }
        (Operation::Remainder, Sort::Natural) => {
            let (a, n) = (reader.form(next()), reader.form(next()));
            remainder(reader, a, n)
        }
        (
            Operation::Quotient
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum,
            _,
        ) => {
            let (x, y) = (reader.form(next()), reader.form(next()));
            by_signs(reader, operation, x, y)
        }
        // An order is no number: its fact is read where a proposition is.
        _ => Polynomial::default(),
    }
}

/// The sort of each operand of an operation of the `Natural` or the
/// `Integer` read by its rule; none for one not read so.
fn sorts(operation: Operation, system: Sort) -> Option<&'static [Sort]> {
    Some(match (operation, system) {
        (Operation::Quotient | Operation::Remainder | Operation::Difference, Sort::Natural) => {
            &[Sort::Natural, Sort::Natural]
        }
        (Operation::Negation, Sort::Integer) => &[Sort::Integer],
        (
            Operation::Sum
            | Operation::Product { .. }
            | Operation::LessOrEqual { .. }
            | Operation::Quotient
            | Operation::Remainder
            | Operation::Minimum
            | Operation::Maximum,
            Sort::Integer,
        ) => &[Sort::Integer, Sort::Integer],
        (Operation::FlooredQuotient | Operation::Modulo, Sort::Integer) => {
            &[Sort::Integer, Sort::Natural]
        }
        _ => return None,
    })
}

/// How many proofs an operation read by its rule takes after its
/// operands, which the reading does not read: the difference of the
/// `Natural` read so takes the proof that it does not truncate.
fn proofs(operation: Operation, system: Sort) -> usize {
    usize::from((operation, system) == (Operation::Difference, Sort::Natural))
}

/// The sort of what an operation read by its rule gives.
fn result_sort(operation: Operation, system: Sort) -> Sort {
    match (operation, system) {
        (_, Sort::Natural) | (Operation::Modulo, _) => Sort::Natural,
        _ => Sort::Integer,
    }
}

/// The tag of an operation of the `Integer` read in cases (`by_signs`):
/// two calls of one operation on the same forms are one unknown.
fn cases_tag(operation: Operation) -> u8 {
    CASES
        + match operation {
            Operation::Quotient => 0,
            Operation::Remainder => 1,
            Operation::FlooredQuotient => 2,
            Operation::Modulo => 3,
            Operation::Minimum => 4,
            Operation::Sum
            | Operation::Difference
            | Operation::SignedDifference { .. }
            | Operation::Negation
            | Operation::Product { .. }
            | Operation::Half
            | Operation::Maximum
            | Operation::Inverse
            | Operation::PowerOfTwo { .. }
            | Operation::QuotientCount
            | Operation::RemainderCount
            | Operation::LessOrEqual { .. }
            | Operation::Less => 5,
        }
}

/// Whether a form is at least zero at every natural value of its
/// unknowns.
fn never_negative(form: &Form) -> bool {
    !form.constant.is_negative() && form.terms.iter().all(|(_, of)| !of.is_negative())
}

/// Whether a form is below zero at every natural value of its unknowns.
fn always_negative(form: &Form) -> bool {
    form.constant.is_negative() && form.terms.iter().all(|(_, of)| !of.is_positive())
}

/// The polynomial of a form, each unknown that stands for a product
/// written as its factors, so a product is never the factor of another.
fn polynomial_of(reader: &Reader, form: &Form) -> Polynomial {
    let mut polynomial = constant(form.constant.clone());
    for (unknown, coefficient) in &form.terms {
        let monomial = match &reader.reading.unknowns[*unknown as usize] {
            StandsFor::Product(factors) => factors.clone(),
            StandsFor::Natural(_)
            | StandsFor::Above(_)
            | StandsFor::Below(_)
            | StandsFor::Made
            | StandsFor::Fraction(_) => vec![*unknown],
        };
        let mut term = Polynomial::default();
        term.insert(monomial, Rational::whole(Integer::ONE));
        add(&mut polynomial, term, coefficient);
    }
    polynomial
}

/// The guards that a form is at least zero, none where it always is.
fn guard(form: Form) -> Vec<Form> {
    if never_negative(&form) {
        Vec::new()
    } else {
        vec![form]
    }
}

/// `a / n` rounded down, of forms whose values are natural where it is
/// read: `0` by zero, the number it is of two closed forms
/// (`closed_division`), and otherwise an unknown `q` with `a - n·q >= 0`
/// and `n·q + n - 1 - a >= 0`, guarded by `a >= 0` and `n >= 1` where they
/// are not known, and `q = 0` where `n` is not above zero. A quotient and
/// a remainder of the same forms share `q`.
fn quotient(reader: &mut Reader, a: Form, n: Form) -> Polynomial {
    if n.is_constant() && n.constant.is_zero() {
        return Polynomial::default();
    }
    if let Some((quotient, _)) = closed_division(&a, &n) {
        return constant(quotient);
    }
    single(quotient_unknown(reader, a, n))
}

/// The quotient and the remainder of two closed forms, the dividend at
/// least zero, as the facts of `quotient_unknown` and `remainder` fix
/// them: rounded down by a divisor above zero, `0` and the dividend by
/// one that is not. A closed number is read as the number it computes to
/// (module top), so `2 / 1` read inside a closed part is `2`, and no
/// unknown with its guarded facts. None for any other.
fn closed_division(a: &Form, n: &Form) -> Option<(Integer, Integer)> {
    if !a.is_constant() || !n.is_constant() || a.constant.is_negative() {
        return None;
    }
    if n.constant < Integer::ONE {
        return Some((Integer::ZERO, a.constant.clone()));
    }
    Some(a.constant.floor_divided(&n.constant))
}

fn quotient_unknown(reader: &mut Reader, a: Form, n: Form) -> u32 {
    let key = (QUOTIENT, vec![a.clone(), n.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return *unknown;
    }
    let q = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, q);
    let times = reader.form(multiplied(&polynomial_of(reader, &n), &single(q)));
    let below = a.plus(&times.negated());
    let above = times
        .plus(&n)
        .plus(&Form::constant(Integer::from(-1)))
        .plus(&a.negated());
    let positive = n.plus(&Form::constant(Integer::from(-1)));
    let source = std::mem::replace(&mut reader.source, Source::Made);
    let mut guards = guard(a.clone());
    guards.extend(guard(positive.clone()));
    reader.say(Said::Guarded(Guarded {
        guards,
        terms: vec![below, above],
    }));
    if !never_negative(&positive) {
        reader.say(Said::Guarded(Guarded {
            guards: vec![n.negated()],
            terms: vec![Form::unknown(q).negated()],
        }));
    }
    reader.source = source;
    q
}

/// What `a / n` rounded down leaves: `a - n·q`, or `a` by zero. By a
/// form that may be zero, an unknown `r`, `a - n·q` where `n >= 1` and
/// `a` where `n <= 0`.
fn remainder(reader: &mut Reader, a: Form, n: Form) -> Polynomial {
    if n.is_constant() && n.constant.is_zero() {
        return polynomial_of(reader, &a);
    }
    if let Some((_, remainder)) = closed_division(&a, &n) {
        return constant(remainder);
    }
    let positive = n.plus(&Form::constant(Integer::from(-1)));
    let q = quotient_unknown(reader, a.clone(), n.clone());
    let mut left = polynomial_of(reader, &a);
    add(
        &mut left,
        multiplied(&polynomial_of(reader, &n), &single(q)),
        &Integer::from(-1),
    );
    if never_negative(&positive) {
        return left;
    }
    let key = (REMAINDER, vec![a.clone(), n.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return single(*unknown);
    }
    let r = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, r);
    let left = reader.form(left);
    let source = std::mem::replace(&mut reader.source, Source::Made);
    for (guards, value) in [(positive, left), (n.negated(), a.clone())] {
        let difference = Form::unknown(r).plus(&value.negated());
        let mut guards = vec![guards];
        guards.extend(guard(a.clone()));
        reader.say(Said::Guarded(Guarded {
            guards,
            terms: vec![difference.negated(), difference],
        }));
    }
    reader.source = source;
    single(r)
}

/// A truncated difference of two forms: the number where both are
/// closed, and the unknown of `truncated` otherwise.
fn truncated_of(reader: &mut Reader, a: Form, b: Form) -> Form {
    if a.is_constant() && b.is_constant() {
        let difference = a.constant.minus(&b.constant);
        return Form::constant(if difference.is_negative() {
            Integer::ZERO
        } else {
            difference
        });
    }
    truncated(reader, a, b)
}

/// `quotient_count(a, d, q, u)` or, with `count` false,
/// `remainder_count(a, d, u)`: where `u <= d` is known, `q + (a + d - u) /
/// (d + 1)` and `d - (a + d - u) % (d + 1)`; on closed numbers what they
/// compute. None for any other.
fn counted(reader: &mut Reader, forms: &[Form], count: bool) -> Option<Polynomial> {
    let [a, d, q, u] = forms else { return None };
    if forms.iter().all(Form::is_constant) {
        let (a, d, q, u) = (&a.constant, &d.constant, &q.constant, &u.constant);
        let one = Integer::ONE;
        let step = d.plus(&one);
        let (wraps, left) = if a <= u {
            (Integer::ZERO, u.minus(a))
        } else {
            let (times, rest) = a.minus(u).minus(&one).floor_divided(&step);
            (times.plus(&one), d.minus(&rest))
        };
        return Some(constant(if count { q.plus(&wraps) } else { left }));
    }
    let room = d.plus(&u.negated());
    if !never_negative(&room) {
        return None;
    }
    let steps = a.plus(&room);
    let step = d.plus(&Form::constant(Integer::ONE));
    if count {
        let mut read = quotient(reader, steps, step);
        add(&mut read, polynomial_of(reader, q), &Integer::ONE);
        Some(read)
    } else {
        let mut read = polynomial_of(reader, d);
        add(
            &mut read,
            remainder(reader, steps, step),
            &Integer::from(-1),
        );
        Some(read)
    }
}

/// A function of the `Integer` that reads the signs of its operands: in a
/// case for each sign not known, each the polynomial its definition
/// gives of the magnitudes (`library/prelude.lus`), over the quotients,
/// remainders and truncated differences of those. One case is that
/// polynomial; several are a new integer, `u - v`, with a guarded fact
/// for each.
fn by_signs(reader: &mut Reader, function: Operation, x: Form, y: Form) -> Polynomial {
    let signed = |form: &Form| -> Vec<(bool, Option<Form>)> {
        if never_negative(form) {
            vec![(true, None)]
        } else if always_negative(form) {
            vec![(false, None)]
        } else {
            vec![(true, Some(form.clone())), (false, Some(negation(form)))]
        }
    };
    let natural_second = matches!(function, Operation::FlooredQuotient | Operation::Modulo);
    let first = signed(&x);
    let second = if natural_second {
        vec![(true, None)]
    } else {
        signed(&y)
    };
    let minus_one = Form::constant(Integer::from(-1));
    let mut cases = Vec::with_capacity(first.len() * second.len());
    for (x_above, x_guard) in &first {
        for (y_above, y_guard) in &second {
            let magnitude = |form: &Form, above: bool| {
                if above { form.clone() } else { form.negated() }
            };
            // `p` of `.Negative(p)`: `-1 - x`.
            let below = |form: &Form| minus_one.plus(&form.negated());
            let (a, n) = (magnitude(&x, *x_above), magnitude(&y, *y_above));
            let read = match function {
                Operation::Quotient => {
                    let mut read = Polynomial::default();
                    let sign = if x_above == y_above { 1 } else { -1 };
                    add(&mut read, quotient(reader, a, n), &Integer::from(sign));
                    read
                }
                Operation::Remainder => {
                    let mut read = Polynomial::default();
                    let sign = if *x_above { 1 } else { -1 };
                    add(&mut read, remainder(reader, a, n), &Integer::from(sign));
                    read
                }
                Operation::FlooredQuotient if *x_above => quotient(reader, x.clone(), y.clone()),
                Operation::FlooredQuotient => {
                    let mut read = constant(Integer::from(-1));
                    add(
                        &mut read,
                        quotient(reader, below(&x), y.clone()),
                        &Integer::from(-1),
                    );
                    read
                }
                Operation::Modulo if *x_above => remainder(reader, x.clone(), y.clone()),
                Operation::Modulo => {
                    let last = truncated_of(reader, y.clone(), Form::constant(Integer::ONE));
                    let left = remainder(reader, below(&x), y.clone());
                    let left = reader.form(left);
                    {
                        let difference = truncated_of(reader, last, left);
                        polynomial_of(reader, &difference)
                    }
                }
                Operation::Minimum | Operation::Maximum => {
                    let least = function == Operation::Minimum;
                    match (*x_above, *y_above) {
                        (true, false) => polynomial_of(reader, if least { &y } else { &x }),
                        (false, true) => polynomial_of(reader, if least { &x } else { &y }),
                        // Of two naturals: the minimum `a - (a - b)` and
                        // the maximum `b + (a - b)`, truncated.
                        (true, true) => {
                            let extreme = natural_extreme(reader, least, x.clone(), y.clone());
                            polynomial_of(reader, &extreme)
                        }
                        // Of two below zero the lesser has the greater
                        // `p`: `.Negative` of the other extreme.
                        (false, false) => {
                            let p = natural_extreme(reader, !least, below(&x), below(&y));
                            polynomial_of(reader, &minus_one.plus(&p.negated()))
                        }
                    }
                }
                Operation::Sum
                | Operation::Difference
                | Operation::SignedDifference { .. }
                | Operation::Negation
                | Operation::Product { .. }
                | Operation::Half
                | Operation::Inverse
                | Operation::PowerOfTwo { .. }
                | Operation::QuotientCount
                | Operation::RemainderCount
                | Operation::LessOrEqual { .. }
                | Operation::Less => Polynomial::default(),
            };
            let guards: Vec<Form> = x_guard.iter().chain(y_guard).cloned().collect();
            cases.push((guards, read));
        }
    }
    if let [(_, read)] = cases.as_slice() {
        return read.clone();
    }
    let key = (cases_tag(function), vec![x, y]);
    let above = match reader.made.get(&key) {
        Some(above) => *above,
        None => {
            let above = reader.new_unknown(StandsFor::Made);
            reader.new_unknown(StandsFor::Made);
            reader.made.insert(key, above);
            let value = Form::of(
                Integer::ZERO,
                vec![(above, Integer::ONE), (above + 1, Integer::from(-1))],
            );
            let source = std::mem::replace(&mut reader.source, Source::Made);
            for (guards, read) in cases {
                let difference = value.plus(&reader.form(read).negated());
                reader.say(Said::Guarded(Guarded {
                    guards,
                    terms: vec![difference.negated(), difference],
                }));
            }
            reader.source = source;
            above
        }
    };
    let mut read = single(above);
    add(&mut read, single(above + 1), &Integer::from(-1));
    read
}

/// `natural_minimum(a, b)`, `a - (a - b)`, or `natural_maximum(a, b)`,
/// `b + (a - b)`, as their definitions read.
fn natural_extreme(reader: &mut Reader, least: bool, a: Form, b: Form) -> Form {
    let over = truncated_of(reader, a.clone(), b.clone());
    if least {
        truncated_of(reader, a, over)
    } else {
        b.plus(&over)
    }
}

/// `-t - 1`: what a fact `t >= 0` that does not hold says.
fn negation(form: &Form) -> Form {
    form.negated().plus(&Form::constant(Integer::from(-1)))
}

/// `truncated_difference(a, b)`: `a - b` where a fact this reading made
/// states `a - b >= 0` with no guard, as the quotient it made states of a
/// remainder; and otherwise an unknown `d` with its two guarded facts
/// where it is new. Only what the reading made is looked at, so the
/// hypotheses read change nothing here.
fn truncated(reader: &mut Reader, a: Form, b: Form) -> Form {
    let difference = a.plus(&b.negated());
    let stated = reader
        .reading
        .problem
        .facts
        .iter()
        .zip(&reader.reading.facts)
        .any(|(fact, source)| {
            *source == Source::Made
                && fact.terms == difference.terms
                && fact.constant <= difference.constant
        });
    if stated || never_negative(&difference) {
        return difference;
    }
    let key = (TRUNCATED, vec![a.clone(), b.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return Form::unknown(*unknown);
    }
    let unknown = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, unknown);
    let d = Form::unknown(unknown);
    let source = std::mem::replace(&mut reader.source, Source::Made);
    reader.say(Said::Guarded(Guarded {
        guards: vec![difference.clone()],
        terms: vec![d.plus(&difference.negated()), difference.plus(&d.negated())],
    }));
    reader.say(Said::Guarded(Guarded {
        guards: vec![negation(&difference)],
        terms: vec![d.negated()],
    }));
    reader.source = source;
    Form::unknown(unknown)
}

/// The unknown of `half(n)`, with its two facts where it is new.
fn half(reader: &mut Reader, whole: Form) -> u32 {
    let key = (HALF, vec![whole.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return *unknown;
    }
    let unknown = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, unknown);
    let twice = Form::unknown(unknown).times(&Integer::from(2));
    let source = std::mem::replace(&mut reader.source, Source::Made);
    reader.fact(whole.plus(&twice.negated()));
    reader.fact(
        twice
            .plus(&Form::constant(Integer::ONE))
            .plus(&whole.negated()),
    );
    reader.source = source;
    unknown
}

impl<'s> Converting<'s> {
    /// The key of a value a head of a number system reads
    /// (`atom_keys.rs`): its linear form, read as conversion reads it
    /// (`linear_one`), over the keys of its atoms, each atom by its key
    /// and the part of it read. One atom alone is its own key; a form the
    /// linear reading does not make of atoms alone, as a product of two
    /// atoms, is the one key `Arithmetic`. None where the reading or a
    /// key meets an unknown. O(what the reading reads) beside the keys of
    /// the atoms.
    pub(crate) fn linear_key(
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
                    let atom = self.evaluating(|machine, work| machine.force(work, atom))?;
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
