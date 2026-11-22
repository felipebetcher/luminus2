//! Conversion by linear forms (`language/theory.md`, Conversion and
//! equality, Arithmetic): two values of one number system are one where
//! they are one linear form, a constant plus atoms with coefficients.
//!
//! A value is read through what the library states of its system
//! (`luminus_terms`, `Known::Operation`): the sum, the difference and the
//! negation as such, a product only where a factor is closed, and the
//! half of a system of fractions as a product by one half. A closed
//! number of the `Natural` is a constant, and so is a constructor of a
//! system on constants: `.Successor(m)` is `m + 1`, `.NonNegative(m)` is
//! `m` and `.Negative(p)` is `-(p + 1)`. The difference of the `Natural`
//! truncates, and is read as an atom. Any other value is opened one step
//! at a time, and where it opens no further it is an atom: two atoms are
//! one where conversion says so.
//!
//! The coefficients are rationals, so one reading serves every system:
//! a value of the `Natural` read in the `Integer` through `.NonNegative`
//! is the same number.
//!
//! Time: O(the nodes read, each opened at the cost of its weak head),
//! with O(atoms) for each atom added, then O(atoms²) comparisons of
//! atoms. Space: the atoms, frozen in the run's region again at each atom
//! added, and each coefficient met interned in the store.

use luminus_structures::{Integer, Rational};
use luminus_terms::{Declaration, Known, Operation, Read as _};

use luminus_rules::{Array, Chain, FrozenArray, InRun, waits};

use crate::convert::{Comparing, Comparison, Need};
use crate::evaluate::Reader;
use crate::values::{Coefficient, Global, Head, Node, Store, Value};
use crate::world::Wrong;

/// A constant plus atoms with coefficients, each interned in the store,
/// the atoms frozen in the run's region: a form is held across waits.
#[derive(Clone, Copy)]
struct Linear<'w> {
    constant: Coefficient,
    /// Each atom once, by its handle.
    atoms: &'w [(Value, Coefficient)],
}

impl<'w> Linear<'w> {
    /// The form of no atom and the constant zero.
    fn zero(store: &Store) -> Self {
        Linear {
            constant: store.coefficient(Rational::ZERO),
            atoms: &[],
        }
    }

    /// This form plus `constant`.
    fn plus(self, store: &Store, constant: &Rational) -> Self {
        let sum = store.rational(self.constant).plus(constant);
        Linear {
            constant: store.coefficient(sum),
            ..self
        }
    }

    /// This form plus `atom` times `coefficient`: the atom's coefficient
    /// changed where it is met already, the atom after the others where
    /// it is not. O(atoms), frozen where `run` reads.
    fn add_atom(
        self,
        run: impl InRun<'w>,
        store: &Store,
        atom: Value,
        coefficient: &Rational,
    ) -> Self {
        let atoms = match self.atoms.iter().position(|(at, _)| *at == atom) {
            Some(index) => {
                let sum = store.rational(self.atoms[index].1).plus(coefficient);
                let sum = store.coefficient(sum);
                run.freeze_each(
                    self.atoms
                        .iter()
                        .enumerate()
                        .map(|(at, &(value, kept))| (value, if at == index { sum } else { kept })),
                )
            }
            None => run.with(self.atoms, (atom, store.coefficient(coefficient.clone()))),
        };
        Linear { atoms, ..self }
    }

    /// The constant, where there is no atom.
    fn closed(self, store: &Store) -> Option<Coefficient> {
        self.atoms
            .iter()
            .all(|(_, coefficient)| store.rational(*coefficient).is_zero())
            .then_some(self.constant)
    }
}

/// What the head of a value is to a linear form.
enum Read {
    /// The sum of these parts, each with its coefficient, and a constant.
    Parts(Rational, Vec<(Value, Rational)>),
    /// A product: the parts of a sum where one factor is closed.
    Product(Value, Value),
    /// An atom.
    Atom,
}

/// The system an operation is stated of, as conversion reads it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum System {
    Natural,
    Integer,
    Fraction,
}

impl<'w, 'b> Reader<'w, 'b> {
    /// The operation a value is a call of, with its operands and the
    /// system it is of, where it is called with every argument.
    pub(crate) fn operation(self, value: Value) -> Option<(Operation, System, Vec<Value>)> {
        let (operation, system, arguments) = self.operation_of(value)?;
        let system = match self.known(system)? {
            Known::Natural => System::Natural,
            Known::Integer { .. } => System::Integer,
            Known::Fraction { .. } => System::Fraction,
            _ => return None,
        };
        Some((operation, system, arguments))
    }

    /// The operation a value is a call of, with the member of the system
    /// it is stated of and its operands, where it is called with every
    /// argument.
    pub(crate) fn operation_of(self, value: Value) -> Option<(Operation, Global, Vec<Value>)> {
        let Node::Waits {
            head: Head::Global(global, instance),
            ..
        } = self.store().node(value)
        else {
            return None;
        };
        let Some(Known::Operation { operation, of }) = self.known(global) else {
            return None;
        };
        let (_, _, arguments) = self.applied(value)?;
        if self.declared_binders(global) != Some(arguments.len()) {
            return None;
        }
        let (system, _) = self.global(global.source, instance, of, None);
        Some((operation, system, arguments))
    }

    /// Whether a value is a number by its head as it stands: a number of
    /// the `Natural`, a constructor of the `Integer`, or a call of an
    /// operation that gives a number.
    pub fn is_number(self, value: Value) -> bool {
        match self.store().node(value) {
            Node::Natural { .. } | Node::Offset { .. } => true,
            Node::Rigid { .. } => self.integer_constructor(value).is_some(),
            Node::Waits { .. } => self.operation(value).is_some_and(|(operation, ..)| {
                !matches!(operation, Operation::Less | Operation::LessOrEqual { .. })
            }),
            _ => false,
        }
    }

    /// The constructor of the `Integer` a value is, by its number, with
    /// its field.
    pub(crate) fn integer_constructor(self, value: Value) -> Option<(u32, Value)> {
        let Node::Rigid {
            global, arguments, ..
        } = self.store().node(value)
        else {
            return None;
        };
        let block = self.world.source(global.source);
        let Some(Declaration::Constructor { former, number, .. }) =
            block.declaration(global.member)
        else {
            return None;
        };
        if !matches!(block.known(former), Some(Known::Integer { .. })) {
            return None;
        }
        match *self.store().list(arguments) {
            [field] => Some((number, field)),
            _ => None,
        }
    }

    /// What the head of a value, as it stands, is to a linear form.
    fn linear_head(self, value: Value) -> Read {
        let store = self.store();
        let one = || Rational::whole(Integer::ONE);
        match store.node(value) {
            Node::Natural { magnitude, .. } => Read::Parts(
                Rational::whole(Integer::from_natural(store.words(magnitude))),
                Vec::new(),
            ),
            Node::Offset { by, rest, .. } => Read::Parts(
                Rational::whole(Integer::from_natural(store.words(by))),
                vec![(rest, one())],
            ),
            Node::Rigid { .. } => match self.integer_constructor(value) {
                Some((0, field)) => Read::Parts(Rational::ZERO, vec![(field, one())]),
                Some((_, field)) => Read::Parts(one().negated(), vec![(field, one().negated())]),
                None => Read::Atom,
            },
            Node::Waits { .. } => {
                let Some((operation, system, operands)) = self.operation(value) else {
                    return Read::Atom;
                };
                match (operation, system, &operands[..]) {
                    (Operation::Sum, _, [a, b]) => {
                        Read::Parts(Rational::ZERO, vec![(*a, one()), (*b, one())])
                    }
                    (Operation::Product { .. }, _, [a, b]) => Read::Product(*a, *b),
                    (Operation::Negation, _, [x]) => {
                        Read::Parts(Rational::ZERO, vec![(*x, one().negated())])
                    }
                    (Operation::SignedDifference { .. }, _, [a, b])
                    | (Operation::Difference, System::Integer | System::Fraction, [a, b, ..]) => {
                        Read::Parts(Rational::ZERO, vec![(*a, one()), (*b, one().negated())])
                    }
                    (Operation::Half, System::Fraction, [x]) => Read::Parts(
                        Rational::ZERO,
                        vec![(*x, Rational::new(Integer::ONE, Integer::from(2)))],
                    ),
                    _ => Read::Atom,
                }
            }
            _ => Read::Atom,
        }
    }

    /// `form` plus `value` times `scale`. A loop over the parts met,
    /// each opened one step at a time, on a worklist of the parts with
    /// their scales.
    #[waits]
    fn read_linear(
        self,
        value: Value,
        scale: Coefficient,
        form: Linear<'w>,
    ) -> Result<Linear<'w>, Wrong> {
        let store = self.store();
        let mut form = form;
        let mut pending = Chain::EMPTY.with(self, (value, scale));
        while let Some(((value, scale), rest)) = pending.pop() {
            pending = rest;
            let product = match self.linear_head(value) {
                Read::Parts(constant, parts) => {
                    let scale = store.rational(scale);
                    form = form.plus(store, &constant.times(scale));
                    for (part, coefficient) in parts {
                        let coefficient = store.coefficient(coefficient.times(scale));
                        pending = pending.with(self, (part, coefficient));
                    }
                    continue;
                }
                Read::Product(a, b) => Some((a, b)),
                Read::Atom => None,
            };
            let Some((a, b)) = product else {
                // An operation not read linearly is an atom as written,
                // unless it computes to a number.
                let next = if self.operation(value).is_some() {
                    let head = self.weak_head(value).await?;
                    (head != value && !matches!(self.linear_head(head), Read::Atom)).then_some(head)
                } else {
                    self.open(value).await?
                };
                match next {
                    Some(next) => pending = pending.with(self, (next, scale)),
                    None => form = form.add_atom(self, store, value, store.rational(scale)),
                }
                continue;
            };
            let mut by = None;
            for index in 0..2 {
                let (factor, other) = [(a, b), (b, a)][index];
                let one = store.coefficient(Rational::whole(Integer::ONE));
                let alone = self.read_linear(factor, one, Linear::zero(store)).await?;
                if let Some(constant) = alone.closed(store) {
                    by = Some((constant, other));
                    break;
                }
            }
            match by {
                Some((constant, other)) => {
                    let scaled = store.rational(constant).times(store.rational(scale));
                    pending = pending.with(self, (other, store.coefficient(scaled)));
                }
                None => form = form.add_atom(self, store, value, store.rational(scale)),
            }
        }
        Ok(form)
    }
}

impl Reader<'_, '_> {
    /// The number a value is, where it is closed: its linear form has no
    /// atom.
    #[waits]
    pub fn closed_number(self, value: Value) -> Result<Option<Rational>, Wrong> {
        let store = self.store();
        let one = store.coefficient(Rational::whole(Integer::ONE));
        let form = self.read_linear(value, one, Linear::zero(store)).await?;
        Ok(form
            .closed(store)
            .map(|constant| store.rational(constant).clone()))
    }
}

impl<'w> Comparing<'w, '_> {
    /// Whether two values that do not compare as they stand are one
    /// linear form: not where neither is a number by its head, as it
    /// stands or at its weak head. Two atoms are one where they compare,
    /// each compared with those after it that no atom before took. Where
    /// they are one, `needs` extended with what that needs.
    #[waits]
    pub(crate) fn linear_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<Option<Array<Need>>, Wrong> {
        let reader = self.reader;
        if !reader.is_number(left) && !reader.is_number(right) {
            let left_head = reader.weak_head(left).await?;
            let right_head = reader.weak_head(right).await?;
            if !reader.is_number(left_head) && !reader.is_number(right_head) {
                return Ok(None);
            }
        }
        let store = reader.store();
        let one = store.coefficient(Rational::whole(Integer::ONE));
        let form = reader.read_linear(left, one, Linear::zero(store)).await?;
        let minus_one = store.coefficient(Rational::whole(Integer::ONE).negated());
        let form = reader.read_linear(right, minus_one, form).await?;
        if !store.rational(form.constant).is_zero() {
            return Ok(None);
        }
        let atoms = self.freeze_each(
            form.atoms
                .iter()
                .copied()
                .filter(|(_, coefficient)| !store.rational(*coefficient).is_zero()),
        );
        let mut needs = needs;
        // Each atom taken by one before it, by their indices.
        let mut taken: FrozenArray<(usize, usize)> = FrozenArray::new();
        for at in 0..atoms.len() {
            if is_taken(&taken, at) {
                continue;
            }
            for other in at + 1..atoms.len() {
                if is_taken(&taken, other) {
                    continue;
                }
                let pair = (atoms[at].0, atoms[other].0);
                // The two values themselves, each its one atom, are what
                // is being compared: they were found not one as they
                // stand.
                let asked = pair == (left, right) || pair == (right, left);
                if asked {
                    continue;
                }
                let same = self
                    .same(needs, rows, depth, pair, Comparison::Same)
                    .await?;
                if let Some(extended) = same {
                    needs = extended;
                    taken = taken.push(self, (at, other));
                }
            }
            let mut sum = store.rational(atoms[at].1).clone();
            for (by, atom) in taken.iter() {
                if *by == at {
                    sum = sum.plus(store.rational(atoms[*atom].1));
                }
            }
            if !sum.is_zero() {
                return Ok(None);
            }
        }
        Ok(Some(needs))
    }
}

/// Whether an atom was taken by one before it.
fn is_taken(taken: &[(usize, usize)], atom: usize) -> bool {
    taken.iter().any(|(_, other)| *other == atom)
}
