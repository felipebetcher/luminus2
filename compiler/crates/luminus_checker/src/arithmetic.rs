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
//! then O(atoms²) comparisons of atoms. Space: the atoms.

use luminus_structures::{Integer, Rational};
use luminus_terms::{Declaration, Known, Operation, Read as _};

use luminus_rules::{Owned, Values, waits};

use crate::convert::{Comparing, Comparison, Need};
use crate::evaluate::Reader;
use crate::values::{Coefficient, Global, Head, Node, Value};
use crate::waiting::step;
use crate::world::Wrong;

/// A constant plus atoms with coefficients.
#[derive(Clone)]
struct Linear {
    constant: Rational,
    /// Each atom once, by its handle.
    atoms: Vec<(Value, Rational)>,
}

impl Default for Linear {
    fn default() -> Self {
        Linear {
            constant: Rational::ZERO,
            atoms: Vec::new(),
        }
    }
}

impl Linear {
    fn add_atom(&mut self, atom: Value, coefficient: Rational) {
        match self.atoms.iter_mut().find(|(at, _)| *at == atom) {
            Some((_, kept)) => *kept = kept.plus(&coefficient),
            None => self.atoms.push((atom, coefficient)),
        }
    }

    /// The constant, where there is no atom.
    fn closed(&self) -> Option<&Rational> {
        self.atoms
            .iter()
            .all(|(_, coefficient)| coefficient.is_zero())
            .then_some(&self.constant)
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

    /// `value` times `scale`, added to `form`. A loop over the parts met,
    /// each opened one step at a time.
    #[waits]
    fn read_linear(
        self,
        value: Value,
        scale: Coefficient,
        form: Owned<Linear>,
    ) -> Result<(), Wrong> {
        let store = self.store();
        let pending = Owned::new(run, vec![(value, store.rational(scale).clone())]);
        // The scale of the part in work.
        let scale = Owned::new(run, Rational::ZERO);
        while let Some(value) = pending.with(run, |pending| {
            pending.pop().map(|(value, popped)| {
                scale.with(run, |scale| *scale = popped);
                value
            })
        }) {
            step(run)?;
            let product = match self.linear_head(value) {
                Read::Parts(constant, parts) => {
                    let scale = scale.get(run);
                    form.with(run, |form| {
                        form.constant = form.constant.plus(&constant.times(&scale));
                    });
                    pending.with(run, |pending| {
                        pending.extend(
                            parts
                                .into_iter()
                                .map(|(part, coefficient)| (part, coefficient.times(&scale))),
                        );
                    });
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
                    Some(next) => {
                        pending.with(run, |pending| pending.push((next, scale.get(run))));
                    }
                    None => form.with(run, |form| form.add_atom(value, scale.get(run))),
                }
                continue;
            };
            let by = Owned::new(run, None::<(Rational, Value)>);
            for index in 0..2 {
                let (factor, other) = [(a, b), (b, a)][index];
                let alone = Owned::new(run, Linear::default());
                let one = store.coefficient(Rational::whole(Integer::ONE));
                self.read_linear(factor, one, alone).await?;
                if let Some(constant) = alone.with(run, |alone| alone.closed().cloned()) {
                    by.with(run, |by| *by = Some((constant, other)));
                    break;
                }
            }
            match by.with(run, Option::take) {
                Some((constant, other)) => pending.with(run, |pending| {
                    pending.push((other, constant.times(&scale.get(run))));
                }),
                None => form.with(run, |form| form.add_atom(value, scale.get(run))),
            }
        }
        Ok(())
    }
}

impl Reader<'_, '_> {
    /// The number a value is, where it is closed: its linear form has no
    /// atom.
    #[waits]
    pub fn closed_number(self, value: Value) -> Result<Option<Rational>, Wrong> {
        let form = Owned::new(run, Linear::default());
        let one = self.store().coefficient(Rational::whole(Integer::ONE));
        self.read_linear(value, one, form).await?;
        Ok(form.with(run, |form| form.closed().cloned()))
    }
}

impl Comparing<'_, '_> {
    /// Whether two values that do not compare as they stand are one
    /// linear form: not where neither is a number by its head, as it
    /// stands or at its weak head. Two atoms are one where they compare,
    /// each compared with those after it that no atom before took.
    #[waits]
    pub(crate) fn linear_same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<bool, Wrong> {
        let reader = self.reader;
        if !reader.is_number(left) && !reader.is_number(right) {
            let left_head = reader.weak_head(left).await?;
            let right_head = reader.weak_head(right).await?;
            if !reader.is_number(left_head) && !reader.is_number(right_head) {
                return Ok(false);
            }
        }
        let store = reader.store();
        let form = Owned::new(run, Linear::default());
        let one = store.coefficient(Rational::whole(Integer::ONE));
        reader.read_linear(left, one, form).await?;
        let minus_one = store.coefficient(Rational::whole(Integer::ONE).negated());
        reader.read_linear(right, minus_one, form).await?;
        let atoms = {
            let form = form.with(run, std::mem::take);
            if !form.constant.is_zero() {
                return Ok(false);
            }
            let atoms = Values::new(run);
            for (atom, coefficient) in form.atoms {
                if !coefficient.is_zero() {
                    atoms.push(run, (atom, store.coefficient(coefficient)));
                }
            }
            atoms
        };
        // Each atom taken by one before it, by their indices.
        let taken: Values<(usize, usize)> = Values::new(run);
        for at in 0..atoms.len(run) {
            if is_taken(taken.read(&run), at) {
                continue;
            }
            for other in at + 1..atoms.len(run) {
                if is_taken(taken.read(&run), other) {
                    continue;
                }
                let pair = (atoms.get(run, at).0, atoms.get(run, other).0);
                // The two values themselves, each its one atom, are what
                // is being compared: they were found not one as they
                // stand.
                let asked = pair == (left, right) || pair == (right, left);
                if !asked
                    && self
                        .same(needs, rows, depth, pair, Comparison::Same)
                        .await?
                {
                    taken.push(run, (at, other));
                }
            }
            let mut sum = store.rational(atoms.get(run, at).1).clone();
            for (by, atom) in taken.read(&run) {
                if *by == at {
                    sum = sum.plus(store.rational(atoms.get(run, *atom).1));
                }
            }
            if !sum.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Whether an atom was taken by one before it.
fn is_taken(taken: &[(usize, usize)], atom: usize) -> bool {
    taken.iter().any(|(_, other)| *other == atom)
}
