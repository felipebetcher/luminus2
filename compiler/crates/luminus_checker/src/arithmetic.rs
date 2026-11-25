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
//! added. A coefficient is held in the form while its numerator and
//! denominator fit 32 bits, and in the region past them, so no coefficient
//! outlives the comparison that read it.

use luminus_structures::Identity as _;
use std::borrow::Cow;

use luminus_structures::{Integer, Rational};
use luminus_terms::{Declaration, Known, Operation};

use luminus_rules::{Array, Chain, FrozenArray, InRun, waits};

use crate::convert::{Comparing, Comparison, Levels, Need};
use crate::evaluate::Reader;
use crate::holes::Holes;
use crate::values::{Global, Head, HolesThrough, Node, Value};
use crate::world::Wrong;

/// A rational number a frame keeps: its numerator and its denominator
/// where each fits 32 bits, and the rational frozen in the run's region
/// where one does not.
#[derive(Clone, Copy)]
enum Coefficient<'w> {
    Small(i32, u32),
    Large(&'w Rational),
}

impl<'w> Coefficient<'w> {
    const ONE: Self = Coefficient::Small(1, 1);
    const MINUS_ONE: Self = Coefficient::Small(-1, 1);
    const ZERO: Self = Coefficient::Small(0, 1);

    /// `rational`, frozen where `run` reads unless it is words.
    fn of(run: impl InRun<'w>, rational: Rational) -> Self {
        match (rational.numerator().small(), rational.denominator().small()) {
            (Some(numerator), Some(denominator)) => {
                match (i32::try_from(numerator), u32::try_from(denominator)) {
                    (Ok(numerator), Ok(denominator)) => Coefficient::Small(numerator, denominator),
                    _ => Coefficient::Large(run.own(rational)),
                }
            }
            _ => Coefficient::Large(run.own(rational)),
        }
    }

    fn rational(self) -> Cow<'w, Rational> {
        match self {
            Coefficient::Small(numerator, denominator) => Cow::Owned(Rational::new(
                Integer::Small(i64::from(numerator)),
                Integer::Small(i64::from(denominator)),
            )),
            Coefficient::Large(rational) => Cow::Borrowed(rational),
        }
    }

    fn is_zero(self) -> bool {
        match self {
            Coefficient::Small(numerator, _) => numerator == 0,
            Coefficient::Large(rational) => rational.is_zero(),
        }
    }
}

/// A constant plus atoms with coefficients: a form is held across waits,
/// its atoms frozen in the run's region.
#[derive(Clone, Copy)]
struct Linear<'w> {
    constant: Coefficient<'w>,
    /// Each atom once, by its handle: two that convert are summed where
    /// the form is read (`Comparing::atoms_cancel`).
    atoms: &'w [(Value, Coefficient<'w>)],
}

impl<'w> Linear<'w> {
    /// The form of no atom and the constant zero.
    fn zero() -> Self {
        Linear {
            constant: Coefficient::ZERO,
            atoms: &[],
        }
    }

    /// This form plus `constant`.
    fn plus(self, run: impl InRun<'w>, constant: &Rational) -> Self {
        Linear {
            constant: Coefficient::of(run, self.constant.rational().plus(constant)),
            ..self
        }
    }

    /// This form plus `atom` times `coefficient`: the atom's coefficient
    /// changed where it is met already, the atom after the others where
    /// it is not. O(atoms), frozen where `run` reads.
    fn add_atom(self, run: impl InRun<'w>, atom: Value, coefficient: Coefficient<'w>) -> Self {
        let atoms = match self.atoms.iter().position(|(at, _)| at.identical(&atom)) {
            Some(index) => {
                let sum = self.atoms[index].1.rational().plus(&coefficient.rational());
                let sum = Coefficient::of(run, sum);
                run.freeze_each(
                    self.atoms
                        .iter()
                        .enumerate()
                        .map(|(at, &(value, kept))| (value, if at == index { sum } else { kept })),
                )
            }
            None => run.with(self.atoms, (atom, coefficient)),
        };
        Linear { atoms, ..self }
    }

    /// The constant, where there is no atom.
    fn closed(self) -> Option<Coefficient<'w>> {
        self.atoms
            .iter()
            .all(|(_, coefficient)| coefficient.is_zero())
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
    #[waits]
    pub(crate) fn operation(
        self,
        value: Value,
    ) -> Result<Option<(Operation, System, Vec<Value>)>, Wrong> {
        let Some((operation, system, arguments)) = self.operation_of(value).await? else {
            return Ok(None);
        };
        let system = match self.known(system) {
            Some(Known::Natural) => System::Natural,
            Some(Known::Integer { .. }) => System::Integer,
            Some(Known::Fraction { .. }) => System::Fraction,
            _ => return Ok(None),
        };
        Ok(Some((operation, system, arguments)))
    }

    /// The operation a value is a call of, with the member of the system
    /// it is stated of and its operands, where it is called with every
    /// argument: each hole at its head read through, no definition
    /// unfolded.
    #[waits]
    pub(crate) fn operation_of(
        self,
        value: Value,
    ) -> Result<Option<(Operation, Global, Vec<Value>)>, Wrong> {
        let read = self.holes_read(value).await?;
        let Node::Waits {
            head: Head::Global(global, instance),
            ..
        } = self.store().node(read)
        else {
            return Ok(None);
        };
        let Some(Known::Operation { operation, of }) = self.known(global) else {
            return Ok(None);
        };
        let binders = self.declared_binders(global).await?;
        let Some((_, _, arguments)) = self.applied(read) else {
            return Ok(None);
        };
        if binders != Some(arguments.len()) {
            return Ok(None);
        }
        let (system, _) = self.global(global.source, instance, of, None);
        Ok(Some((operation, system, arguments)))
    }

    /// Whether a value is a number by its head, each hole there read
    /// through and no definition unfolded: a number of the `Natural`, a
    /// constructor of the `Integer`, or a call of an operation that gives a
    /// number.
    #[waits]
    pub fn is_number(self, value: Value) -> Result<bool, Wrong> {
        let read = self.holes_read(value).await?;
        Ok(match self.store().node(read) {
            Node::Natural { .. } | Node::Offset { .. } => true,
            Node::Rigid { .. } => self.integer_constructor(read).await?.is_some(),
            Node::Waits { .. } => {
                self.operation(read.value())
                    .await?
                    .is_some_and(|(operation, ..)| {
                        !matches!(operation, Operation::Less | Operation::LessOrEqual { .. })
                    })
            }
            _ => false,
        })
    }

    /// The constructor of the `Integer` a value is, by its number, with
    /// its field.
    #[waits]
    pub(crate) fn integer_constructor(
        self,
        read: HolesThrough,
    ) -> Result<Option<(u32, Value)>, Wrong> {
        let Node::Rigid {
            global, arguments, ..
        } = self.store().node(read)
        else {
            return Ok(None);
        };
        let block = self.world.source(global.source);
        let Some((Declaration::Constructor { former, number, .. }, _)) =
            self.declaration_whole(global).await?
        else {
            return Ok(None);
        };
        if !matches!(block.known(former), Some(Known::Integer { .. })) {
            return Ok(None);
        }
        Ok(match *self.store().list(arguments) {
            [field] => Some((number, field)),
            _ => None,
        })
    }

    /// What the head of a value, each hole there read through, is to a
    /// linear form.
    #[waits]
    fn linear_head(self, value: Value) -> Result<Read, Wrong> {
        let store = self.store();
        let one = || Rational::whole(Integer::ONE);
        let read = self.holes_read(value).await?;
        Ok(match store.node(read) {
            Node::Natural { magnitude, .. } => Read::Parts(
                Rational::whole(Integer::from_natural(store.words(magnitude))),
                Vec::new(),
            ),
            Node::Offset { by, rest, .. } => Read::Parts(
                Rational::whole(Integer::from_natural(store.words(by))),
                vec![(rest, one())],
            ),
            Node::Rigid { .. } => match self.integer_constructor(read).await? {
                Some((0, field)) => Read::Parts(Rational::ZERO, vec![(field, one())]),
                Some((_, field)) => Read::Parts(one().negated(), vec![(field, one().negated())]),
                None => Read::Atom,
            },
            Node::Waits { .. } => {
                let Some((operation, system, operands)) = self.operation(read.value()).await?
                else {
                    return Ok(Read::Atom);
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
        })
    }

    /// `form` plus `value` times `scale`. A loop over the parts met,
    /// each opened one step at a time, on a worklist of the parts with
    /// their scales.
    #[waits]
    fn read_linear(
        self,
        value: Value,
        scale: Coefficient<'w>,
        form: Linear<'w>,
    ) -> Result<Linear<'w>, Wrong> {
        let mut form = form;
        let mut pending = Chain::EMPTY.with(self, (value, scale));
        while let Some(((value, scale), rest)) = pending.pop() {
            pending = rest;
            let product = match self.linear_head(value).await? {
                Read::Parts(constant, parts) => {
                    let scale = scale.rational();
                    form = form.plus(self, &constant.times(&scale));
                    for (part, coefficient) in parts {
                        let coefficient = Coefficient::of(self, coefficient.times(&scale));
                        pending = pending.with(self, (part, coefficient));
                    }
                    continue;
                }
                Read::Product(a, b) => Some((a, b)),
                Read::Atom => None,
            };
            let Some((a, b)) = product else {
                // An operation not read linearly is an atom as written,
                // unless it opens to what is read linearly.
                let operation = self.operation(value).await?.is_some();
                let mut next = self.open(value).await?;
                if operation && let Some(opened) = next {
                    let head = self.weak_head(opened).await?.value();
                    let linear = !matches!(self.linear_head(head).await?, Read::Atom);
                    next = linear.then_some(head);
                }
                match next {
                    Some(next) => pending = pending.with(self, (next, scale)),
                    None => form = form.add_atom(self, value, scale),
                }
                continue;
            };
            let mut by = None;
            for index in 0..2 {
                let (factor, other) = [(a, b), (b, a)][index];
                let alone = self
                    .read_linear(factor, Coefficient::ONE, Linear::zero())
                    .await?;
                if let Some(constant) = alone.closed() {
                    by = Some((constant, other));
                    break;
                }
            }
            match by {
                Some((constant, other)) => {
                    let scaled = constant.rational().times(&scale.rational());
                    pending = pending.with(self, (other, Coefficient::of(self, scaled)));
                }
                None => form = form.add_atom(self, value, scale),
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
        let form = self
            .read_linear(value, Coefficient::ONE, Linear::zero())
            .await?;
        if form.closed().is_none() {
            let comparing = Comparing::new(self, Levels::Aside, Holes::Wait);
            let cancel = comparing
                .atoms_cancel(Array::new(), &[], self.depth, (form, None))
                .await?;
            if cancel.is_none() {
                return Ok(None);
            }
        }
        Ok(Some(form.constant.rational().into_owned()))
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
        if !reader.is_number(left).await? && !reader.is_number(right).await? {
            let left_head = reader.weak_head(left).await?;
            let right_head = reader.weak_head(right).await?;
            if !reader.is_number(left_head.value()).await?
                && !reader.is_number(right_head.value()).await?
            {
                return Ok(None);
            }
        }
        let form = reader
            .read_linear(left, Coefficient::ONE, Linear::zero())
            .await?;
        let form = reader
            .read_linear(right, Coefficient::MINUS_ONE, form)
            .await?;
        if !form.constant.is_zero() {
            return Ok(None);
        }
        self.atoms_cancel(needs, rows, depth, (form, Some((left, right))))
            .await
    }

    /// Whether the atoms of `form` cancel: each, with those after it that
    /// compare to it and no atom before took, sums to zero. `asked`, the
    /// two values compared, found not one as they stand, is the pair
    /// no atom is compared as again. Where they cancel, `needs` extended
    /// with what that needs. O(atoms²) comparisons.
    #[waits]
    fn atoms_cancel(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        (form, asked): (Linear<'w>, Option<(Value, Value)>),
    ) -> Result<Option<Array<Need>>, Wrong> {
        let atoms = self.freeze_each(
            form.atoms
                .iter()
                .copied()
                .filter(|(_, coefficient)| !coefficient.is_zero()),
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
                // The two values compared, each its one atom: comparing
                // them again is the comparison that asked.
                let again = asked.is_some_and(|(left, right)| {
                    (pair.0.identical(&left) && pair.1.identical(&right))
                        || (pair.0.identical(&right) && pair.1.identical(&left))
                });
                if again {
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
            let mut sum = atoms[at].1.rational().into_owned();
            for (by, atom) in taken.iter() {
                if *by == at {
                    sum = sum.plus(&atoms[*atom].1.rational());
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
