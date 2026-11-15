//! The arithmetic of conversion (`language/theory.md`, Conversion and
//! equality, Arithmetic): two numbers convert where they are one linear
//! form, a constant plus atoms with coefficients.
//!
//! A value is read by its head, opened: a closed number is a constant,
//! `k` more than a value is `k` and that value, `.Successor(m)` is
//! `m + 1`, `.NonNegative(m)` is `m` and `.Negative(p)` is `-(p + 1)`,
//! a call of the sum is the sum of its two forms, a call of the signed
//! difference is their difference, and a call of the product with a
//! closed factor is the other form times it. Each of those is a member
//! the block states and `numbers.rs` checks by its equations. Anything
//! else is an atom. Two forms are one where their constants are equal
//! and their atoms pair off, each with an atom of the other side that
//! converts with it and has the same coefficient. The rule reads no
//! hypothesis and solves no unknown: a form that meets one is not read,
//! and the two values are compared as any others.
//!
//! It is asked of a pair one of whose values has such a head, before the
//! pair is compared by its parts, and once for the pairs that come of
//! it (`convert.rs`, `compare_pairs`).
//!
//! Time: O(the heads read) to read a form, each coefficient costing its
//! words and each value read looked up among those that wait to be read,
//! then O(a·b) comparisons for forms of `a` and `b` atoms. A value that
//! computes costs its computing, once. Space: the two forms.

use std::cmp::Ordering;

use luminus_structures::natural;
use luminus_terms::{Declaration, Known, Operation};

use crate::rules::check::Check;
use crate::rules::numbers::{Computed, Layer};
use crate::rules::run::{Conversion, Part, Run, Wrong};
use crate::rules::value::{LiteralNode, Value};

/// An integer: a magnitude, and whether it is below zero. Zero is never
/// negative.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Signed {
    negative: bool,
    magnitude: Vec<u32>,
}

impl Signed {
    const ZERO: Self = Self {
        negative: false,
        magnitude: Vec::new(),
    };

    fn one() -> Self {
        Self {
            negative: false,
            magnitude: vec![1],
        }
    }

    fn negated(&self) -> Self {
        Self {
            negative: !self.negative && !self.magnitude.is_empty(),
            magnitude: self.magnitude.clone(),
        }
    }

    fn plus(&self, other: &Self) -> Self {
        if self.negative == other.negative {
            return Self {
                negative: self.negative,
                magnitude: natural::sum(&self.magnitude, &other.magnitude),
            };
        }
        let (greater, lesser) = match natural::compare(&self.magnitude, &other.magnitude) {
            Ordering::Less => (other, self),
            _ => (self, other),
        };
        let magnitude =
            natural::difference(&greater.magnitude, &lesser.magnitude).expect("the greater");
        Self {
            negative: greater.negative && !magnitude.is_empty(),
            magnitude,
        }
    }

    fn times(&self, factor: &[u32]) -> Self {
        let magnitude = natural::product(&self.magnitude, factor);
        Self {
            negative: self.negative && !magnitude.is_empty(),
            magnitude,
        }
    }
}

/// Adds a value still to read, with its coefficient, to those that
/// wait: a value that waits already is read once, with the sum of the
/// two coefficients. Without it `r + r`, where `r` is itself such a sum,
/// is read twice at each level, 2^n times at n levels.
fn waits<U: PartialEq>(work: &mut Vec<(Value<U>, Signed)>, value: Value<U>, coefficient: Signed) {
    match work.iter_mut().find(|(waiting, _)| *waiting == value) {
        Some((_, sum)) => *sum = sum.plus(&coefficient),
        None => work.push((value, coefficient)),
    }
}

/// A constant plus atoms with coefficients, none of them zero.
struct Linear<U> {
    constant: Signed,
    atoms: Vec<(Value<U>, Signed)>,
    /// Whether the value is its one atom, with nothing of arithmetic
    /// read on the way.
    alone: bool,
}

/// Two numbers read as natural forms (`natural_form`) once the lesser
/// of their closed parts is dropped from both, which is injectivity of
/// `.Successor` that many times: what is left of each, as a value and as
/// a layer, and whether anything was dropped.
pub(crate) struct Cancelled<U> {
    pub(crate) one: Layer<U>,
    pub(crate) other: Layer<U>,
    pub(crate) left: Value<U>,
    pub(crate) right: Value<U>,
    pub(crate) dropped: bool,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether a value is a number of the `Natural`: a closed one, or a
    /// closed number more than a value. O(1).
    pub(crate) fn is_natural_literal(&self, value: Value<R::Unknown>) -> bool {
        match value {
            Value::Literal(literal) => matches!(
                self.state.region.literals[literal.0],
                LiteralNode::Natural { .. } | LiteralNode::Offset { .. }
            ),
            _ => false,
        }
    }

    /// Two numbers with the lesser of their closed parts dropped from
    /// both (`Cancelled`): None where what is left differs, two closed
    /// numbers that are not one or zero against more than a value. None
    /// too, as `Ok(None)` of the outer answer, where neither side says
    /// what `Natural` it is of. O(the words of the numbers).
    pub(crate) fn cancelled(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Option<Option<Cancelled<R::Unknown>>>, Wrong> {
        let (mut one, mut other) = (self.natural_form(left)?, self.natural_form(right)?);
        let Some(of) = one.of.or(other.of) else {
            return Ok(None);
        };
        let lesser = match natural::compare(&one.closed, &other.closed) {
            std::cmp::Ordering::Greater => other.closed.clone(),
            _ => one.closed.clone(),
        };
        for form in [&mut one, &mut other] {
            form.closed = natural::difference(&form.closed, &lesser).expect("the lesser");
        }
        let differ = match (one.rest, other.rest) {
            (None, None) => !(one.closed.is_empty() && other.closed.is_empty()),
            (None, Some(_)) => !other.closed.is_empty(),
            (Some(_), None) => !one.closed.is_empty(),
            (Some(_), Some(_)) => false,
        };
        if differ {
            return Ok(Some(None));
        }
        let mut side = |form: &Layer<R::Unknown>| match form.rest {
            Some(rest) => self.state.more(of, &form.closed, rest),
            None => self.state.number(of, &form.closed),
        };
        let (left, right) = (side(&one), side(&other));
        Ok(Some(Some(Cancelled {
            one,
            other,
            left,
            right,
            dropped: !lesser.is_empty(),
        })))
    }

    /// A value read as a number through every layer: its closed part,
    /// and what that is more than, opened, where it is not closed.
    /// O(the layers, each costing the words of its closed part).
    /// A value of the `Natural` as the closed number it computes to, in
    /// words; none where it is more than a value that is no number.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn closed_natural(&mut self, value: Value<R::Unknown>) -> Result<Option<Vec<u32>>, Wrong> {
        let form = self.natural_form(value)?;
        Ok(form.rest.is_none().then_some(form.closed))
    }

    pub(crate) fn natural_form(
        &mut self,
        mut value: Value<R::Unknown>,
    ) -> Result<Layer<R::Unknown>, Wrong> {
        let mut form = Layer {
            closed: Vec::new(),
            rest: None,
            of: None,
        };
        loop {
            self.state.step()?;
            let head = self.weak_head(value)?;
            let layer = self.state.layer(&self.run, head);
            form.of = form.of.or(layer.of);
            match (layer.of, layer.rest) {
                // No number: it is what the rest is more than.
                (None, _) => {
                    form.rest = Some(head);
                    return Ok(form);
                }
                (Some(_), None) => {
                    form.closed = natural::sum(&form.closed, &layer.closed);
                    return Ok(form);
                }
                (Some(_), Some(rest)) => {
                    form.closed = natural::sum(&form.closed, &layer.closed);
                    value = rest;
                }
            }
        }
    }

    /// The constructor of an `Integer` a value is written with, and its
    /// field.
    pub(crate) fn integer_constructor(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Option<(u32, Value<R::Unknown>)> {
        let Value::Rigid(rigid) = value else {
            return None;
        };
        let node = self.state.region.rigids[rigid.0];
        let Declaration::Constructor { number, .. } =
            self.state
                .declaration(&self.run, node.global(), Part::Kind)?
        else {
            return None;
        };
        let former = self.state.former_of(&self.run, node.global())?;
        if !matches!(self.known_name(former), Some(Known::Integer { .. })) {
            return None;
        }
        let arguments = node.arguments.filter(|arguments| arguments.count == 1)?;
        Some((number, self.state.region.value(arguments.start)?))
    }

    /// A value read as a closed integer: whether it is below zero, and
    /// its magnitude; none where it is not closed. O(what `linear`
    /// reads).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn closed_integer(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Option<(bool, Vec<u32>)>, Wrong> {
        Ok(match self.linear(value, true)? {
            Some(form) if form.atoms.is_empty() => {
                Some((form.constant.negative, form.constant.magnitude))
            }
            _ => None,
        })
    }

    /// Whether a value, as it stands, has a head the arithmetic reads:
    /// a number, a constructor of a number, or a call of the sum, of
    /// the product or of the signed difference. O(1).
    pub(crate) fn is_arithmetic(&mut self, value: Value<R::Unknown>) -> bool {
        match value {
            Value::Literal(_) => self.is_natural_literal(value),
            Value::Rigid(_) => {
                self.state.layer(&self.run, value).of.is_some()
                    || self.integer_constructor(value).is_some()
            }
            Value::Neutral(neutral) => matches!(
                self.state
                    .computed_call(&self.run, neutral)
                    .map(|call| call.computed),
                Some(
                    Computed::Operation(Operation::Sum)
                        | Computed::Operation(Operation::Product { .. })
                        | Computed::Operation(Operation::SignedDifference { .. })
                )
            ),
            _ => false,
        }
    }

    /// The linear form of a value; none where reading it meets an
    /// unknown.
    fn linear(
        &mut self,
        value: Value<R::Unknown>,
        opens: bool,
    ) -> Result<Option<Linear<R::Unknown>>, Wrong> {
        let mut form = Linear {
            constant: Signed::ZERO,
            atoms: Vec::new(),
            alone: false,
        };
        let mut heads = 0_usize;
        let mut work = vec![(value, Signed::one())];
        while let Some((value, coefficient)) = work.pop() {
            // A value that computes is read at its weak head, which its
            // cell keeps. One that waits is opened a step at a time, and
            // read at the first head the arithmetic knows: a call of the
            // sum that waits on its first operand opens to a `match`,
            // which says nothing.
            let mut head = self.state.force(&self.run, value)?;
            if opens {
                let weak = self.weak_head(head)?;
                if !matches!(weak, Value::Neutral(_)) {
                    head = weak;
                }
            }
            let call = loop {
                self.state.step()?;
                if self.state.flexible(head).is_some() {
                    return Ok(None);
                }
                let call = match head {
                    Value::Neutral(neutral) => {
                        self.state.computed_call(&self.run, neutral).filter(|call| {
                            matches!(
                                call.computed,
                                Computed::Operation(Operation::Sum)
                                    | Computed::Operation(Operation::Product { .. })
                                    | Computed::Operation(Operation::SignedDifference { .. })
                            )
                        })
                    }
                    _ => None,
                };
                if call.is_some() || self.is_arithmetic(head) {
                    break call;
                }
                if !opens {
                    break None;
                }
                match self.opened_value(head)? {
                    Some(next) => head = self.state.force(&self.run, next)?,
                    None => break None,
                }
            };
            heads += 1;
            let layer = self.state.layer(&self.run, head);
            if layer.of.is_some() {
                form.constant = form.constant.plus(&coefficient.times(&layer.closed));
                if let Some(rest) = layer.rest {
                    waits(&mut work, rest, coefficient);
                }
                continue;
            }
            if let Some((number, field)) = self.integer_constructor(head) {
                if number == crate::rules::numbers::NEGATIVE {
                    form.constant = form.constant.plus(&coefficient.negated());
                    waits(&mut work, field, coefficient.negated());
                } else {
                    waits(&mut work, field, coefficient);
                }
                continue;
            }
            match call.map(|call| (call.computed, call)) {
                Some((Computed::Operation(Operation::Sum), call)) => {
                    for position in 0..2 {
                        let operand = self.state.operand(&call, position)?;
                        waits(&mut work, operand, coefficient.clone());
                    }
                }
                Some((Computed::Operation(Operation::SignedDifference { .. }), call)) => {
                    let (left, right) =
                        (self.state.operand(&call, 0)?, self.state.operand(&call, 1)?);
                    waits(&mut work, left, coefficient.clone());
                    waits(&mut work, right, coefficient.negated());
                }
                Some((Computed::Operation(Operation::Product { .. }), call)) => {
                    let factors = [self.state.operand(&call, 0)?, self.state.operand(&call, 1)?];
                    let mut read = false;
                    for (factor, other) in [(0, 1), (1, 0)] {
                        // A factor is closed where it is a number as it
                        // stands, or opens to one.
                        let closed = if opens {
                            self.natural_form(factors[factor])?
                        } else {
                            let factor = self.state.force(&self.run, factors[factor])?;
                            self.state.layer(&self.run, factor)
                        };
                        if closed.of.is_some() && closed.rest.is_none() {
                            waits(&mut work, factors[other], coefficient.times(&closed.closed));
                            read = true;
                            break;
                        }
                    }
                    if !read {
                        self.atom(&mut form, head, coefficient, opens)?;
                    }
                }
                _ => self.atom(&mut form, head, coefficient, opens)?,
            }
        }
        form.atoms
            .retain(|(_, coefficient)| !coefficient.magnitude.is_empty());
        form.alone = heads == 1 && form.atoms.len() == 1;
        Ok(Some(form))
    }

    /// Adds an atom to a form: to the atom it converts with, where the
    /// form has one.
    fn atom(
        &mut self,
        form: &mut Linear<R::Unknown>,
        atom: Value<R::Unknown>,
        coefficient: Signed,
        opens: bool,
    ) -> Result<(), Wrong> {
        for (known, sum) in &mut form.atoms {
            if self.atoms_one(*known, atom, opens)? {
                *sum = sum.plus(&coefficient);
                return Ok(());
            }
        }
        form.atoms.push((atom, coefficient));
        Ok(())
    }

    /// Whether two atoms are one: by conversion, or as they are written
    /// where nothing is opened.
    fn atoms_one(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        opens: bool,
    ) -> Result<bool, Wrong> {
        if opens {
            self.converts_as_it_stands(left, right)
        } else {
            Ok(self.as_written(left, right)? == Conversion::Equal)
        }
    }

    /// Whether two values are one linear form; none where a form meets
    /// an unknown, and the values are compared as any others. `opens`
    /// says a value may be opened to find its head: without it each is
    /// read as it stands, and so are the atoms.
    pub(crate) fn linear_one(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        opens: bool,
    ) -> Result<Option<bool>, Wrong> {
        let (Some(left), Some(mut right)) = (self.linear(left, opens)?, self.linear(right, opens)?)
        else {
            return Ok(None);
        };
        if left.constant != right.constant || left.atoms.len() != right.atoms.len() {
            return Ok(Some(false));
        }
        // Two values that are each their one atom are compared as any
        // others, and not here again.
        if left.alone && right.alone {
            return Ok(None);
        }
        for (atom, coefficient) in left.atoms {
            let mut found = None;
            for (position, (other, of_other)) in right.atoms.iter().enumerate() {
                if *of_other == coefficient && self.atoms_one(atom, *other, opens)? {
                    found = Some(position);
                    break;
                }
            }
            match found {
                Some(position) => {
                    right.atoms.swap_remove(position);
                }
                None => return Ok(Some(false)),
            }
        }
        Ok(Some(true))
    }
}
