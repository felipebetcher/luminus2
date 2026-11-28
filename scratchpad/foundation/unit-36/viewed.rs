//! The two moves of a view (`language/memory.md`, Views): a cell of a
//! some-type `S`, a tuple of its parameters left out, erased, then the
//! value of type `B(q)`, taken at `B(q)` and back, at the same part.
//!
//! **The address of a view** is `retype(T = S, U = B(q), at, fits)` of
//! `memory.lus`: an address grants nothing, and the layout of `S` is that
//! of `B(q)` at every `q`, since erased fields take no bytes. The step
//! reader reads it as a step of its own (`cells.rs`, `address_step`,
//! `AddressStep::View`).
//!
//! **The rule** (`Primitive::Viewed`): its parts are the type it states,
//! the values `q` the view is at, each at its binder of `S`, where
//! nothing is counted, and the token. Into the view, the token is
//! `Access(at, c, part, T = S)` and the type stated
//! `Access(view, c', part, T = U)`; back, the two are swapped. The rule
//! checks that `view` is a view of `at`, that `U` is `B(q)`, and that the
//! contents are one: both `.Uninitialized`, or `c` is `.Initialized` of a
//! tuple whose parameters are `q` and whose value is that of `c'`. So an
//! empty cell is taken at any `q`, and a full one only at the parameters
//! its content packs. A content that is neither constructor is refused.
//!
//! What it takes on trust, as the cut does: that the two accesses are
//! one, which `model/README.md` lists among the forms the checker has
//! built in.
//!
//! Time: O(the binders of `S`), each given a value and compared once.

use luminus_terms::{Class, Primitive};

use crate::rules::cells::AddressStep;
use crate::rules::check::Check;
use crate::rules::count::Spot;
use crate::rules::parts::{PartAt, PartStep, Parts};
use crate::rules::run::{Refusal, Wrong};
use crate::rules::typed::{Fresh, Typed};
use crate::rules::value::Value;

type Rule<T> = Result<T, Refusal>;

/// Which part the rule of a move of a view asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ViewedPart {
    /// The type it states, the access it gives.
    Type,
    /// The value of the parameter of `S` of this place.
    Value(usize),
    /// The token it takes.
    Token,
}

/// The rule of a move of a view in work.
pub struct Viewed {
    node: Fresh,
    place: Spot,
    into: bool,
    count: usize,
    stated: Option<(Typed, Value)>,
    values: Vec<Typed>,
}

impl<'s> Check<'s> {
    /// The rule of a move of a view, `into` it or back, over `count`
    /// values of the parameters of the some-type. Its first step asks the
    /// type stated (`Viewed`).
    pub fn viewed(&mut self, node: Fresh, into: bool, count: usize) -> PartStep<Viewed> {
        // What it moves stands where it begins, not where its parts end.
        let place = self.count.place;
        self.enter_type();
        PartStep::asks(
            Box::new(Viewed {
                node,
                place,
                into,
                count,
                stated: None,
                values: Vec::with_capacity(count),
            }),
            PartAt::Any,
        )
    }

    /// Checks a move of a view: `whole`, an access at the some-type, and
    /// `view`, an access at its view, at `values`.
    fn view_stands(&mut self, whole: Value, view: Value, values: &[Value]) -> Rule<()> {
        let (Some([some, at, content, part]), Some([full, address, viewed, its_part])) =
            (self.access_parts(whole)?, self.access_parts(view)?)
        else {
            return Err(Wrong::View.into());
        };
        let Some((of, AddressStep::View { from, .. })) = self.address_step(address)? else {
            return Err(Wrong::View.into());
        };
        self.fits_alone(of, at)?;
        self.fits_alone(from, some)?;
        self.fits_alone(part, its_part)?;
        if self.some_type(some)? != Some(values.len() as u32 + 1) {
            return Err(Wrong::View.into());
        }
        let Value::TupleType(closure) = self.weak_head(some)? else {
            return Err(Wrong::View.into());
        };
        let mut telescope = self.telescope_of(closure)?;
        for &value in values {
            self.give(&mut telescope, value)?;
        }
        let value_type = self.parameter(&telescope)?;
        self.fits_alone(value_type, full)?;
        match (self.content_value(content)?, self.content_value(viewed)?) {
            (Some(None), Some(None)) => Ok(()),
            (Some(Some(packed)), Some(Some(value))) => {
                for (position, &given) in values.iter().enumerate() {
                    let field = self.field_of(packed, position as u32)?;
                    self.fits_alone(field, given)?;
                }
                let field = self.field_of(packed, values.len() as u32)?;
                self.fits_alone(field, value)
            }
            _ => Err(Wrong::View.into()),
        }
    }

    /// The type of the binder of a some-type at `position`, given the
    /// values before it.
    fn view_binder(&mut self, some: Value, values: &[Value]) -> Rule<Value> {
        let Value::TupleType(closure) = self.weak_head(some)? else {
            return Err(Wrong::View.into());
        };
        let mut telescope = self.telescope_of(closure)?;
        for &value in values {
            self.give(&mut telescope, value)?;
        }
        if self.next_binder(&telescope)?.mark != Some(Class::Ghost) {
            return Err(Wrong::View.into());
        }
        Ok(self.parameter(&telescope)?)
    }

    /// The some-type a move of a view stated is of: of the access it
    /// gives back, or of the address of the view it gives.
    fn viewed_some(&mut self, into: bool, stated: Value) -> Rule<Value> {
        let Some([of, address, ..]) = self.access_parts(stated)? else {
            return Err(Wrong::View.into());
        };
        if !into {
            return Ok(of);
        }
        let Some((_, AddressStep::View { from, .. })) = self.address_step(address)? else {
            return Err(Wrong::View.into());
        };
        Ok(from)
    }
}

impl crate::rules::undecided::sealed::Sealed for Viewed {}

impl Parts for Viewed {
    type Part = ViewedPart;

    fn asked(&self) -> ViewedPart {
        match self.stated {
            None => ViewedPart::Type,
            Some(_) if self.values.len() < self.count => ViewedPart::Value(self.values.len()),
            Some(_) => ViewedPart::Token,
        }
    }

    /// # Errors
    ///
    /// `NotAType`, `View` where the two accesses are not one, and what
    /// comparing them refuses.
    fn taken<'s>(mut self: Box<Self>, check: &mut Check<'s>, part: Typed) -> Rule<PartStep<Self>> {
        match self.asked() {
            ViewedPart::Type => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                check.leave();
                let stated = check.value(&part)?;
                self.stated = Some((part, stated));
            }
            ViewedPart::Value(_) => {
                check.take(&part)?;
                check.leave();
                let (_, stated) = self.stated.ok_or(Wrong::Malformed)?;
                let some = check.viewed_some(self.into, stated)?;
                let given: Vec<Value> = self
                    .values
                    .iter()
                    .map(|value| check.value(value))
                    .collect::<Result<_, _>>()?;
                let binder = check.view_binder(some, &given)?;
                check.fits_alone(part.type_(), binder)?;
                self.values.push(part);
            }
            ViewedPart::Token => {
                check.take(&part)?;
                check.leave();
                let (type_, stated) = self.stated.ok_or(Wrong::Malformed)?;
                let values: Vec<Value> = self
                    .values
                    .iter()
                    .map(|value| check.value(value))
                    .collect::<Result<_, _>>()?;
                let (whole, view) = match self.into {
                    true => (part.type_(), stated),
                    false => (stated, part.type_()),
                };
                check.view_stands(whole, view, &values)?;
                check.moved(self.place);
                let type_here = check.here(&type_);
                let mut written: Vec<_> = self.values.iter().map(|value| check.here(value)).collect();
                written.push(check.here(&part));
                let into = self.into;
                return Ok(PartStep::Typed(check.typed(self.node, stated, None, |builder| {
                    builder.primitive(Primitive::Viewed { into }, type_here, &written)
                })));
            }
        }
        // The values and the token are asked where nothing is counted,
        // but the token, given as to a binder of its type.
        match self.asked() {
            ViewedPart::Token => {
                let (_, stated) = self.stated.ok_or(Wrong::Malformed)?;
                check.token_begins(stated)?;
            }
            _ => check.enter_type(),
        }
        Ok(PartStep::asks(self, PartAt::Any))
    }
}
