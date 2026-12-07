//! Views of a cell of a some-type (`language/memory.md`, Views): a
//! some-type `S` is a tuple type of the binders it leaves out, each
//! erased, then the value, of type `B(q)` at their values `q`. Its layout
//! is the value's at every `q`, since erased fields take no bytes
//! (`language/compilation.md`, Layout), so a view runs nothing.
//!
//! **The address of a view** (`Primitive::View`): an address `at` of `S`
//! and values `q`, each of its binder's type at the values before it,
//! where nothing runs; its type is the one it states, which the rule
//! checks is `Pointer(B(q))`. It asks no layout: an address grants
//! nothing, and only a move of a view makes a token at it. Its value is
//! the address eliminated by the view (`Elimination::Address`, `Addressed::View`), which keeps
//! its type and `q`, so quote writes it back as the form it was and two
//! views compare by their values; `Check::address_step` reads it as a
//! step of its own (`AddressStep::View`).
//!
//! **The two moves** (`Primitive::Viewed`): a token `Access(at, c, part,
//! T = S)` taken at the view, `Access(view, c', part, T = B(q))`, `into`
//! it, or back. The rule reads `q` off the address of the view, and
//! checks that it is a view of `at`, at the same part, that the type of
//! the view's access is `B(q)`, and that the contents are one: both
//! `.Uninitialized`, so an empty cell is taken at any `q`, or `c` is
//! `.Initialized` of a value whose binders left out are `q` and whose
//! value is `c'`'s, so a full cell only at the values its content
//! packs. It takes on trust, as the cut does, that the two accesses are
//! one, which `model/README.md` lists among the forms the checker has
//! built in.
//!
//! Each rule is a rule of parts (`parts.rs`).
//!
//! Time: O(the binders of `S`) per view and per move, each given a value
//! and compared once.

use crate::kernel::typed::TypedPartsForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, ReadsCountKept};
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_terms::{Class, WrittenPrimitive};

use crate::kernel::layer::Typing;
use crate::kernel::steps::parts::{PartAt, PartStep, Parts};
use crate::kernel::typed::Typed;
use crate::value::Value;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::addresses::AddressStep;

impl<'s> Typing<'_, 's> {
    /// The rule of the address of a view: `at`, an address of a
    /// some-type of `count` binders left out, is viewed at a value of
    /// each, then the type it states is asked (`View`). O(the binders).
    ///
    /// # Errors
    ///
    /// `Mismatch` where `at` is no `Pointer`, `View` where it is of no
    /// some-type of that many binders left out.
    pub fn view(&mut self, node: Fresh, at: Typed, count: usize) -> Rule<PartStep<View>> {
        self.take(&at)?;
        let Some(some) = self.pointed(at.type_())? else {
            return Err(Wrong::Mismatch.into());
        };
        if count == 0 || self.some_type(some)? != Some(count as u32 + 1) {
            return Err(Wrong::View.into());
        }
        self.count_kept_mut().enter_type();
        let rule = View {
            node,
            at,
            some,
            count,
            values: Vec::with_capacity(count),
        };
        Ok(PartStep::asks(self, Box::new(rule), PartAt::Any))
    }

    /// The type of the binder of the some-type `some` after `values`: of
    /// the next binder left out, or of the value where every one is
    /// given.
    ///
    /// # Errors
    ///
    /// `View` where `some` is no tuple type or the binder left out is
    /// not erased.
    pub fn view_binder(&mut self, some: Value, values: &[Value]) -> Rule<Value> {
        let Some(closure) = self.converting().settled_head(some)?.tuple_type() else {
            return Err(Wrong::View.into());
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        if values.len() >= telescope.count() as usize {
            return Err(Wrong::View.into());
        }
        for &value in values {
            self.converting().give(&mut telescope, value)?;
        }
        let last = values.len() + 1 == telescope.count() as usize;
        if !last && self.converting().next_binder(&telescope)?.mark != Some(Class::Ghost) {
            return Err(Wrong::View.into());
        }
        Ok(self.converting().parameter(&telescope)?)
    }

    /// The type of the value of a some-type at new variables of the
    /// binders it leaves out; none for any other type. O(the binders).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and the unknown the type waits on.
    pub fn some_value(&mut self, some: Value) -> Rule<Option<Value>> {
        let Some(count) = self.some_type(some)? else {
            return Ok(None);
        };
        let Some(closure) = self.converting().settled_head(some)?.tuple_type() else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        while telescope.given() + 1 < count {
            self.converting().bind(&mut telescope)?;
        }
        Ok(Some(self.converting().parameter(&telescope)?))
    }

    /// The values a view of an address is at, read off it; none where it
    /// is no view. With the address viewed.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn view_of(&mut self, address: Value) -> Result<Option<(Value, Vec<Value>)>, Wrong> {
        let Some((of, AddressStep::View { values })) = self.converting().address_step(address)?
        else {
            return Ok(None);
        };
        let values = (0..values.count())
            .map(|position| self.converting().argument_at(values, position))
            .collect::<Result<_, _>>()?;
        Ok(Some((of, values)))
    }

    /// Checks a move of a view: `whole`, an access to a cell of a
    /// some-type, and `view`, an access at its view.
    fn view_stands(&mut self, whole: Value, view: Value) -> Rule<()> {
        let (Some([some, at, content, part]), Some([full, address, viewed, its_part])) =
            (self.access_parts(whole)?, self.access_parts(view)?)
        else {
            return Err(Wrong::View.into());
        };
        let Some((of, values)) = self.view_of(address)? else {
            return Err(Wrong::View.into());
        };
        self.fits_alone(of, at)?;
        self.fits_alone(part, its_part)?;
        if self.some_type(some)? != Some(values.len() as u32 + 1) {
            return Err(Wrong::View.into());
        }
        let value_type = self.view_binder(some, &values)?;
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

    /// The rule of a move of a view, `into` it or back: its type stated,
    /// then the token it takes (`Viewed`).
    pub fn viewed(&mut self, node: Fresh, into: bool) -> PartStep<Viewed> {
        // What it moves stands where it begins, not where its parts end.
        let place = self.count_kept().count_place();
        self.count_kept_mut().enter_type();
        PartStep::asks(
            self,
            Box::new(Viewed {
                node,
                place,
                into,
                stated: None,
            }),
            PartAt::Any,
        )
    }
}

/// The rule of the address of a view in work: it asks each value, then
/// the type stated.
pub struct View {
    node: Fresh,
    at: Typed,
    some: Value,
    count: usize,
    values: Vec<(Typed, Value)>,
}

/// Which part the rule of the address of a view asks, each where
/// nothing is counted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ViewPart {
    /// The value of the binder left out at this place.
    Value(usize),
    /// The type it states.
    Type,
}

impl crate::kernel::steps::waiting::sealed::Sealed for View {}

impl Parts for View {
    type Part = ViewPart;
    type Read = ();

    fn asked(&self) -> ViewPart {
        match self.values.len() < self.count {
            true => ViewPart::Value(self.values.len()),
            false => ViewPart::Type,
        }
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `NotAType`, `Mismatch` where the type stated is no `Pointer`,
    /// `View` where a value is not of its binder's type or the type
    /// stated is not the value's at them.
    fn taken<'s>(
        mut self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        let given: Vec<Value> = self.values.iter().map(|(_, value)| *value).collect();
        match self.asked() {
            ViewPart::Value(_) => {
                check.take(&part)?;
                check.count_kept_mut().leave();
                let binder = check.view_binder(self.some, &given)?;
                check.fits_alone(part.type_(), binder)?;
                let value = check.value(&part)?;
                self.values.push((part, value));
                check.count_kept_mut().enter_type();
                Ok(PartStep::asks(check, self, PartAt::Any))
            }
            ViewPart::Type => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                check.count_kept_mut().leave();
                let pointer = check.value(&part)?;
                let Some(stated) = check.pointed(pointer)? else {
                    return Err(Wrong::Mismatch.into());
                };
                let derived = check.view_binder(self.some, &given)?;
                check.fits_alone(derived, stated)?;
                let type_ = check.here(&part);
                let address = check.here_inferred(&self.at)?;
                let mut values = Vec::with_capacity(self.values.len());
                for (value, _) in &self.values {
                    values.push(check.here_inferred(value)?);
                }
                let primitive = WrittenPrimitive::View {
                    address,
                    values: &values,
                };
                Ok(PartStep::Typed(check.typed(
                    self.node,
                    pointer,
                    None,
                    |builder| builder.primitive(type_, primitive).term(),
                )))
            }
        }
    }
}

/// Which part the rule of a move of a view asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ViewedPart {
    /// The type it states, the access it gives, where nothing is
    /// counted.
    Type,
    /// The token it takes, held as an argument of a tracked function.
    Token,
}

/// The rule of a move of a view in work.
pub struct Viewed {
    node: Fresh,
    place: Spot,
    into: bool,
    stated: Option<(Typed, Value)>,
}

impl crate::kernel::steps::waiting::sealed::Sealed for Viewed {}

impl Parts for Viewed {
    type Part = ViewedPart;
    type Read = ();

    fn asked(&self) -> ViewedPart {
        match self.stated {
            None => ViewedPart::Type,
            Some(_) => ViewedPart::Token,
        }
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `NotAType`, `View` where the two accesses are not one cell at a
    /// view, and what comparing them refuses.
    fn taken<'s>(
        mut self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        match self.stated {
            None => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                check.count_kept_mut().leave();
                let stated = check.value(&part)?;
                // The token is given as to a binder of its type.
                check.token_begins(stated)?;
                self.stated = Some((part, stated));
                Ok(PartStep::asks(check, self, PartAt::Any))
            }
            Some((type_, stated)) => {
                check.take(&part)?;
                check.count_kept_mut().leave();
                let (whole, view) = match self.into {
                    true => (part.type_(), stated),
                    false => (stated, part.type_()),
                };
                check.view_stands(whole, view)?;
                check.moved(self.place);
                let token = check.here_inferred(&part)?;
                let type_ = check.here(&type_);
                let into = self.into;
                Ok(PartStep::Typed(check.typed(
                    self.node,
                    stated,
                    None,
                    |builder| {
                        builder
                            .primitive(type_, WrittenPrimitive::Viewed { into, token })
                            .term()
                    },
                )))
            }
        }
    }
}
