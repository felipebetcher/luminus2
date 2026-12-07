//! The cell of each field of a record in a cell, and the address of a
//! field (`language/memory.md`, The cells of the fields).
//!
//! **The cell of a field.** A field in the program has a cell; an erased
//! or `tracked` field has none. Its cell type is its type where it
//! mentions nothing, and otherwise the some-type of what it mentions, in
//! the order of the frame, each erased, then the field. A value is a term
//! in an environment, so no rule makes that tuple type: the address of a
//! field states its type, and its rule derives the cell and compares, as
//! a `match` states its motive.
//!
//! The address of a field is a rule of parts (`parts.rs`): it asks the
//! type it states.
//!
//! Time: O(the binders of the frame up to the field, each walked for the
//! binders before it its type names), per address.

use crate::cells::frame::FrameBinder;
use crate::kernel::layer::Typing;
use crate::kernel::steps::parts::{PartAt, PartStep, Parts};
use crate::kernel::typed::Typed;
use crate::kernel::typed::TypedPartsForRules;
use crate::value::Value;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::HoldsCountKept;
use luminus_terms::{Class, Known, Memory, WrittenPrimitive};
pub use luminus_values::value::FieldAt;

/// The cell of a field, as a driver that writes its address reads it.
#[derive(Clone, Copy, Debug)]
pub enum FieldCell {
    /// An erased or `tracked` field: no cell.
    None,
    /// A field that mentions nothing: its cell is its type.
    Type(Value),
    /// A field that mentions others: its cell is a some-type of them.
    Mentions,
}

impl<'s> Typing<'_, 's> {
    /// The types of the cell of a field that mentions others, a some-type:
    /// of each binder of the frame it mentions, in order, then of the
    /// field, the first of them given the values of `given` and the rest
    /// new variables. O(the frame up to the field).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown a type waits on.
    pub fn cell_binder_types(
        &mut self,
        of: Value,
        at: FieldAt,
        given: &[Value],
    ) -> Rule<Vec<Value>> {
        let Some(fresh) = self.frame_of_constructor(of, at.constructor())? else {
            return Err(Wrong::NotARecord.into());
        };
        let Some(position) = fresh.field_position(at.field()) else {
            return Err(Wrong::FieldCount.into());
        };
        let mentioned = self.mentioned_before(&fresh, position)?;
        // A value of the frame: the values given at the binders the field
        // mentions, new variables elsewhere.
        let mut values: Vec<Value> = fresh.binders.iter().map(|binder| binder.local).collect();
        for (&before, &value) in mentioned.iter().zip(given) {
            values[before] = value;
        }
        values.truncate(position);
        let Some(frame) = self.frame_from(of, None, Some(at.constructor()), &values)? else {
            return Err(Wrong::NotARecord.into());
        };
        Ok(mentioned
            .iter()
            .chain(std::iter::once(&position))
            .map(|&at| frame.binders[at].type_)
            .collect())
    }

    /// The cell of a field of the record of the frame of a cell type.
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn field_cell(&mut self, of: Value, at: FieldAt) -> Rule<FieldCell> {
        let Some(frame) = self.frame_of_constructor(of, at.constructor())? else {
            return Err(Wrong::NotARecord.into());
        };
        let Some(position) = frame.field_position(at.field()) else {
            return Err(Wrong::FieldCount.into());
        };
        let binder = frame.binders[position];
        if !self.has_cell(binder)? {
            return Ok(FieldCell::None);
        }
        if self.mentioned_before(&frame, position)?.is_empty() {
            Ok(FieldCell::Type(binder.type_))
        } else {
            Ok(FieldCell::Mentions)
        }
    }

    /// The type an address is of: `T` of a `Pointer(T)`; none for any
    /// other type.
    pub fn pointed(&mut self, type_: Value) -> Rule<Option<Value>> {
        Ok(match self.converting().known_applied(type_)? {
            Some((
                Known::Former {
                    memory: Some(Memory::Pointer),
                    ..
                },
                given,
            )) if given.len() == 1 => Some(given[0]),
            _ => None,
        })
    }

    /// Whether a binder of a frame has a cell: it is in the program.
    pub(super) fn has_cell(&mut self, binder: FrameBinder) -> Rule<bool> {
        if matches!(binder.mark, Some(Class::Ghost | Class::Tracked)) {
            return Ok(false);
        }
        let class = self.converting().class_of(binder.type_)?;
        Ok(class.in_program == luminus_rules_conversion::class::Answer::Yes)
    }

    /// Checks that `cell` is the cell type of the field `field` of the
    /// record of the frame of `of`.
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, `NoCell` where the field is erased or
    /// `tracked`, and `CellType` where `cell` is another type.
    pub(super) fn cell_stands(&mut self, of: Value, at: FieldAt, cell: Value) -> Rule<()> {
        let Some(frame) = self.frame_of_constructor(of, at.constructor())? else {
            // A type that waits on an unknown waits on it here.
            self.converting().settled_head(of)?;
            return Err(Wrong::NotARecord.into());
        };
        let Some(position) = frame.field_position(at.field()) else {
            return Err(Wrong::FieldCount.into());
        };
        let binder = frame.binders[position];
        if !self.has_cell(binder)? {
            return Err(Wrong::NoCell.into());
        }
        let mentioned = self.mentioned_before(&frame, position)?;
        if mentioned.is_empty() {
            return self.fits_alone(binder.type_, cell);
        }
        let Some(closure) = self.converting().settled_head(cell)?.tuple_type() else {
            return Err(Wrong::CellType.into());
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        if telescope.count() as usize != mentioned.len() + 1 {
            return Err(Wrong::CellType.into());
        }
        for &before in &mentioned {
            let named = frame.binders[before];
            if self.converting().next_binder(&telescope)?.mark != Some(Class::Ghost) {
                return Err(Wrong::CellType.into());
            }
            let stated = self.converting().parameter(&telescope)?;
            self.fits_alone(named.type_, stated)?;
            self.converting().give(&mut telescope, named.local)?;
        }
        if self.converting().next_binder(&telescope)?.mark != binder.mark {
            return Err(Wrong::CellType.into());
        }
        let stated = self.converting().parameter(&telescope)?;
        self.fits_alone(binder.type_, stated)
    }

    /// The rule of the address of a field: `at` is an address of a cell
    /// type whose frame has the field, in the program, and the address is
    /// of the type it states, its one part asked, which is `Pointer` of
    /// the cell of the field (`cell_stands`). Its value is the address
    /// eliminated by the field (`Elimination::Address`). O(the frame up
    /// to the field).
    ///
    /// # Errors
    ///
    /// `Mismatch` where `at` is no `Pointer`, and the unknown its type
    /// waits on.
    pub fn field_address(
        &mut self,
        node: Fresh,
        at: Typed,
        field: FieldAt,
    ) -> Rule<PartStep<FieldAddress>> {
        self.take(&at)?;
        let Some(of) = self.pointed(at.type_())? else {
            return Err(Wrong::Mismatch.into());
        };
        self.count_kept_mut().enter_type();
        let rule = FieldAddress {
            node,
            at,
            of,
            field,
        };
        Ok(PartStep::asks(self, Box::new(rule), PartAt::Any))
    }
}

/// The rule of the address of a field in work: it asks the type the
/// address states.
pub struct FieldAddress {
    node: Fresh,
    at: Typed,
    of: Value,
    field: FieldAt,
}

/// The one part the rule of the address of a field asks: the type it
/// states, where nothing is counted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatedType;

impl crate::kernel::steps::waiting::sealed::Sealed for FieldAddress {}

impl Parts for FieldAddress {
    type Part = StatedType;
    /// The type stated, its cell checked.
    type Read = Value;

    fn asked(&self) -> StatedType {
        StatedType
    }

    /// # Errors
    ///
    /// `NotAType`, `Mismatch` where the type stated is no `Pointer`, and
    /// what `cell_stands` refuses.
    fn reads<'s>(&self, check: &mut Typing<'_, 's>, type_: &Typed) -> Rule<Value> {
        check.is_sort(type_.type_())?;
        let pointer = check.value(type_)?;
        let Some(cell) = check.pointed(pointer)? else {
            return Err(Wrong::Mismatch.into());
        };
        check.cell_stands(self.of, self.field, cell)?;
        Ok(pointer)
    }

    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        type_: Typed,
        pointer: Value,
    ) -> Rule<PartStep<Self>> {
        let Self {
            node, at, field, ..
        } = *self;
        check.take(&type_)?;
        check.count_kept_mut().leave();
        let at = check.here_inferred(&at)?;
        let type_ = check.here(&type_);
        Ok(PartStep::Typed(check.typed(
            node,
            pointer,
            None,
            |builder| {
                builder
                    .primitive(
                        type_,
                        WrittenPrimitive::FieldAddress {
                            constructor: field.constructor(),
                            field: field.field(),
                            address: at,
                        },
                    )
                    .term()
            },
        )))
    }
}
