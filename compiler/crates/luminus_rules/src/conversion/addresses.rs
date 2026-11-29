//! A step of an address read in one place (`Check::address_step`): the
//! address of a field of the record of a constructor, a range of an
//! array, a `retype`, and the address of a field computed where a rule
//! that compares opens the call.
//!
//! Time: O(the fields of the record read). Space: none.

use crate::conversion::layer::Converting;
use crate::value::RigidNode;
use crate::value::Value;
use luminus_terms::Known;
use luminus_terms::Stating;
use luminus_values::value::FieldAt;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// `pack(T, item)` (`packs`) or `unpack(T, item)` of the former of
    /// `former`, as a value: through the member the block states it read
    /// (`Check::stated_mention`), checked to be stated so. None where it states
    /// none. O(1) beside evaluating the mention.
    pub(crate) fn packing(
        &mut self,
        former: RigidNode,
        packs: bool,
        type_: Value,
        item: Value,
    ) -> Result<Option<Value>, Wrong> {
        let global = former.global();
        let Some(of) = self.state.block_of(global) else {
            return Ok(None);
        };
        let Some((_, read)) =
            self.stated_mention(Stating::Packing { packs }, Some((of, global.member())))?
        else {
            return Ok(None);
        };
        let run = self.state.run_of(&[type_, item]);
        Ok(Some(self.evaluating(|machine, work| {
            machine.eliminate_value(work, read, crate::value::Elimination::Apply(run))
        })?))
    }

    /// The address a field address is of, and the number of its field;
    /// none for any other value (`address_step`).
    pub(crate) fn address_of_field(&mut self, address: Value) -> Result<Option<FieldOf>, Wrong> {
        Ok(match self.address_step(address)? {
            Some((of, AddressStep::Field(at))) => Some((of, at)),
            _ => None,
        })
    }

    /// The one reader of a step of an address (`language/tokens.md`,
    /// Cutting and mending): the address it is a step of, and the step.
    /// The address of a field is its elimination
    /// (`Elimination::Address`), and so is a view (`Elimination::View`);
    /// a call of `at_offset` is a range of
    /// the array there; `retype` to the element type of a range of one
    /// cell is that cell, and any other `retype` the first bytes of the
    /// cell there at another type. None for any other value, which is a
    /// root.
    /// Whoever reads an address by its steps reads it here: the search
    /// (`luminus_checker`, `addresses.rs`) and the rules of a cell.
    /// O(1) beside reading the value through.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn address_step(&mut self, address: Value) -> Result<Option<(Value, AddressStep)>, Wrong> {
        // At its weak head, so the laws of a range of a range, rules of
        // computation of `memory.lus`, bring it into its array first.
        let at = self.read_through(address)?;
        let at = self.weak_head(at)?;
        if let Value::Neutral(neutral) = at {
            let node = self.state.region()[neutral];
            let step = match node.elimination() {
                Some(crate::value::Elimination::Address(_, at)) => AddressStep::Field(at),
                Some(crate::value::Elimination::View(_, values)) => AddressStep::View { values },
                _ => return Ok(None),
            };
            return Ok(node.eliminated().map(|of| (of, step)));
        }
        let Some((known, arguments)) = self.address_call(at)? else {
            return Ok(None);
        };
        match known {
            Known::AtOffset => Ok(Some((
                arguments[AT_OFFSET_ADDRESS],
                AddressStep::Range {
                    from: arguments[AT_OFFSET_FROM],
                    count: arguments[AT_OFFSET_COUNT],
                },
            ))),
            Known::Retype => {
                // A range of one cell seen at the type of its element is
                // that cell; any other `retype` is the first bytes of the
                // cell there seen at another type.
                let other = Ok(Some((
                    arguments[RETYPE_ADDRESS],
                    AddressStep::Retype {
                        to: arguments[RETYPE_TO],
                    },
                )));
                let range = self.read_through(arguments[RETYPE_ADDRESS])?;
                let range = self.weak_head(range)?;
                let Some((Known::AtOffset, inner)) = self.address_call(range)? else {
                    return other;
                };
                let one = self.closed_natural(inner[AT_OFFSET_COUNT])?;
                if one.as_deref() != Some(&[1])
                    || !self
                        .converts_as_it_stands(arguments[RETYPE_TO], inner[AT_OFFSET_ELEMENT])?
                {
                    return other;
                }
                Ok(Some((
                    inner[AT_OFFSET_ADDRESS],
                    AddressStep::Cell {
                        index: inner[AT_OFFSET_FROM],
                    },
                )))
            }
            _ => Ok(None),
        }
    }

    /// A call of `at_offset` or of `retype`, read through, with its
    /// arguments; none for any other value. O(the arguments).
    fn address_call(&mut self, at: Value) -> Result<Option<(Known, Vec<Value>)>, Wrong> {
        let Value::Rigid(rigid) = at else {
            return Ok(None);
        };
        let node = self.state.region()[rigid];
        let Some(arguments) = node.arguments() else {
            return Ok(None);
        };
        let known = match self.known_name(node.global()) {
            Some(known @ Known::AtOffset) if arguments.count() == AT_OFFSET_BINDERS => known,
            Some(known @ Known::Retype) if arguments.count() == RETYPE_BINDERS => known,
            _ => return Ok(None),
        };
        let mut values = Vec::with_capacity(arguments.count() as usize);
        for place in 0..arguments.count() {
            values.push(
                self.state
                    .region()
                    .value(arguments.start() + place)
                    .ok_or(Wrong::Malformed)?,
            );
        }
        Ok(Some((known, values)))
    }
}

/// A step of an address (`Check::address_step`).
#[derive(Clone, Copy, Debug)]
pub enum AddressStep {
    /// The address of a field of the record of a constructor.
    Field(FieldAt),
    /// The cell at `index` of the array.
    Cell { index: Value },
    /// The `count` cells of the array from the cell `from`.
    Range { from: Value, count: Value },
    /// The cell of a some-type viewed at the values of the binders it
    /// leaves out (`cell_views.rs`), the address of the same cell.
    View { values: crate::value::Arguments },
    /// The first bytes of the cell seen as a cell of `to`, no larger
    /// (`retype`): the bytes of a cell, a cell over bytes, a narrower
    /// cell.
    Retype { to: Value },
}

/// The address a field address is of, and its field.
pub(crate) type FieldOf = (Value, FieldAt);

/// The binders of `at_offset(T, n, at, from, count)`, which `known.rs`
/// checks it has, and the place of each the step reads. Not bounds.
pub(crate) const AT_OFFSET_BINDERS: u32 = 5;
pub(crate) const AT_OFFSET_ELEMENT: usize = 0;
pub(crate) const AT_OFFSET_ADDRESS: usize = 2;
pub(crate) const AT_OFFSET_FROM: usize = 3;
pub(crate) const AT_OFFSET_COUNT: usize = 4;
/// The binders of `retype(T, U, at, fits)`, and the places the step
/// reads. Not bounds.
pub(crate) const RETYPE_BINDERS: u32 = 4;
pub(crate) const RETYPE_TO: usize = 1;
pub(crate) const RETYPE_ADDRESS: usize = 2;
