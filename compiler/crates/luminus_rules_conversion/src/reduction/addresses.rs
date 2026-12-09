//! A step of an address read in one place (`Check::address_step`): the
//! address of a field of the record of a constructor, a range of an
//! array, a `retype`, and the address of a field computed where a rule
//! that compares opens the call.
//!
//! **The allocation.** An address is an allocation and an offset
//! (`language/memory.md`, Addresses), and every step stays inside the
//! allocation it starts from. So what an address is of is read off its
//! root, below its steps (`Check::allocation`), and two addresses of two
//! allocations are apart whatever their types (`Check::of_two_allocations`):
//! the one place that tells two addresses apart by what they are of, as
//! Rust's and CompCert's memory models tell two blocks apart by their
//! provenance, before any offset is compared. The rules read two kinds
//! off a root: a cell of the frame, the address field of the value `cell`
//! of `memory.lus` gave, whose type holds its mark `Frame(at)`, which no
//! other value holds (each such value one allocation); and a value in
//! read-only static data, a call of `text_address` or `constant_address`,
//! where two constants of equal values may share an address, so two of
//! them are not told apart by this; and a cell of static memory, the
//! mention of a member declared one (`Declaration::StaticCell`), whose
//! name is its address and does not unfold, each member one allocation.
//! Any other root, a parameter or what a call gave, is of an allocation
//! the rules do not know.
//!
//! Time: O(the fields of the record read); an allocation O(the steps of
//! the address and the fields of the value its root is a field of).
//! Space: none.
//!
//! tidy(as_it_stands): an address as written: one not known yet has no step, no allocation and no
//! static cell, which the search reads as in doubt, never apart

use crate::layer::Converting;
use crate::rules_only::KnownForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::value::RigidNode;
use crate::value::Value;
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::Known;
use luminus_terms::Stating;
use luminus_values::value::FieldAt;

impl<'s> Converting<'_, 's> {
    /// The one reader of a step of an address (`language/tokens.md`,
    /// Cutting and mending): the address it is a step of, and the step.
    /// The address of a field is its elimination
    /// (`Elimination::Address`), and so is a view;
    /// a call of `at_offset` is a range of
    /// the array there; `retype` to the element type of a range of one
    /// cell is that cell, and any other `retype` the first bytes of the
    /// cell there at another type. None for any other value, which is a
    /// root.
    /// Whoever reads an address by its steps reads it here: the search
    /// (`luminus_checker_asking`, `addresses.rs`) and the rules of a cell.
    /// O(1) beside reading the value through.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides known_quotient): a match that names every role, asking which is a step of an
    // address
    pub fn address_step(&mut self, address: Value) -> Result<Option<(Value, AddressStep)>, Wrong> {
        // At its weak head, so the laws of a range of a range, rules of
        // computation of `memory.lus`, bring it into its array first.
        let at = self.read_through(address)?;
        let at = self.weak_head(at)?;
        if let Some(neutral) = at.as_it_stands().neutral() {
            let node = self.machine.region()[neutral];
            let step = match node.elimination() {
                Some(crate::value::Elimination::Address(_, crate::value::Addressed::Field(at))) => {
                    AddressStep::Field(at)
                }
                Some(crate::value::Elimination::Address(
                    _,
                    crate::value::Addressed::View(values),
                )) => AddressStep::View { values },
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
            // A move to another number is no step of a known offset; it
            // stays inside the allocation, which `allocation` reads.
            Known::WithAddress
            | Known::Unit
            | Known::Empty
            | Known::Equal { .. }
            | Known::Equivalent
            | Known::Quotient { .. }
            | Known::Judged(_)
            | Known::Fractional
            | Known::Divisible
            | Known::Shelled
            | Known::Instance { .. }
            | Known::Depth { .. }
            | Known::Nodes { .. }
            | Known::Former { .. }
            | Known::Allocates
            | Known::StaticAddress
            | Known::Outer
            | Known::Packing { .. }
            | Known::FromBits { .. }
            | Known::Lane
            | Known::VectorLiteral
            | Known::Layout
            | Known::Rep { .. }
            | Known::RepWord { .. }
            | Known::Computes { .. }
            | Known::Gives
            | Known::Natural
            | Known::Integer { .. }
            | Known::List
            | Known::Content
            | Known::Effects
            | Known::Event
            | Known::Exited
            | Known::Result
            | Known::Replicate
            | Known::ListFunction { .. }
            | Known::Whole
            | Known::SizeOf
            | Known::ArrayLength
            | Known::Obligations { .. }
            | Known::Waited { .. }
            | Known::Progressed
            | Known::StaticCell
            | Known::Frame
            | Known::EndCell
            | Known::Held
            | Known::Sign
            | Known::Width
            | Known::FixedInteger { .. }
            | Known::Part
            | Known::Rational
            | Known::Fraction { .. }
            | Known::FractionLaw { .. }
            | Known::Operation { .. }
            | Known::NumberOf { .. }
            | Known::View
            | Known::ViewOf { .. }
            | Known::Opened
            | Known::Mask { .. }
            | Known::Device
            | Known::Instruction(_) => Ok(None),
        }
    }

    /// What an address is of (**The allocation**): its root below its
    /// steps, read through, as a cell of the frame or a value in
    /// read-only static data; none for a root of an allocation the rules
    /// do not know. O(the steps, and the fields of the value the root is
    /// a field of).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides spine_step): the root of an address below its steps, each read by
    // `address_step`, no spine
    pub fn allocation(&mut self, address: Value) -> Result<Option<Allocation>, Wrong> {
        let mut at = address;
        let root = loop {
            while let Some((of, _)) = self.address_step(at)? {
                at = of;
            }
            let root = self.read_through(at)?;
            match self.moved_from(root)? {
                Some(from) => at = from,
                None => break root,
            }
        };
        if let Some(node) = self
            .weak_head(root)?
            .as_it_stands()
            .member_applied(self.machine.region())
        {
            if self.known_name(node.global()) == Some(Known::StaticAddress) {
                return Ok(Some(Allocation::ReadOnly));
            }
            if node.given().count() == 0
                && self
                    .machine
                    .declaration(self.writer, node.global())
                    .and_then(luminus_terms::Declaration::static_cell)
                    .is_some()
            {
                return Ok(Some(Allocation::Static(node.global())));
            }
        }
        let Some(local) = root.as_it_stands().local() else {
            return Ok(None);
        };
        let Some(from) = self.machine.region()[local].origin().taken_from() else {
            return Ok(None);
        };
        // The value `cell` gave, a local of its statement: a tuple one of
        // whose fields is the mark `Frame(at)` of the field the root is.
        let Some(of) = from.as_it_stands().local() else {
            return Ok(None);
        };
        let type_ = self.machine.region()[of].type_();
        let Some(closure) = self.weak_head(type_)?.as_it_stands().tuple_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        for field in 0..telescope.count() {
            let field_type = self.parameter(&telescope)?;
            let read = self.weak_head(field_type)?.as_it_stands();
            if self.known_head_of(read) == Some(Known::Frame)
                && let Some(rigid) = read.member_applied(self.machine.region())
                && let Some(arguments) = rigid.arguments()
                && let Some(marked) = arguments
                    .count()
                    .checked_sub(1)
                    .and_then(|last| self.machine.region().argument(arguments, last))
                && self.converts_as_it_stands(marked, root)?
            {
                return Ok(Some(Allocation::Frame(of)));
            }
            let value = self.machine.project(self.writer, from, field)?;
            self.give(&mut telescope, value)?;
        }
        Ok(None)
    }

    /// Whether two addresses are of two allocations (**The
    /// allocation**): two cells of the frame that two statements of `cell`
    /// bound, two cells of static memory of two members, or two of
    /// different kinds, a cell of the frame, a cell of static memory and a
    /// value in read-only static data. Such two are apart, whatever their
    /// types and their steps.
    /// O(two allocations read).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn of_two_allocations(&mut self, one: Value, other: Value) -> Result<bool, Wrong> {
        Ok(match (self.allocation(one)?, self.allocation(other)?) {
            (Some(Allocation::Frame(one)), Some(Allocation::Frame(other))) => one != other,
            (Some(Allocation::Static(one)), Some(Allocation::Static(other))) => {
                !self.machine.same_global(one, other)
            }
            (Some(Allocation::ReadOnly), Some(Allocation::ReadOnly)) | (None, _) | (_, None) => {
                false
            }
            _ => true,
        })
    }

    /// Whether a function is the static cell, the declared function that
    /// plays it (`language/values.md`, `memory.static`), as it stands.
    /// O(1).
    pub fn is_the_static_cell(&mut self, function: Value) -> Result<bool, Wrong> {
        let function = self.machine.force(self.writer, function)?;
        Ok(
            match function
                .as_it_stands()
                .member_applied(self.machine.region())
            {
                Some(node) => {
                    node.arguments().is_none()
                        && self.known_name(node.global()) == Some(Known::StaticCell)
                }
                None => false,
            },
        )
    }

    /// The cell of static memory an address names, the mention of a
    /// member declared one (`Declaration::StaticCell`): the type it holds
    /// and the content it starts with, the arguments of the call of the
    /// static cell it was written as. None for any other value.
    /// O(evaluating the call).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn cell_of_static_memory(
        &mut self,
        address: Value,
    ) -> Result<Option<(Value, Value)>, Wrong> {
        let Some(node) = self
            .weak_head(address)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        if node.given().count() > 0 {
            return Ok(None);
        }
        let global = node.global();
        let Some((_, call)) = self
            .machine
            .declaration(self.writer, global)
            .and_then(luminus_terms::Declaration::static_cell)
        else {
            return Ok(None);
        };
        // Read where the mention reads the member, as its declared type is.
        let mention = node.mention();
        let call = self.machine.evaluate(
            self.writer,
            mention.reading(),
            call,
            crate::value::Environment::EMPTY,
        )?;
        self.static_called(call)
    }

    /// The type and the content of a call of the static cell
    /// (`language/values.md`, `memory.static`), the value forced and not
    /// taken to its weak head: a call of a declared function is rigid as
    /// soon as it is made, so no definition is unfolded to read it. None
    /// for any other value. O(1) beside forcing it.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn static_called(&mut self, value: Value) -> Result<Option<(Value, Value)>, Wrong> {
        let value = self.machine.force(self.writer, value)?;
        let Some(node) = value.as_it_stands().member_applied(self.machine.region()) else {
            return Ok(None);
        };
        if self.known_name(node.global()) != Some(Known::StaticCell) {
            return Ok(None);
        }
        let Some(arguments) = node.arguments().filter(|given| given.count() == 2) else {
            return Ok(None);
        };
        let region = self.machine.region();
        let (Some(held), Some(content)) =
            (region.argument(arguments, 0), region.argument(arguments, 1))
        else {
            return Err(Wrong::malformed());
        };
        Ok(Some((held, content)))
    }

    /// The address `with_address` was given, where `at` is the address it
    /// gave, the first field of its result (`Known::WithAddress`): the
    /// move stays inside the allocation of the address it was given
    /// (`language/memory.md`, The number of an address). None for any
    /// other value. O(1).
    fn moved_from(&mut self, at: Value) -> Result<Option<Value>, Wrong> {
        let Some((call, field)) = self.machine.field_of_call(at) else {
            return Ok(None);
        };
        let Some(node) = Value::rigid(call.member())
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        if field != WITH_ADDRESS_TO
            || self.known_name(node.global()) != Some(Known::WithAddress)
            || call.arguments().count() != WITH_ADDRESS_BINDERS
        {
            return Ok(None);
        }
        Ok(self
            .machine
            .region()
            .argument(call.arguments(), WITH_ADDRESS_ADDRESS))
    }

    /// A call of `at_offset` or of `retype`, read through, with its
    /// arguments; none for any other value. O(the arguments).
    fn address_call(&mut self, at: Value) -> Result<Option<(Known, Vec<Value>)>, Wrong> {
        let Some(node) = at.as_it_stands().member_applied(self.machine.region()) else {
            return Ok(None);
        };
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
                self.machine
                    .region()
                    .argument(arguments, place)
                    .ok_or(Wrong::malformed())?,
            );
        }
        Ok(Some((known, values)))
    }
}

/// What an address is of, read off its root (`Check::allocation`).
#[derive(Clone, Copy, Debug)]
pub enum Allocation {
    /// A cell of the frame: the local of the statement that bound what
    /// `cell` of `memory.lus` gave, of which the address is a field. Each
    /// is one allocation.
    Frame(crate::value::Local),
    /// A value in read-only static data.
    ReadOnly,
    /// A cell of static memory: the member declared one.
    Static(crate::value::Global),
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
    /// leaves out (`luminus_rules_typing`, `views.rs`), the address of the same cell.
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
// tidy(constant): the binders of `at_offset`, `retype` and `with_address`, which `known.rs` checks,
// the place of each the step of an address or the allocation reads, and the field of the address
// `with_address` gives
pub const AT_OFFSET_BINDERS: u32 = 5;
const AT_OFFSET_ELEMENT: usize = 0;
const AT_OFFSET_ADDRESS: usize = 2;
const AT_OFFSET_FROM: usize = 3;
const AT_OFFSET_COUNT: usize = 4;
/// The binders of `retype(T, U, at, fits)`, and the places the step
/// reads. Not bounds.
pub const RETYPE_BINDERS: u32 = 4;
const RETYPE_TO: usize = 1;
/// The binders of `with_address(T, at, a, not_null, fits)`, the place of
/// the address it moves and the field of its result that is the address
/// it gives. Not bounds.
pub const WITH_ADDRESS_BINDERS: u32 = 5;
pub const WITH_ADDRESS_ADDRESS: u32 = 1;
pub const WITH_ADDRESS_TO: u32 = 0;
const RETYPE_ADDRESS: usize = 2;

/// What of `addresses.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait AddressesForRules<'s> {
    /// `pack(T, item)` (`packs`) or `unpack(T, item)` of the former of
    /// `former`, as a value: through the member the block states it read
    /// (`Check::stated_mention`), checked to be stated so. None where it states
    /// none. O(1) beside evaluating the mention.
    fn packing(
        &mut self,
        former: RigidNode,
        packs: bool,
        type_: Value,
        item: Value,
    ) -> Result<Option<Value>, Wrong>;
    /// The address a field address is of, and the number of its field;
    /// none for any other value (`address_step`).
    fn address_of_field(&mut self, address: Value) -> Result<Option<FieldOf>, Wrong>;
}

impl<'s> AddressesForRules<'s> for Converting<'_, 's> {
    fn packing(
        &mut self,
        former: RigidNode,
        packs: bool,
        type_: Value,
        item: Value,
    ) -> Result<Option<Value>, Wrong> {
        let global = former.global();
        let Some(of) = self.machine.block_of(global) else {
            return Ok(None);
        };
        let Some((_, read)) =
            self.stated_mention(Stating::Packing { packs }, Some((of, global.member())))?
        else {
            return Ok(None);
        };
        let run = self.machine.run_of(&[type_, item]);
        Ok(Some(self.machine.eliminate_value(
            self.writer,
            read,
            crate::value::Elimination::Apply(run),
        )?))
    }

    fn address_of_field(&mut self, address: Value) -> Result<Option<FieldOf>, Wrong> {
        Ok(match self.address_step(address)? {
            Some((of, AddressStep::Field(at))) => Some((of, at)),
            _ => None,
        })
    }
}
