//! A record in a cell (`language/memory.md`, A record in a cell, The
//! cells of the fields): the frame of a cell type, the cell of each
//! field, and the address of a field.
//!
//! **The frame.** A cell type is a type whose values have their fields
//! told by their constructor (`forms.rs`, `record_by_constructor`): a
//! tuple type, a `type` of one constructor, one whose indices leave one
//! constructor, or a some-type whose value is one: a tuple type whose
//! binders are all erased but the last, the value, whose type is a
//! record. The parameters a some-type leaves out come first in its frame,
//! then the fields of its value. A field **mentions** a binder of the
//! frame before it that its type names as written, directly or through a
//! field it mentions (`mentions.rs`).
//!
//! **A packed record.** The frame of `Unaligned(R)`, `R` at alignment 1,
//! is that of `R` read through `unpack`, each field in the program at
//! `Unaligned` of its type and given `pack` of the record's field
//! (`packed_frame`), so the address of a field, the cut and the mend are
//! those of any record. `pack` and `unpack` are the members the block
//! states it read (`Check::stated_mention`), and each undoes the other by
//! computation (`equation.rs`). A packed record has no parameter left
//! out and no field that mentions another.
//!
//! **The cell of a field.** A field in the program has a cell; an erased
//! or `tracked` field has none. Its cell type is its type where it
//! mentions nothing, and otherwise the some-type of what it mentions, in
//! the order of the frame, each erased, then the field. A value is a term
//! in an environment, so no rule makes that tuple type: the address of a
//! field states its type, and its rule derives the cell and compares, as
//! a `match` states its motive.
//!
//! **Lists and arrays.** The rules of a list written with its values
//! (`list`), of an array where code runs (`array`) and of a list of cells
//! seen as an array (`sized`, `language/memory.md`, Arrays).
//!
//! Each rule here is a rule of parts (`parts.rs`): the address of a field
//! asks the type it states, the cut its pieces and the access, the mend
//! its type, the shell and each piece, a list and an array each item.
//!
//! **Forgetting.** A content may be forgotten in its cell, the cell
//! left `.Uninitialized`, where its class is `free` (`forgettable`):
//! the search for tokens asks it before it writes the forget.
//!
//! Time: O(the binders of the frame up to the field, each walked for the
//! binders before it its type names), per address; O(the values) for a
//! list or an array, in a loop.

pub mod divided;
pub mod known;
pub mod tags;
pub mod views;

use luminus_conversion::for_rules::ConvertingForRules;
use luminus_conversion::known::TokenHead;
use luminus_count::for_rules::CountingForRules;
use luminus_terms::ConstructorNumber;
use luminus_terms::{
    Class, Form, Known, Memory, Operation, Primitive, Read, Term, WrittenPrimitive,
};
use luminus_values::enumerations::{ContentForm, ListForm, OptionForm};
use luminus_work::for_rules::WorkForRules;

use crate::cells::divided::{Divided, Shelled, Whole};
use crate::kernel::layer::Typing;
use crate::kernel::steps::parts::{PartAt, PartStep, Parts};
use crate::kernel::typed::{Expected, Typed};
use crate::value::{RigidNode, Value};
use luminus_count::log::{Given, Obligation};
use luminus_work::builder::Fresh;
use luminus_work::run::Spot;
use luminus_work::run::{Refusal, Wrong};

/// A binder of the frame of a cell type, given a new variable: its type
/// under the binders before it, its mark, and the variable.
#[derive(Clone, Copy)]
pub struct FrameBinder {
    pub(crate) type_: Value,
    pub(crate) mark: Option<Class>,
    pub(crate) local: Value,
}

/// The frame of a cell type: the parameters a some-type leaves out, then
/// the fields of its record, at the number of its constructor.
pub struct Frame {
    parameters: usize,
    pub(crate) binders: Vec<FrameBinder>,
    pub(crate) constructor: ConstructorNumber,
}

impl Frame {
    /// The place among the binders of the frame of a field, by its number
    /// among the fields: past the parameters in front of the fields. None
    /// past the last field. O(1).
    pub(crate) fn field_position(&self, field: u32) -> Option<usize> {
        let position = self.parameters + field as usize;
        (position < self.binders.len()).then_some(position)
    }

    /// Each field of the frame, by its number among the fields, with its
    /// place among the binders. O(1) for each.
    pub(crate) fn fields(&self) -> impl Iterator<Item = (u32, usize)> {
        (self.parameters..self.binders.len())
            .zip(0..)
            .map(|(position, field)| (field, position))
    }

    /// Whether a some-type leaves parameters out in front of the fields.
    pub(crate) fn has_parameters(&self) -> bool {
        self.parameters != 0
    }
}

pub use luminus_values::value::FieldAt;
use luminus_work::run::Rule;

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

impl<'s> Typing<'s> {
    /// The record of the frame of a cell type: the type itself, or the
    /// value of a some-type of one at new variables of its parameters;
    /// none for any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and the unknown the type waits on.
    pub fn cell_record(&mut self, of: Value) -> Rule<Option<Value>> {
        // A packed record's are the record's.
        let of = match self.packed(of)? {
            Some((_, inner)) => inner,
            None => of,
        };
        if let Some(count) = self.some_type(of)?
            && let Some(closure) = self.settled_head(of)?.tuple_type()
        {
            let mut telescope = self.telescope_of(closure)?;
            while telescope.given() + 1 < count {
                self.bind(&mut telescope)?;
            }
            let value = self.parameter(&telescope)?;
            if self.record_by_constructor(value, None)?.is_some() {
                return Ok(Some(value));
            }
        }
        Ok(self.record_by_constructor(of, None)?.map(|_| of))
    }

    /// The count of the fields of a some-type (`language/syntax.md`, Some
    /// value of a type): a tuple type of two binders or more, each erased
    /// but the last, the value. By its shape alone, no name read: the one
    /// reader of a some-type, which the frame of a cell, the layout and
    /// the checker read. None for any other type. O(the binders).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and the unknown the type waits on.
    pub fn some_type(&mut self, of: Value) -> Rule<Option<u32>> {
        let Some(closure) = self.settled_head(of)?.tuple_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        let count = telescope.count();
        if count < 2 {
            return Ok(None);
        }
        while telescope.given() + 1 < count {
            if self.next_binder(&telescope)?.mark != Some(Class::Ghost) {
                return Ok(None);
            }
            self.bind(&mut telescope)?;
        }
        Ok(Some(count))
    }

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
        Ok(match self.known_applied(type_)? {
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

    /// The frame of a cell type, each binder given a new variable; none
    /// where the type is no record and no some-type of one.
    pub(crate) fn frame(&mut self, of: Value) -> Rule<Option<Frame>> {
        self.frame_at(of, None)
    }

    /// The frame of a cell type at the constructor of that number, each
    /// binder given a new variable; none where the type has no such
    /// constructor.
    pub(crate) fn frame_of_constructor(
        &mut self,
        of: Value,
        constructor: ConstructorNumber,
    ) -> Rule<Option<Frame>> {
        self.frame_from(of, None, Some(constructor), &[])
    }

    /// The frame of a cell type, each binder given the field of `value`,
    /// a value of the type, or where there is none a new variable.
    pub(crate) fn frame_at(&mut self, of: Value, value: Option<Value>) -> Rule<Option<Frame>> {
        self.frame_from(of, value, None, &[])
    }

    /// The frame of a cell type, at the constructor of `value`, or else
    /// the one named, or else the one its type leaves; each binder given
    /// the field of `value`, or else the value at its place in `each`, or
    /// else a new variable. None where the value and the constructor
    /// named differ.
    fn frame_from(
        &mut self,
        of: Value,
        value: Option<Value>,
        constructor: Option<ConstructorNumber>,
        each: &[Value],
    ) -> Rule<Option<Frame>> {
        // A cell of `Unaligned(R)` is the frame of `R` read through
        // `unpack`, each field in the program at alignment 1 (`packed_frame`).
        let packed = self.packed(of)?;
        let (of, packed_value, value) = match packed {
            Some((former, inner)) => {
                let unpacked = match value {
                    Some(value) => match self.packing(former, false, inner, value)? {
                        Some(unpacked) => Some(unpacked),
                        None => return Ok(None),
                    },
                    None => None,
                };
                (inner, value, unpacked)
            }
            None => (of, None, value),
        };
        let frame = self.frame_of_record(of, value, constructor, each)?;
        match (packed, frame) {
            (Some((former, _)), Some(frame)) => {
                self.packed_frame(former, frame, packed_value.is_some())
            }
            (_, frame) => Ok(frame),
        }
    }

    /// The frame of a record or a some-type of one, each binder given the
    /// field of `value`, or else the value at its place in `each`, or else
    /// a new variable.
    // tidy(decides spine_step): a binding of a record type, no spine
    fn frame_of_record(
        &mut self,
        of: Value,
        value: Option<Value>,
        constructor: Option<ConstructorNumber>,
        each: &[Value],
    ) -> Rule<Option<Frame>> {
        let mut binders = Vec::new();
        let mut record_type = of;
        let mut record_value = value;
        if let Some(count) = self.some_type(of)?
            && let Some(closure) = self.settled_head(of)?.tuple_type()
        {
            let mut telescope = self.telescope_of(closure)?;
            while telescope.given() + 1 < count {
                let mark = self.next_binder(&telescope)?.mark;
                let type_ = self.parameter(&telescope)?;
                let local = match each.get(binders.len()) {
                    Some(&given) if value.is_none() => {
                        self.give(&mut telescope, given)?;
                        given
                    }
                    _ => self.give_field(&mut telescope, value)?,
                };
                binders.push(FrameBinder { type_, mark, local });
            }
            let inner = self.parameter(&telescope)?;
            if self.record_by_constructor(inner, None)?.is_some() {
                record_type = inner;
                record_value = match value {
                    Some(value) => Some(
                        self.evaluating(|machine, work| machine.project(work, value, count - 1))?,
                    ),
                    None => None,
                };
            } else {
                binders.clear();
            }
        }
        let parameters = binders.len();
        let found = match (record_value, constructor) {
            (None, Some(named)) => self
                .record_at_constructor(record_type, named)?
                .map(|record| (record, named)),
            _ => self.record_by_constructor(record_type, record_value)?,
        };
        let Some((record, number)) = found else {
            return Ok(None);
        };
        if constructor.is_some_and(|named| named != number) {
            return Ok(None);
        }
        let Some(mut telescope) = record.telescope else {
            return Ok(Some(Frame {
                parameters,
                binders,
                constructor: number,
            }));
        };
        let first = telescope.given();
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            let local = match (record_value, each.get(binders.len())) {
                (Some(record), _) => {
                    let field = telescope.given() - first;
                    let projected =
                        self.evaluating(|machine, work| machine.project(work, record, field))?;
                    self.give(&mut telescope, projected)?;
                    projected
                }
                (None, Some(&given)) => {
                    self.give(&mut telescope, given)?;
                    given
                }
                (None, None) => self.bind(&mut telescope)?.into(),
            };
            binders.push(FrameBinder { type_, mark, local });
        }
        Ok(Some(Frame {
            parameters,
            binders,
            constructor: number,
        }))
    }

    /// `R` of a cell type that is `Unaligned(R)`, a packed cell; none for
    /// any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and the wait where its head is not known yet.
    pub fn unaligned_of(&mut self, of: Value) -> Rule<Option<Value>> {
        Ok(self.packed(of)?.map(|(_, inner)| inner))
    }

    /// The former `Unaligned` and the type of a cell type that is
    /// `Unaligned(R)`, a packed cell; none for any other type.
    fn packed(&mut self, of: Value) -> Rule<Option<Packed>> {
        let Some(node) = self.settled_head(of)?.member_applied(self.state().region()) else {
            return Ok(None);
        };
        let Some(Known::Former {
            table: Some(luminus_terms::Table::Unaligned),
            ..
        }) = self.known_name(node.global())
        else {
            return Ok(None);
        };
        let Some(given) = node.arguments().filter(|given| given.count() == 1) else {
            return Ok(None);
        };
        let inner = self
            .state()
            .region()
            .argument(given, 0)
            .ok_or(Wrong::malformed())?;
        Ok(Some((node, inner)))
    }

    /// `pack` (`packs`) or `unpack` at `T` of `item`, of the former of the
    /// cell type `of`, which is `Unaligned` of a type: none where it is
    /// none, or where the block states no such member.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and `NoRule` where the member stated is
    /// no such member.
    pub fn packed_value(
        &mut self,
        of: Value,
        packs: bool,
        type_: Value,
        item: Value,
    ) -> Rule<Option<Value>> {
        match self.packed(of)? {
            Some((former, _)) => Ok(self.packing(former, packs, type_, item)?),
            None => Ok(None),
        }
    }

    /// The frame of `Unaligned(R)` from that of `R`: each field in the
    /// program at `Unaligned` of its type, given `pack` of the field of
    /// the record where `valued`, a record read through `unpack`. A packed
    /// record has no parameter left out and no field that mentions
    /// another: none otherwise. O(the fields, squared, for what each
    /// mentions).
    fn packed_frame(
        &mut self,
        former: RigidNode,
        frame: Frame,
        valued: bool,
    ) -> Rule<Option<Frame>> {
        if frame.has_parameters() {
            return Ok(None);
        }
        if !valued {
            for position in 0..frame.binders.len() {
                if !self.mentioned_before(&frame, position)?.is_empty() {
                    return Ok(None);
                }
            }
        }
        let mut binders = Vec::with_capacity(frame.binders.len());
        for binder in frame.binders {
            if !self.has_cell(binder)? {
                binders.push(binder);
                continue;
            }
            let given = self.state_mut().run_of(&[binder.type_]);
            let type_ = self.evaluating(|machine, work| {
                machine.member_at(work, RigidNode::new(former.mention(), Some(given)))
            })?;
            let local = match valued {
                true => match self.packing(former, true, binder.type_, binder.local)? {
                    Some(packed) => packed,
                    None => return Ok(None),
                },
                false => binder.local,
            };
            binders.push(FrameBinder {
                type_,
                mark: binder.mark,
                local,
            });
        }
        Ok(Some(Frame {
            parameters: 0,
            binders,
            constructor: frame.constructor,
        }))
    }

    /// Gives the next binder of a telescope the field of a value at its
    /// place, or a new variable where there is no value.
    fn give_field(
        &mut self,
        telescope: &mut luminus_conversion::telescope::Telescope,
        value: Option<Value>,
    ) -> Result<Value, Wrong> {
        match value {
            Some(value) => {
                let projected = self
                    .evaluating(|machine, work| machine.project(work, value, telescope.given()))?;
                self.give(telescope, projected)?;
                Ok(projected)
            }
            None => Ok(self.bind(telescope)?.into()),
        }
    }

    /// What a binder of a frame mentions among those before it, directly
    /// or through one it mentions, in the order of the frame.
    // tidy(as_it_stands): a binder of a frame holds the variable the frame made for it, or a value
    // its caller gave or a field of the value it is read at, which names a field before it only
    // where it is a variable
    pub(crate) fn mentioned_before(
        &mut self,
        frame: &Frame,
        position: usize,
    ) -> Result<Vec<usize>, Wrong> {
        let mut whole: Vec<Vec<usize>> = Vec::with_capacity(position + 1);
        for at in 0..=position {
            let mut named = Vec::new();
            for before in 0..at {
                let Some(local) = frame.binders[before].local.as_it_stands().local() else {
                    return Err(Wrong::malformed());
                };
                if self.names_local(frame.binders[at].type_, local)? {
                    named.push(before);
                }
            }
            let mut closed: Vec<usize> = Vec::new();
            for &before in &named {
                closed.extend(whole[before].iter().copied());
                closed.push(before);
            }
            closed.sort_unstable();
            closed.dedup();
            whole.push(closed);
        }
        Ok(whole.pop().unwrap_or_default())
    }

    /// Whether a binder of a frame has a cell: it is in the program.
    pub(crate) fn has_cell(&mut self, binder: FrameBinder) -> Rule<bool> {
        if matches!(binder.mark, Some(Class::Ghost | Class::Tracked)) {
            return Ok(false);
        }
        let class = self.class_of(binder.type_)?;
        Ok(class.in_program == luminus_conversion::class::Answer::Yes)
    }

    /// Checks that `cell` is the cell type of the field `field` of the
    /// record of the frame of `of`.
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, `NoCell` where the field is erased or
    /// `tracked`, and `CellType` where `cell` is another type.
    pub(crate) fn cell_stands(&mut self, of: Value, at: FieldAt, cell: Value) -> Rule<()> {
        let Some(frame) = self.frame_of_constructor(of, at.constructor())? else {
            // A type that waits on an unknown waits on it here.
            self.settled_head(of)?;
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
        let Some(closure) = self.settled_head(cell)?.tuple_type() else {
            return Err(Wrong::CellType.into());
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() as usize != mentioned.len() + 1 {
            return Err(Wrong::CellType.into());
        }
        for &before in &mentioned {
            let named = frame.binders[before];
            if self.next_binder(&telescope)?.mark != Some(Class::Ghost) {
                return Err(Wrong::CellType.into());
            }
            let stated = self.parameter(&telescope)?;
            self.fits_alone(named.type_, stated)?;
            self.give(&mut telescope, named.local)?;
        }
        if self.next_binder(&telescope)?.mark != binder.mark {
            return Err(Wrong::CellType.into());
        }
        let stated = self.parameter(&telescope)?;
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
        self.enter_type();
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
    fn reads<'s>(&self, check: &mut Typing<'s>, type_: &Typed) -> Rule<Value> {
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
        check: &mut Typing<'s>,
        type_: Typed,
        pointer: Value,
    ) -> Rule<PartStep<Self>> {
        let Self {
            node, at, field, ..
        } = *self;
        check.take(&type_)?;
        check.leave();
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

/// What the cut of an access to a record gives for one of its fields,
/// in order of declaration (`language/memory.md`, The cut).
#[derive(Clone, Copy, Debug)]
pub enum Piece {
    /// The access to the cell of a field: its number, its cell, and its
    /// value in the content cut, packed with what it mentions where it
    /// mentions any, none where the cell is empty.
    Cell {
        field: FieldAt,
        cell: FieldCell,
        value: Option<Value>,
    },
    /// A `tracked` field out of the content: its number, its type at the
    /// fields of the content, its value there, whether every value of
    /// its type is one (`Check::one_value_type`), so that the shell needs not
    /// name it, and, where the access is below the whole, the place of
    /// the part in its type, which comes out scaled by the part of the
    /// access, `part_product(outer, inner)`.
    Token {
        field: u32,
        type_: Value,
        value: Value,
        single: bool,
        scaled: Option<u32>,
    },
}

impl Piece {
    /// The number of the field the piece is of, among the fields of its
    /// constructor: what names a piece, so that two lists of pieces, as a
    /// cut's and a mend's of another content, are read against each other
    /// by it and never by their places.
    #[must_use]
    pub fn field(&self) -> u32 {
        match *self {
            Self::Cell { field, .. } => field.field(),
            Self::Token { field, .. } => field,
        }
    }
}

impl<'s> Typing<'s> {
    /// The cell type, the address, the content and the part of an
    /// access; none for any other type.
    pub fn access_parts(&mut self, type_: Value) -> Rule<Option<[Value; 4]>> {
        Ok(match self.known_applied(type_)? {
            Some((
                Known::Former {
                    memory: Some(Memory::Access),
                    ..
                },
                given,
            )) if given.len() == 4 => Some([given[0], given[1], given[2], given[3]]),
            _ => None,
        })
    }

    /// The parts of a shell: its cell type, address, content, part,
    /// `taken`, `kept` and the family of the token it was cut from; none
    /// for any other type.
    pub fn shell_parts(&mut self, type_: Value) -> Rule<Option<[Value; 7]>> {
        Ok(match self.known_applied(type_)? {
            Some((
                Known::Former {
                    memory: Some(Memory::Shell),
                    ..
                },
                given,
            )) if given.len() == 7 => Some([
                given[0], given[1], given[2], given[3], given[4], given[5], given[6],
            ]),
            _ => None,
        })
    }

    /// The cell type, the address, the content and the part of a token
    /// of `family` (`divided.rs`, `family_whole`), the family of a shell
    /// or of an instance of `Shelled`; none where the family is no former
    /// at its binders or the token is not of it.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn family_parts(&mut self, family: Value, token: Value) -> Rule<Option<[Value; 4]>> {
        let shelled: Shelled = match self.family(family) {
            Ok(shelled) => shelled,
            Err(Refusal::Wrong(Wrong::Cut)) => return Ok(None),
            Err(refusal) => return Err(refusal),
        };
        match self.family_whole(shelled, token) {
            Ok(parts) => Ok(Some(parts)),
            Err(Refusal::Wrong(Wrong::Cut)) => Ok(None),
            Err(refusal) => Err(refusal),
        }
    }

    /// Whether a shell's family is the one of `Access` (`divided.rs`,
    /// `of_access`): the shell keeps what the cut of an access leaves,
    /// the tag of a variant among it.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn shell_of_access(&mut self, family: Value) -> Rule<bool> {
        match self.family::<4>(family) {
            Ok(shelled) => Ok(self.of_access(shelled)),
            Err(Refusal::Wrong(Wrong::Cut)) => Ok(false),
            Err(refusal) => Err(refusal),
        }
    }

    /// What a content is: `.Uninitialized` as none, `.Initialized(v)` as
    /// `v`; nothing where it is no constructor.
    pub fn content_value(&mut self, content: Value) -> Result<Option<Option<Value>>, Wrong> {
        let constructed = self.number_and_fields(content)?;
        Ok(
            match constructed.map(|(number, fields)| (ContentForm::of_number(number), fields)) {
                Some((Some(ContentForm::Uninitialized), _)) => Some(None),
                Some((Some(ContentForm::Initialized), fields)) => fields.last().copied().map(Some),
                _ => None,
            },
        )
    }

    /// The number of the constructor a value is of, and its fields; none
    /// where it is no constructor.
    fn number_and_fields(&mut self, value: Value) -> Result<Option<Constructed>, Wrong> {
        let value = self.weak_head(value)?;
        let Some(node) = self.evaluating(|machine, work| machine.constructor_of(work, value))?
        else {
            return Ok(None);
        };
        let given = node.fields();
        let mut fields = Vec::with_capacity(given.count() as usize);
        for at in 0..given.count() {
            fields.push(
                self.state()
                    .region()
                    .argument(given, at)
                    .ok_or(Wrong::malformed())?,
            );
        }
        Ok(Some((node.number(), fields)))
    }

    /// Whether a part of a token is the whole: the default the former of
    /// the token gives its part, its first binder of the known `Part`
    /// (`part_binder`). Where the comparison waits it refuses with the
    /// unknown it waits on: "not known to be the whole" is no answer, since
    /// the part may yet be. O(the binders before the part).
    ///
    /// # Errors
    ///
    /// The bound of the check, and the unknown the comparison waits on.
    pub fn is_whole(&mut self, token: Value, part: Value) -> Rule<bool> {
        let Some(rigid) = self
            .settled_head(token)?
            .member_applied(self.state().region())
        else {
            return Ok(false);
        };
        let Some(arguments) = rigid.arguments() else {
            return Ok(false);
        };
        let declared =
            self.evaluating(|machine, work| machine.type_by_rule(work, rigid.global()))?;
        let Some((place, _)) = self.part_binder(declared)? else {
            return Ok(false);
        };
        if place >= arguments.count() {
            return Ok(false);
        }
        let mut telescope = self.telescope(declared)?;
        for at in 0..place {
            let given = self
                .state()
                .region()
                .argument(arguments, at)
                .ok_or(Wrong::malformed())?;
            self.give(&mut telescope, given)?;
        }
        let crate::kernel::readback::shape::DefaultShape::Given(whole) =
            self.default_of(&telescope)?
        else {
            return Ok(false);
        };
        match self.compared_as_it_stands(part, whole)? {
            luminus_conversion::comparison::questions::AsItStands::Equal => Ok(true),
            luminus_conversion::comparison::questions::AsItStands::Apart => Ok(false),
            luminus_conversion::comparison::questions::AsItStands::Waits(on) => match on.first() {
                Some(&unknown) => Err(Refusal::Stuck(unknown)),
                None => Ok(false),
            },
        }
    }

    /// What the cut of an access to a cell of type `of`, holding
    /// `content`, at a part the whole or not, gives for each field.
    ///
    /// # Errors
    ///
    /// `Cut` where the content is no constructor of `Content`, or holds a
    /// token and the part is not the whole; `NotARecord`; `CellType`
    /// where a field mentions another, which is not cut yet.
    pub fn cut_pieces(
        &mut self,
        of: Value,
        content: Value,
        constructor: Option<ConstructorNumber>,
        whole: bool,
    ) -> Rule<Vec<Piece>> {
        let Some(value) = self.content_value(content)? else {
            return Err(Wrong::Cut.into());
        };
        let Some(frame) = self.frame_from(of, value, constructor, &[])? else {
            // A type that waits on an unknown waits on it here.
            self.settled_head(of)?;
            return Err(Wrong::NotARecord.into());
        };
        let Some(fresh) = self.frame_of_constructor(of, frame.constructor)? else {
            return Err(Wrong::malformed().into());
        };
        let mut pieces = Vec::new();
        for (field, position) in frame.fields() {
            let binder = frame.binders[position];
            let at = FieldAt::new(frame.constructor, field);
            if self.has_cell(binder)? {
                let mentioned = self.mentioned_before(&fresh, position)?;
                let (cell, packed) = if mentioned.is_empty() {
                    (FieldCell::Type(binder.type_), binder.local)
                } else {
                    let given = self.state_mut().values().reserve(mentioned.len() + 1);
                    for (at, &before) in mentioned.iter().enumerate() {
                        self.state_mut().values().give(
                            given,
                            at as u32,
                            frame.binders[before].local,
                        );
                    }
                    self.state_mut()
                        .values()
                        .give(given, mentioned.len() as u32, binder.local);
                    (FieldCell::Mentions, self.state_mut().values().tuple(given))
                };
                pieces.push(Piece::Cell {
                    field: at,
                    cell,
                    value: value.map(|_| packed),
                });
                continue;
            }
            // A field held `tracked` comes out of the cut, read as every
            // binder is held, a type whose class only its sort bounds
            // counted at that bound (`Converting::held`).
            let tracked = self.held(
                binder.mark,
                binder.type_,
                luminus_conversion::class::Held::Linear,
            )? == luminus_conversion::class::Held::Tracked;
            if !tracked || value.is_none() {
                continue;
            }
            let scaled = if whole {
                None
            } else {
                // Below the whole only a token that has a part comes out.
                match self.part_position(binder.type_)? {
                    Some(position) => Some(position),
                    None => return Err(Wrong::Cut.into()),
                }
            };
            pieces.push(Piece::Token {
                field,
                type_: binder.type_,
                value: binder.local,
                single: self.one_value_type(binder.type_)?,
                scaled,
            });
        }
        Ok(pieces)
    }

    /// Checks that a type stated for a piece of a cut, or found of a part
    /// a mend takes, is the piece: of a cell, the token of the family at
    /// the cell of its field at the address, of the cell type, holding its
    /// value and of the part; of a token, its type.
    fn piece_stands(
        &mut self,
        stated: Value,
        piece: Piece,
        family: Shelled,
        [of, at, part]: [Value; 3],
    ) -> Rule<()> {
        match piece {
            Piece::Cell { field, cell, value } => {
                let [cell_type, address, content, held] = self.family_whole(family, stated)?;
                match cell {
                    FieldCell::Type(cell) => self.fits_alone(cell, cell_type)?,
                    FieldCell::Mentions => self.cell_stands(of, field, cell_type)?,
                    FieldCell::None => return Err(Wrong::Cut.into()),
                }
                let Some((record, named)) = self.address_of_field(address)? else {
                    return Err(Wrong::Cut.into());
                };
                if named != field {
                    return Err(Wrong::Cut.into());
                }
                self.fits_alone(record, at)?;
                self.fits_alone(part, held)?;
                match (self.content_value(content)?, value) {
                    (Some(None), None) => Ok(()),
                    (Some(Some(stated)), Some(value)) => self.fits_alone(value, stated),
                    _ => Err(Wrong::Cut.into()),
                }
            }
            Piece::Token {
                type_,
                scaled: None,
                ..
            } => self.fits_alone(type_, stated),
            Piece::Token {
                type_,
                scaled: Some(position),
                ..
            } => {
                let (Some((own, own_arguments)), Some((given, given_arguments))) =
                    (self.token_call(type_)?, self.token_call(stated)?)
                else {
                    return Err(Wrong::Cut.into());
                };
                if own_arguments.count() != given_arguments.count() {
                    return Err(Wrong::Cut.into());
                }
                match (own, given) {
                    (TokenHead::Former(own), TokenHead::Former(given)) => {
                        if !self.state().same_global(own.global(), given.global()) {
                            return Err(Wrong::Cut.into());
                        }
                    }
                    (TokenHead::Spine(own), TokenHead::Spine(given)) => {
                        self.fits_alone(own, given)?;
                    }
                    (TokenHead::Former(_), TokenHead::Spine(_))
                    | (TokenHead::Spine(_), TokenHead::Former(_)) => {
                        return Err(Wrong::Cut.into());
                    }
                }
                for at in 0..own_arguments.count() {
                    let mine = self
                        .state()
                        .region()
                        .argument(own_arguments, at)
                        .ok_or(Wrong::malformed())?;
                    let theirs = self
                        .state()
                        .region()
                        .argument(given_arguments, at)
                        .ok_or(Wrong::malformed())?;
                    if at == position {
                        if !self.is_part_product(theirs, part, mine)? {
                            return Err(Wrong::Cut.into());
                        }
                    } else {
                        self.fits_alone(mine, theirs)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// The place of the part among the arguments of a token type whose
    /// former splits by part: the first binder of the former of the known
    /// `Part` (`Check::part_binder`), where the former has an instance of
    /// `Fractional`; none otherwise. A declared former's is its instance of
    /// `Splits` (`known.rs`); a spine `r.f`'s, as `A.Owned` of an
    /// allocator, is a field of `r` (`fractional_at_field`). A token that has
    /// a part and no instance has no part that comes out of a cut below
    /// the whole (`language/memory.md`, The cut). O(the binders of the
    /// former) past the lookup of its instance, and O(the fields of `r`)
    /// for a spine.
    pub(crate) fn part_position(&mut self, type_: Value) -> Rule<Option<u32>> {
        let Some((head, arguments)) = self.token_call(type_)? else {
            return Ok(None);
        };
        match head {
            TokenHead::Former(node) => {
                let declared =
                    self.evaluating(|machine, work| machine.type_by_rule(work, node.global()))?;
                let Some((position, _)) = self.part_binder(declared)? else {
                    return Ok(None);
                };
                if self
                    .instance_premises(luminus_conversion::judgment::Judgment::Splits, node)?
                    .is_none()
                {
                    return Ok(None);
                }
                Ok(Some(position))
            }
            TokenHead::Spine(function) => Ok(self
                .fractional_at_field(function, arguments)?
                .map(|(position, _)| position)),
        }
    }

    /// Whether a value is the product of two parts as written, a call of
    /// the member stated to be the product of `Part`, at `outer` and
    /// `inner`.
    fn is_part_product(&mut self, value: Value, outer: Value, inner: Value) -> Rule<bool> {
        let Some(neutral) = self.settled_forced(value)?.neutral() else {
            return Ok(false);
        };
        let node = self.state().region()[neutral];
        let (Some(mention), Some(arguments)) = (
            node.head().definition(),
            node.elimination()
                .and_then(crate::value::Elimination::arguments),
        ) else {
            return Ok(false);
        };
        if !matches!(
            self.operation_of(mention.global())?,
            Some((Operation::Product { .. }, Some(Known::Fraction { .. })))
        ) || arguments.count() != 2
        {
            return Ok(false);
        }
        let first = self
            .state()
            .region()
            .argument(arguments, 0)
            .ok_or(Wrong::malformed())?;
        let second = self
            .state()
            .region()
            .argument(arguments, 1)
            .ok_or(Wrong::malformed())?;
        Ok(self.converts_as_it_stands(first, outer)?
            && self.converts_as_it_stands(second, inner)?)
    }

    /// Checks that a type stated for the shell of a cut is the shell of
    /// the token: at its cell type, address, content and part, naming in
    /// `taken`, in order, each token out that is not single. What it
    /// keeps and its family were read off it (`stated_shell`).
    fn shell_stands(&mut self, stated: Value, access: [Value; 4], named: &[Named]) -> Rule<()> {
        let Some([cell, at, content, part, taken, ..]) = self.shell_parts(stated)? else {
            return Err(Wrong::Cut.into());
        };
        let [of, address, held, whole] = access;
        self.fits_alone(of, cell)?;
        self.fits_alone(address, at)?;
        self.fits_alone(held, content)?;
        self.fits_alone(whole, part)?;
        let items = self.named_pieces(taken)?.ok_or(Wrong::Cut)?;
        if items.len() != named.len() {
            return Err(Wrong::Cut.into());
        }
        for (&(type_, token), &(stated_type, stated_token)) in named.iter().zip(&items) {
            self.fits_alone(type_, stated_type)?;
            self.fits_alone(token, stated_token)?;
        }
        Ok(())
    }

    /// The tokens a list of `Piece` names, each its type and the token;
    /// none where the list is not written out.
    pub fn named_pieces(&mut self, list: Value) -> Result<Option<Vec<Named>>, Wrong> {
        let mut items = Vec::new();
        let mut at = list;
        loop {
            let constructed = self.number_and_fields(at)?;
            match constructed.map(|(number, fields)| (ListForm::of_number(number), fields)) {
                Some((Some(ListForm::Nil), _)) => return Ok(Some(items)),
                Some((Some(ListForm::Prepend), fields)) if fields.len() >= 2 => {
                    let (item, rest) = (fields[fields.len() - 2], fields[fields.len() - 1]);
                    // A `Piece` is a type of one constructor (`roles.rs`).
                    let Some((ConstructorNumber::ONLY, piece)) = self.number_and_fields(item)?
                    else {
                        return Ok(None);
                    };
                    let [.., type_, token] = piece[..] else {
                        return Ok(None);
                    };
                    items.push((type_, token));
                    at = rest;
                }
                _ => return Ok(None),
            }
        }
    }

    /// The rule of a cut: an access to a record held in a constructor of
    /// `Content` gives, in a tuple of the type it states, the access to
    /// the cell of each field in the program, the `tracked` fields of its
    /// content, and the shell, which names each such token that is not
    /// single (`cut_pieces`). It takes the access and gives new values.
    /// Its first step asks the type stated (`Cut`). O(the fields).
    ///
    /// The rule of a cut through an instance (`Through`) is the cut of
    /// a token of its family: through an instance of `Divisible`, into
    /// the token at each field in the program at its part, and no shell
    /// (`divided.rs`); through one of `Shelled`, the cut of an access
    /// with the family of the instance in the place of `Access`, its
    /// pieces and its shell of that family. It asks the instance after
    /// the type, where nothing is counted, then the token. The two are one
    /// text (`Way`), whose parts differ by type.
    pub fn cut<W: Way>(&mut self, node: Fresh) -> PartStep<Cut<W>> {
        // What it moves stands where it begins, not where its parts end.
        let place = self.count_place();
        self.enter_type();
        PartStep::asks(
            self,
            Box::new(Cut::Pieces {
                node,
                place,
                way: std::marker::PhantomData,
            }),
            PartAt::Any,
        )
    }

    /// The tokens the cut through an instance of `Divisible` gives,
    /// against the type of the pieces stated: the token of the family at
    /// each field in the program, at the part of the whole.
    fn cut_through_stands(&mut self, stated: Value, token: Value, divided: Divided) -> Rule<()> {
        let whole = self.divided_whole(divided, token)?;
        let fields = self.divided_fields(whole[0])?;
        let Some(closure) = self.settled_head(stated)?.tuple_type() else {
            return Err(Wrong::Cut.into());
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() as usize != fields.len() {
            return Err(Wrong::Cut.into());
        }
        for field in fields {
            let binder = self.parameter(&telescope)?;
            self.divided_piece(divided, whole, field, binder)?;
            self.bind(&mut telescope)?;
        }
        Ok(())
    }

    /// The tokens the cut of a token that holds its content gives,
    /// against the type of the pieces stated: each piece of `derived` at
    /// its binder, and the shell, naming each token that is not single.
    /// The token is of the family the shell states: an access with no
    /// instance, or of the family of the instance of `Shelled` it is cut
    /// through (`divided.rs`).
    fn cut_stands(&mut self, stated: Value, access: Value, through: Option<Shelled>) -> Rule<()> {
        let Some(closure) = self.settled_head(stated)?.tuple_type() else {
            return Err(Wrong::Cut.into());
        };
        // A cut whose shell keeps a constructor is the start of it: of the
        // whole access to an empty cell, into an empty access to each
        // field of that constructor, its code the store of the tag
        // (`language/memory.md`, A variant in a cell).
        let (kept, family) = self.stated_shell(closure)?;
        let family = match through {
            Some(through) => {
                self.fits_alone(through.value(), family.value())?;
                through
            }
            None if self.of_access(family) => family,
            None => return Err(Wrong::Cut.into()),
        };
        let parts = match self.family_whole(family, access) {
            Ok(parts) => parts,
            Err(Refusal::Wrong(Wrong::Cut)) => return Err(Wrong::Mismatch.into()),
            Err(refusal) => return Err(refusal),
        };
        let [of, at, content, part] = parts;
        let whole = self.is_whole(access, part)?;
        if kept.is_some() && (!whole || self.content_value(content)? != Some(None)) {
            return Err(Wrong::Cut.into());
        }
        let derived = self.cut_pieces(of, content, kept, whole)?;
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() as usize != derived.len() + 1 {
            return Err(Wrong::Cut.into());
        }
        let mut named = Vec::new();
        for piece in derived {
            let binder = self.parameter(&telescope)?;
            self.piece_stands(binder, piece, family, [of, at, part])?;
            let local = self.bind(&mut telescope)?;
            // A token is named at the type of its piece, which a cut below
            // the whole scales.
            if let Piece::Token { single: false, .. } = piece {
                named.push((binder, local.into()));
            }
        }
        let shell = self.parameter(&telescope)?;
        self.shell_stands(shell, parts, &named)
    }

    /// The constructor the shell of a stated cut keeps, its last binder,
    /// none where it keeps none (`.None`), and the family it names.
    /// O(the binders).
    fn stated_shell(
        &mut self,
        closure: crate::value::Closure,
    ) -> Rule<(Option<ConstructorNumber>, Shelled)> {
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() + 1 < telescope.count() {
            self.bind(&mut telescope)?;
        }
        let shell = self.parameter(&telescope)?;
        let Some([.., kept, family]) = self.shell_parts(shell)? else {
            return Err(Wrong::Cut.into());
        };
        Ok((self.kept_constructor(kept)?, self.family(family)?))
    }

    /// The number of the constructor a `kept` of a shell names: none for
    /// `.None`. `Cut` where it is no `Option` of a closed number.
    ///
    /// # Errors
    ///
    /// `Cut`, and the bound of the check.
    pub fn kept_constructor(&mut self, kept: Value) -> Rule<Option<ConstructorNumber>> {
        let constructed = self.number_and_fields(kept)?;
        match constructed.map(|(number, fields)| (OptionForm::of_number(number), fields)) {
            Some((Some(OptionForm::None), _)) => Ok(None),
            Some((Some(OptionForm::Some), fields)) => {
                let number = *fields.last().ok_or(Wrong::Cut)?;
                let words = self.closed_natural(number)?.ok_or(Wrong::Cut)?;
                Ok(Some(
                    ConstructorNumber::of_natural(&words).ok_or(Wrong::Cut)?,
                ))
            }
            _ => Err(Wrong::Cut.into()),
        }
    }

    /// A token a move takes is walked where a binder of a token type
    /// holds it, as an argument of a `tracked function` is: `holder` is a
    /// type of the class it is held at. The position is left where the
    /// token is taken.
    pub(crate) fn token_begins(&mut self, holder: Value) -> Rule<()> {
        Ok(self.enter_held(holder, None, luminus_count::log::Given::binder())?)
    }

    /// A move gives a new value, and emits no code: it moves tokens, as a
    /// tracked function does. `place` is where it began.
    pub(crate) fn moved(&mut self, place: Spot) {
        self.called(
            place,
            luminus_terms::Kind::Tracked,
            luminus_work::entries::Verdict::NoTerm,
            &[],
            (false, false),
            None,
        );
    }

    /// The rule of a mend: the shell of a cut and a piece for each field
    /// the cut gives give the token of the type it states, of the
    /// shell's family (an access, or the token of a former cut through
    /// its instance of `Shelled`), at the shell's cell type, address and
    /// part. Where the content stated is
    /// the shell's, each piece is what the cut of that content gives, a
    /// token not single the one the shell names; otherwise the part is
    /// the whole and each piece is what the cut of the content stated
    /// gives, a token the field of that content, or the one the shell
    /// names where that field is the shell's. It takes the shell and the
    /// `count` pieces and gives a new value. Its first step asks the type
    /// stated (`Mend`). O(the fields).
    ///
    /// The rule of a mend through an instance of `Divisible` (`Through`)
    /// is the mend of the token of its family at the record, from the
    /// token at each field in the program at its part: it asks the
    /// instance after the type, where nothing is counted, in the place of
    /// the shell (`divided.rs`). The two are one text (`Way`), whose parts
    /// differ by type.
    pub fn mend<W: Way>(&mut self, node: Fresh, count: usize) -> PartStep<Mend<W>> {
        // What it moves stands where it begins, not where its parts end.
        let place = self.count_place();
        self.enter_type();
        PartStep::asks(
            self,
            Box::new(Mend::Type {
                node,
                place,
                count,
                way: std::marker::PhantomData,
            }),
            PartAt::Any,
        )
    }

    /// What the mend through an instance of `Divisible` reads off it,
    /// against the token it states: the fields whose tokens it takes.
    fn mend_through_stands(
        &mut self,
        token: Value,
        instance: Value,
        count: usize,
    ) -> Rule<Mending> {
        let divided = self.divided(instance)?;
        let whole = self.divided_whole(divided, token)?;
        let fields = self.divided_fields(whole[0])?;
        if fields.len() != count {
            return Err(Wrong::Mend.into());
        }
        Ok(Mending {
            parts: whole,
            family: None,
            derived: Vec::new(),
            known: Vec::new(),
            through: Some(Box::new((divided, fields))),
        })
    }

    /// What a mend reads off its shell, against the token it states, of
    /// the shell's family: the pieces the cut gives, and the tokens the
    /// shell names of the content it was cut from, by field. A shell is
    /// made only by a cut, which took the instance its family asks.
    fn mend_stands(&mut self, access: Value, shell: Value, count: usize) -> Rule<Mending> {
        let Some([cell, address, held, shell_part, taken, kept, family]) =
            self.shell_parts(shell)?
        else {
            return Err(Wrong::Mismatch.into());
        };
        let family: Shelled = self.family(family)?;
        let [of, at, content, part] = match self.family_whole(family, access) {
            Ok(parts) => parts,
            Err(Refusal::Wrong(Wrong::Cut)) => return Err(Wrong::Mismatch.into()),
            Err(refusal) => return Err(refusal),
        };
        self.fits_alone(cell, of)?;
        self.fits_alone(address, at)?;
        self.fits_alone(shell_part, part)?;
        let kept = self.kept_constructor(kept)?;
        let whole = self.is_whole(access, part)?;
        let same = self.converts_as_it_stands(content, held)?;
        if !same && !whole {
            return Err(Wrong::Mend.into());
        }
        // The mend gives the constructor the shell was cut at and no
        // other (`language/memory.md`, A variant in a cell).
        let constructor = match kept {
            Some(kept) => Some(kept),
            None => self.content_constructor(of, held)?,
        };
        let derived = self.cut_pieces(of, content, constructor, whole)?;
        if derived.len() != count {
            return Err(Wrong::Mend.into());
        }
        // The tokens the shell names, against the fields of its content.
        let named = self.named_pieces(taken)?.ok_or(Wrong::Mend)?;
        let before = match self.content_value(held)? {
            Some(Some(_)) => self.cut_pieces(of, held, None, whole)?,
            _ => Vec::new(),
        };
        let mut old_tokens = before.iter().filter_map(|old| match *old {
            Piece::Token {
                field,
                value,
                single: false,
                ..
            } => Some((field, value)),
            Piece::Cell { .. } | Piece::Token { .. } => None,
        });
        let mut names = named.iter().map(|&(_, token)| token);
        let mut known: Vec<(u32, Named)> = Vec::new();
        for (field, value) in old_tokens.by_ref() {
            let Some(name) = names.next() else {
                return Err(Wrong::Mend.into());
            };
            known.push((field, (value, name)));
        }
        Ok(Mending {
            parts: [of, at, part],
            family: Some(Box::new(family)),
            derived,
            known,
            through: None,
        })
    }

    /// The constructor a content of a cell of type `of` is at: of its
    /// value, or the one its type leaves; none where it is
    /// `.Uninitialized` or tells none. The mend gives the constructor its
    /// shell was cut at and no other.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and the unknown the type waits on.
    pub fn content_constructor(
        &mut self,
        of: Value,
        held: Value,
    ) -> Rule<Option<ConstructorNumber>> {
        Ok(match self.content_value(held)? {
            Some(Some(value)) => self
                .frame_at(of, Some(value))?
                .map(|frame| frame.constructor),
            _ => None,
        })
    }

    /// Refuses unless a piece a mend takes is the one the cut gives: its
    /// type, and a token not single the one the cut of the content gave,
    /// or the one the shell names for that field.
    fn piece_mends(&mut self, given: &Typed, mending: &Mending, position: usize) -> Rule<()> {
        if let Some((divided, fields)) = mending.through.as_deref() {
            let field = *fields.get(position).ok_or(Wrong::Mend)?;
            return self.divided_piece(*divided, mending.parts, field, given.type_());
        }
        let expected = *mending.derived.get(position).ok_or(Wrong::Mend)?;
        let family = *mending.family.as_deref().ok_or(Wrong::Mend)?;
        self.piece_stands(given.type_(), expected, family, mending.parts)?;
        if let Piece::Token {
            field,
            value,
            single: false,
            ..
        } = expected
        {
            let token = self.value(given)?;
            let mut holds = self.converts_as_it_stands(token, value)?;
            if !holds
                && let Some(&(_, (old, name))) = mending.known.iter().find(|(at, _)| *at == field)
            {
                holds = self.converts_as_it_stands(value, old)?
                    && self.converts_as_it_stands(token, name)?;
            }
            if !holds {
                return Err(Wrong::Mend.into());
            }
        }
        Ok(())
    }
}

/// Which part the rule of a cut alone asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CutPart {
    /// The type of the pieces it states, where nothing is counted.
    Pieces,
    /// The access, held as an argument of a tracked function.
    Access,
}

/// Which part the rule of a cut through an instance asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CutThroughPart {
    /// The type of the pieces it states, where nothing is counted.
    Pieces,
    /// The instance of `Divisible` or `Shelled` it cuts through, where
    /// nothing is counted.
    Instance,
    /// The token cut, held as an argument of a tracked function.
    Access,
}

/// Which part the rule of a mend alone asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MendPart {
    /// The type of the access it states, where nothing is counted.
    Type,
    /// The shell, a token held as an argument of a tracked function.
    Shell,
    /// The piece of this position, a token held so.
    Piece(usize),
}

/// Which part the rule of a mend through an instance asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MendThroughPart {
    /// The type of the token it states, where nothing is counted.
    Type,
    /// The instance of `Divisible` it mends through, in the place of the
    /// shell, where nothing is counted.
    Instance,
    /// The piece of this position, a token held so.
    Piece(usize),
}

/// How a cut or a mend goes: alone, or through an instance in the place
/// of what it takes alone. The rule of each is one text over the way,
/// and the way says by type which parts it asks, so a driver is asked for
/// no part the term it walks lacks: a cut alone has no step that asks an
/// instance (`Asking` is no value).
pub trait Way: crate::kernel::steps::waiting::sealed::Sealed + std::marker::Sized {
    type CutPart: Copy;
    type MendPart: Copy;
    /// What a cut that asks its instance holds: none alone.
    type Asking;
    /// What a cut holds of its instance once taken: nothing alone.
    type Instance;

    fn cut_pieces() -> Self::CutPart;
    fn cut_instance(asking: &Self::Asking) -> Self::CutPart;
    fn cut_access() -> Self::CutPart;
    fn mend_type() -> Self::MendPart;
    /// The shell, or the instance in its place.
    fn mend_shell() -> Self::MendPart;
    fn mend_piece(position: usize) -> Self::MendPart;

    /// The step after the pieces of a cut: the access alone, the
    /// instance through one.
    fn pieces_taken(
        check: &mut Typing<'_>,
        at: (Fresh, Spot),
        pieces: Typed,
        stated: Value,
    ) -> Rule<PartStep<Cut<Self>>>;

    /// The step after the instance of a cut, which only a cut through one
    /// asks.
    fn instance_taken(
        check: &mut Typing<'_>,
        asking: Self::Asking,
        cut: (Fresh, Spot, Typed, Value),
        part: Typed,
    ) -> Rule<PartStep<Cut<Self>>>;

    /// What a cut reads of its access: that the pieces stated are those
    /// it gives.
    fn access_stands(
        check: &mut Typing<'_>,
        stated: Value,
        access: &Typed,
        instance: &Self::Instance,
    ) -> Rule<()>;

    /// The primitive a cut writes of its access.
    fn cut_written(
        check: &mut Typing<'_>,
        instance: Self::Instance,
        access: luminus_terms::Inferable,
    ) -> Rule<WrittenPrimitive<'static>>;

    /// What a mend does once the type of its access is taken: it asks the
    /// shell, a token, or the instance, where nothing is counted.
    fn type_taken(check: &mut Typing<'_>, access: Value) -> Rule<()>;

    /// What a mend reads off its shell, or its instance, against the
    /// token it states.
    fn mend_reads(
        check: &mut Typing<'_>,
        access: Value,
        shell: &Typed,
        count: usize,
    ) -> Rule<Mending>;
}

/// A cut or a mend alone.
pub enum Alone {}

/// A cut or a mend through an instance.
pub enum Through {}

impl crate::kernel::steps::waiting::sealed::Sealed for Alone {}

impl crate::kernel::steps::waiting::sealed::Sealed for Through {}

impl Way for Alone {
    type CutPart = CutPart;
    type MendPart = MendPart;
    type Asking = std::convert::Infallible;
    type Instance = ();

    fn cut_pieces() -> CutPart {
        CutPart::Pieces
    }

    fn cut_instance(asking: &std::convert::Infallible) -> CutPart {
        match *asking {}
    }

    fn cut_access() -> CutPart {
        CutPart::Access
    }

    fn mend_type() -> MendPart {
        MendPart::Type
    }

    fn mend_shell() -> MendPart {
        MendPart::Shell
    }

    fn mend_piece(position: usize) -> MendPart {
        MendPart::Piece(position)
    }

    fn pieces_taken(
        check: &mut Typing<'_>,
        (node, place): (Fresh, Spot),
        pieces: Typed,
        stated: Value,
    ) -> Rule<PartStep<Cut<Self>>> {
        // The access is given as to a binder of its type, a token.
        check.token_begins(stated)?;
        let next = Cut::Access {
            node,
            place,
            pieces,
            stated,
            instance: (),
        };
        Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
    }

    fn instance_taken(
        _check: &mut Typing<'_>,
        asking: std::convert::Infallible,
        _: (Fresh, Spot, Typed, Value),
        _part: Typed,
    ) -> Rule<PartStep<Cut<Self>>> {
        match asking {}
    }

    fn access_stands(check: &mut Typing<'_>, stated: Value, access: &Typed, (): &()) -> Rule<()> {
        check.cut_stands(stated, access.type_(), None)
    }

    fn cut_written(
        _check: &mut Typing<'_>,
        (): (),
        access: luminus_terms::Inferable,
    ) -> Rule<WrittenPrimitive<'static>> {
        Ok(WrittenPrimitive::Cut { access })
    }

    fn type_taken(check: &mut Typing<'_>, access: Value) -> Rule<()> {
        check.token_begins(access)
    }

    fn mend_reads(
        check: &mut Typing<'_>,
        access: Value,
        shell: &Typed,
        count: usize,
    ) -> Rule<Mending> {
        check.mend_stands(access, shell.type_(), count)
    }
}

impl Way for Through {
    type CutPart = CutThroughPart;
    type MendPart = MendThroughPart;
    type Asking = ();
    type Instance = (Typed, CutThrough);

    fn cut_pieces() -> CutThroughPart {
        CutThroughPart::Pieces
    }

    fn cut_instance((): &()) -> CutThroughPart {
        CutThroughPart::Instance
    }

    fn cut_access() -> CutThroughPart {
        CutThroughPart::Access
    }

    fn mend_type() -> MendThroughPart {
        MendThroughPart::Type
    }

    fn mend_shell() -> MendThroughPart {
        MendThroughPart::Instance
    }

    fn mend_piece(position: usize) -> MendThroughPart {
        MendThroughPart::Piece(position)
    }

    fn pieces_taken(
        check: &mut Typing<'_>,
        (node, place): (Fresh, Spot),
        pieces: Typed,
        stated: Value,
    ) -> Rule<PartStep<Cut<Self>>> {
        check.enter_type();
        let next = Cut::Instance {
            node,
            place,
            pieces,
            stated,
            asking: (),
        };
        Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
    }

    fn instance_taken(
        check: &mut Typing<'_>,
        (): (),
        (node, place, pieces, stated): (Fresh, Spot, Typed, Value),
        part: Typed,
    ) -> Rule<PartStep<Cut<Self>>> {
        check.take(&part)?;
        check.leave();
        let through = match check.shelled(part.type_())? {
            Some(shelled) => CutThrough::Shelled(shelled),
            None => CutThrough::Divided(check.divided(part.type_())?),
        };
        check.token_begins(stated)?;
        let next = Cut::Access {
            node,
            place,
            pieces,
            stated,
            instance: (part, through),
        };
        Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
    }

    fn access_stands(
        check: &mut Typing<'_>,
        stated: Value,
        access: &Typed,
        (_, through): &(Typed, CutThrough),
    ) -> Rule<()> {
        match through {
            CutThrough::Divided(divided) => {
                check.cut_through_stands(stated, access.type_(), *divided)
            }
            CutThrough::Shelled(shelled) => {
                check.cut_stands(stated, access.type_(), Some(*shelled))
            }
        }
    }

    fn cut_written(
        check: &mut Typing<'_>,
        (instance, _): (Typed, CutThrough),
        access: luminus_terms::Inferable,
    ) -> Rule<WrittenPrimitive<'static>> {
        Ok(WrittenPrimitive::CutThrough {
            instance: check.here_inferred(&instance)?,
            token: access,
        })
    }

    fn type_taken(check: &mut Typing<'_>, _access: Value) -> Rule<()> {
        check.enter_type();
        Ok(())
    }

    fn mend_reads(
        check: &mut Typing<'_>,
        access: Value,
        instance: &Typed,
        count: usize,
    ) -> Rule<Mending> {
        check.mend_through_stands(access, instance.type_(), count)
    }
}

/// The rule of a cut in work, alone or through an instance (`Way`).
pub enum Cut<W: Way> {
    Pieces {
        node: Fresh,
        place: Spot,
        way: std::marker::PhantomData<W>,
    },
    Instance {
        node: Fresh,
        place: Spot,
        pieces: Typed,
        stated: Value,
        asking: W::Asking,
    },
    Access {
        node: Fresh,
        place: Spot,
        pieces: Typed,
        stated: Value,
        instance: W::Instance,
    },
}

/// What the instance a cut is through tells: of `Divisible`, a cut with
/// no shell; of `Shelled`, the cut of an access with the family of the
/// instance in the place of `Access`.
#[derive(Clone, Copy)]
pub enum CutThrough {
    Divided(Divided),
    Shelled(Shelled),
}

impl<W: Way> crate::kernel::steps::waiting::sealed::Sealed for Cut<W> {}

impl<W: Way> Parts for Cut<W> {
    type Part = W::CutPart;
    type Read = ();

    fn asked(&self) -> W::CutPart {
        match self {
            Self::Pieces { .. } => W::cut_pieces(),
            Self::Instance { asking, .. } => W::cut_instance(asking),
            Self::Access { .. } => W::cut_access(),
        }
    }

    /// What the cut reads of the access: that the pieces stated are those
    /// it gives.
    ///
    /// # Errors
    ///
    /// `Mismatch` where the part is no access; `Cut` where the pieces
    /// stated are not those; and what `cut_pieces` refuses.
    fn reads<'s>(&self, check: &mut Typing<'s>, part: &Typed) -> Rule<()> {
        match self {
            Self::Access {
                stated, instance, ..
            } => W::access_stands(check, *stated, part, instance),
            Self::Pieces { .. } | Self::Instance { .. } => Ok(()),
        }
    }

    /// # Errors
    ///
    /// `NotAType`.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'s>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        match *self {
            Self::Pieces { node, place, .. } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                check.leave();
                let stated = check.value(&part)?;
                W::pieces_taken(check, (node, place), part, stated)
            }
            Self::Instance {
                node,
                place,
                pieces,
                stated,
                asking,
            } => W::instance_taken(check, asking, (node, place, pieces, stated), part),
            Self::Access {
                node,
                place,
                pieces,
                stated,
                instance,
            } => {
                check.take(&part)?;
                check.leave();
                check.moved(place);
                let access = check.here_inferred(&part)?;
                let pieces = check.here(&pieces);
                let primitive = W::cut_written(check, instance, access)?;
                Ok(PartStep::Typed(check.typed(
                    node,
                    stated,
                    None,
                    |builder| builder.primitive(pieces, primitive).term(),
                )))
            }
        }
    }
}

/// What a mend reads off its shell: the token's cell type, address and
/// part, the family of the shell, the pieces the cut gives, and the
/// tokens the shell names of the content it was cut from, by field.
/// Through an instance of `Divisible`, what it tells and the fields whose
/// tokens the mend takes, the parts those of the token stated.
pub struct Mending {
    parts: Whole,
    family: Option<Box<Shelled>>,
    derived: Vec<Piece>,
    known: Vec<(u32, Named)>,
    through: Option<Box<DividedFields>>,
}

/// What a mend through an instance of `Divisible` reads off it: what the
/// instance tells, and each field the mend takes the token at, with its
/// cell type.
type DividedFields = (Divided, Vec<(FieldAt, FieldCell)>);

impl Mending {
    /// How many pieces the mend takes.
    fn count(&self) -> usize {
        match self.through.as_deref() {
            Some((_, fields)) => fields.len(),
            None => self.derived.len(),
        }
    }
}

/// The rule of a mend in work, alone or through an instance (`Way`).
pub enum Mend<W: Way> {
    Type {
        node: Fresh,
        place: Spot,
        count: usize,
        way: std::marker::PhantomData<W>,
    },
    /// It asks the shell, or the instance in its place.
    Shell {
        node: Fresh,
        place: Spot,
        count: usize,
        type_: Typed,
        access: Value,
        way: std::marker::PhantomData<W>,
    },
    Pieces {
        node: Fresh,
        place: Spot,
        type_: Typed,
        access: Value,
        shell: Typed,
        /// Boxed, since a step moves the rule at each piece.
        mending: Box<Mending>,
        pieces: Vec<Typed>,
    },
}

impl<W: Way> crate::kernel::steps::waiting::sealed::Sealed for Mend<W> {}

impl<W: Way> Parts for Mend<W> {
    type Part = W::MendPart;
    /// What the shell tells of the mend, read where the shell is asked.
    type Read = Option<Mending>;

    fn asked(&self) -> W::MendPart {
        match self {
            Self::Type { .. } => W::mend_type(),
            Self::Shell { .. } => W::mend_shell(),
            Self::Pieces { pieces, .. } => W::mend_piece(pieces.len()),
        }
    }

    /// What the mend reads of the shell, and that a piece is the one it
    /// takes.
    ///
    /// # Errors
    ///
    /// `Mismatch` where the shell is no shell; `Mend` where the pieces
    /// are not those, or the content changes below the whole.
    fn reads<'s>(&self, check: &mut Typing<'s>, part: &Typed) -> Rule<Option<Mending>> {
        match self {
            Self::Type { .. } => Ok(None),
            Self::Shell { count, access, .. } => {
                Ok(Some(W::mend_reads(check, *access, part, *count)?))
            }
            Self::Pieces {
                mending, pieces, ..
            } => {
                check.piece_mends(part, mending, pieces.len())?;
                Ok(None)
            }
        }
    }

    /// # Errors
    ///
    /// `NotAType`, `Mismatch` where the type stated is no access.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'s>,
        part: Typed,
        read: Option<Mending>,
    ) -> Rule<PartStep<Self>> {
        match *self {
            Self::Type {
                node,
                place,
                count,
                way,
            } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                check.leave();
                let access = check.value(&part)?;
                W::type_taken(check, access)?;
                let next = Self::Shell {
                    node,
                    place,
                    count,
                    type_: part,
                    access,
                    way,
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
            }
            Self::Shell {
                node,
                place,
                count,
                type_,
                access,
                ..
            } => {
                check.take(&part)?;
                check.leave();
                let mending = read.ok_or(Wrong::malformed())?;
                let next = Self::Pieces {
                    node,
                    place,
                    type_,
                    access,
                    shell: part,
                    mending: Box::new(mending),
                    pieces: Vec::with_capacity(count),
                };
                next.next_piece(check)
            }
            Self::Pieces {
                node,
                place,
                type_,
                access,
                shell,
                mending,
                mut pieces,
            } => {
                check.take(&part)?;
                check.leave();
                pieces.push(part);
                let next = Self::Pieces {
                    node,
                    place,
                    type_,
                    access,
                    shell,
                    mending,
                    pieces,
                };
                next.next_piece(check)
            }
        }
    }
}

impl<'s, W: Way> Mend<W> {
    /// Asks the next piece, or ends the mend once each is taken.
    fn next_piece(self, check: &mut Typing<'s>) -> Rule<PartStep<Self>> {
        let Self::Pieces {
            node,
            place,
            type_,
            access,
            shell,
            mending,
            pieces,
        } = self
        else {
            return Err(Wrong::malformed().into());
        };
        if pieces.len() < mending.count() {
            check.token_begins(access)?;
            let next = Self::Pieces {
                node,
                place,
                type_,
                access,
                shell,
                mending,
                pieces,
            };
            return Ok(PartStep::asks(check, Box::new(next), PartAt::Any));
        }
        check.moved(place);
        let type_here = check.here(&type_);
        let shell = check.here_inferred(&shell)?;
        let mut written = Vec::with_capacity(pieces.len());
        for piece in &pieces {
            written.push(check.here_inferred(piece)?);
        }
        let primitive = match mending.through {
            Some(_) => WrittenPrimitive::MendThrough {
                instance: shell,
                pieces: &written,
            },
            None => WrittenPrimitive::Mend {
                shell,
                pieces: &written,
            },
        };
        Ok(PartStep::Typed(check.typed(
            node,
            access,
            None,
            |builder| builder.primitive(type_here, primitive).term(),
        )))
    }
}

/// The number of the constructor a value is of, and its arguments.
type Constructed = (ConstructorNumber, Vec<Value>);

/// The former `Unaligned` of a packed cell type, and the type it packs.
type Packed = (RigidNode, Value);

/// A token a shell names: its type, and the token.
pub type Named = (Value, Value);

impl<'s> Typing<'s> {
    /// The rule of a list: its type is the `List` at a type, and each of
    /// its `count` values has that type, standing where the first field
    /// of the constructor that prepends holds it, each a part asked in
    /// turn (`Items`). O(the values), in a loop.
    ///
    /// # Errors
    ///
    /// `ListUnexpected` where the type is no `List`, and the unknown it
    /// waits on.
    pub fn list(&mut self, node: Fresh, expected: Expected, count: usize) -> Rule<PartStep<Items>> {
        let type_ = self.asked_at(expected)?;
        let settled = self.settled_head(type_)?;
        let head = settled.value();
        let Some(rigid) = settled.rigid() else {
            return Err(Wrong::ListUnexpected.into());
        };
        let rigid = self.state().region()[rigid];
        let (Some(Known::List), Some(parameters)) =
            (self.known_name(rigid.global()), rigid.arguments())
        else {
            return Err(Wrong::ListUnexpected.into());
        };
        let prepend = self
            .state()
            .constructor_mention(
                self.work(),
                rigid.mention(),
                luminus_values::enumerations::ListForm::Prepend.number(),
            )
            .ok_or(Wrong::malformed())?;
        let declared = self.evaluating(|machine, work| machine.declared_type(work, prepend))?;
        let mut telescope = self.telescope(declared)?;
        let of = self
            .state()
            .region()
            .argument(parameters, 0)
            .ok_or(Wrong::malformed())?;
        self.give(&mut telescope, of)?;
        let mark = self.next_binder(&telescope)?.mark;
        let item = self.parameter(&telescope)?;
        let rule = Items {
            node,
            ends: ItemsEnd::List { type_, head },
            item,
            mark,
            count,
            items: Vec::with_capacity(count),
            raised: None,
        };
        Box::new(rule).next_item(self)
    }

    /// The rule of an array where code runs (`language/memory.md`,
    /// Arrays), of `count` items: its type is `Array(T, n)`, `n` that
    /// count; the type of its cells, `cells`, is the `List` of
    /// `Content(T)` the array fits; each item is a `T`, held as a field of
    /// the array is, each a part asked in turn (`Items`). O(the items),
    /// in a loop.
    ///
    /// # Errors
    ///
    /// `ListUnexpected` where the type is no array, `Mismatch` where the
    /// count or the cells differ, and the unknown it waits on.
    pub fn array(
        &mut self,
        node: Fresh,
        expected: Expected,
        cells: Value,
        count: usize,
    ) -> Rule<PartStep<Items>> {
        let (head, held) = self.array_head(expected, cells, Some(count))?;
        let rule = Items {
            node,
            ends: ItemsEnd::Array { head, cells },
            item: held,
            mark: None,
            count,
            items: Vec::with_capacity(count),
            raised: None,
        };
        Box::new(rule).next_item(self)
    }

    /// The rule of an array of one item repeated (`[e; n]`): its type is
    /// `Array(T, n)` at any count, a key among them, and its cells as
    /// those of an array of items; it asks the one item, a `T` at class
    /// `free`, since it is taken `n` times (`RepeatedItem`). O(1).
    ///
    /// # Errors
    ///
    /// As `array`, but for the count.
    pub fn repeated_array(
        &mut self,
        node: Fresh,
        expected: Expected,
        cells: Value,
    ) -> Rule<PartStep<RepeatedItem>> {
        let (head, held) = self.array_head(expected, cells, None)?;
        self.enter_held(held, Some(Class::Free), Given::built())?;
        self.given_starts(true);
        let raised = self.raised();
        let asked = self.expected(held);
        let rule = RepeatedItem {
            node,
            head,
            cells,
            raised,
        };
        Ok(PartStep::asks(self, Box::new(rule), PartAt::Type(asked)))
    }

    /// What the rule of an array reads of the type asked: its weak head,
    /// an `Array(T, n)` whose cells `cells` fits, and `T`; where a count is
    /// given, `n` is that count.
    fn array_head(
        &mut self,
        expected: Expected,
        cells: Value,
        count: Option<usize>,
    ) -> Rule<(Value, Value)> {
        let type_ = self.asked_at(expected)?;
        let head = self.settled_head(type_)?.value();
        let Some((
            Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            },
            arguments,
        )) = self.known_applied(head)?
        else {
            return Err(Wrong::ListUnexpected.into());
        };
        let [held, length] = arguments[..] else {
            return Err(Wrong::malformed().into());
        };
        let closed = self.natural_form(length)?;
        if let Some(count) = count {
            let stated_count = luminus_structures::natural::from_word(count as u64);
            if closed.rest().is_some() || *closed.closed() != stated_count {
                return Err(Wrong::Mismatch.into());
            }
        }
        self.fits_alone(head, cells)?;
        Ok((head, held))
    }

    /// The rule of a list of cells seen as an array (`language/memory.md`,
    /// The length of a content): it asks the array type, `Array(T, n)`;
    /// the mention of a member stated `array_length`; the list, where the
    /// array stands, whose type the array type fits; and the proof of its
    /// length, at the type the statement gives at `T`, `n` and the list,
    /// where nothing is counted (`Sized`). The value is the list's. O(1)
    /// beside the parts.
    pub fn sized(&mut self, node: Fresh) -> PartStep<Sized> {
        self.enter_type();
        PartStep::asks(self, Box::new(Sized::Type { node }), PartAt::Any)
    }
}

/// What the rule of a list or of an array ends with, beside its items.
enum ItemsEnd {
    /// A list: its type, and its weak head.
    List { type_: Value, head: Value },
    /// An array: its type at its weak head, and the type of its cells.
    Array { head: Value, cells: Value },
}

/// The rule of an array of one item repeated in work
/// (`Check::repeated_array`): it asks the item, and the array is written
/// where the item is taken.
pub struct RepeatedItem {
    node: Fresh,
    head: Value,
    cells: Value,
    /// Where the count stood before the item asked.
    raised: luminus_count::log::Raised,
}

impl crate::kernel::steps::waiting::sealed::Sealed for RepeatedItem {}

impl Parts for RepeatedItem {
    /// The position of the item, the one.
    type Part = usize;
    type Read = ();

    fn asked(&self) -> usize {
        0
    }

    fn reads<'s>(&self, _check: &mut Typing<'s>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `Misplaced`, what the class of the item refuses, `Mismatch` where
    /// the type states no count, and where the type or the cells stated
    /// are not those.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'s>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        let Self {
            node,
            head,
            cells,
            raised,
        } = *self;
        check.take(&part)?;
        check.argument_ends(raised)?;
        let sort = Value::sort(None);
        let type_term = array_type_stated(check, node, head, sort)?;
        // The item is taken as many times as the count of the type says,
        // which evaluation reads off the term: a list where it is a closed
        // number, and a value nothing opens otherwise.
        if !matches!(check.work().form(type_term).application(), Some((_, arguments)) if arguments.iter().nth(1).is_some())
        {
            return Err(Wrong::Mismatch.into());
        }
        let cells_term = array_cells_stated(check, node, cells, sort)?;
        let item = check.here(&part);
        let primitive = WrittenPrimitive::RepeatedArray {
            cells_type: cells_term,
            item,
        };
        Ok(PartStep::Typed(check.typed(node, head, None, |builder| {
            builder.primitive(type_term, primitive).term()
        })))
    }
}

/// The type an array is written at, the one a finished term states
/// (`Check::stated`), at its weak head `head`.
fn array_type_stated(check: &mut Typing<'_>, node: Fresh, head: Value, sort: Value) -> Rule<Term> {
    check.stated(node, head, sort, |form| match form {
        Form::Primitive {
            type_,
            primitive: Primitive::Array { .. } | Primitive::RepeatedArray { .. },
        } => Some(type_),
        Form::Variable(_)
        | Form::Mention(..)
        | Form::Sort(..)
        | Form::FunctionType { .. }
        | Form::Function { .. }
        | Form::Application { .. }
        | Form::Sequence { .. }
        | Form::Match(..)
        | Form::TupleType { .. }
        | Form::Tuple { .. }
        | Form::Projection { .. }
        | Form::Primitive { .. }
        | Form::Cast { .. }
        | Form::Decided { .. }
        | Form::Ap { .. }
        | Form::Number { .. }
        | Form::Offset { .. }
        | Form::List { .. }
        | Form::Unknown { .. } => None,
    })
}

/// The type of the cells an array is written with, the one a finished
/// term states (`Check::stated`).
fn array_cells_stated(
    check: &mut Typing<'_>,
    node: Fresh,
    cells: Value,
    sort: Value,
) -> Rule<Term> {
    check.stated(node, cells, sort, |form| match form {
        Form::Primitive {
            primitive:
                Primitive::Array { cells_type, .. } | Primitive::RepeatedArray { cells_type, .. },
            ..
        } => Some(cells_type),
        Form::Variable(_)
        | Form::Mention(..)
        | Form::Sort(..)
        | Form::FunctionType { .. }
        | Form::Function { .. }
        | Form::Application { .. }
        | Form::Sequence { .. }
        | Form::Match(..)
        | Form::TupleType { .. }
        | Form::Tuple { .. }
        | Form::Projection { .. }
        | Form::Primitive { .. }
        | Form::Cast { .. }
        | Form::Decided { .. }
        | Form::Ap { .. }
        | Form::Number { .. }
        | Form::Offset { .. }
        | Form::List { .. }
        | Form::Unknown { .. } => None,
    })
}

/// The rule of a list or of an array in work: it asks each item in
/// turn, at the type of an item, held as a field of the value built.
pub struct Items {
    node: Fresh,
    ends: ItemsEnd,
    item: Value,
    mark: Option<Class>,
    count: usize,
    items: Vec<Typed>,
    /// Where the count stood before the item asked.
    raised: Option<luminus_count::log::Raised>,
}

impl crate::kernel::steps::waiting::sealed::Sealed for Items {}

impl Parts for Items {
    /// The position of the item asked.
    type Part = usize;
    type Read = ();

    fn asked(&self) -> usize {
        self.items.len()
    }

    fn reads<'s>(&self, _check: &mut Typing<'s>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `Misplaced`, and what the class of the item refuses.
    fn taken<'s>(
        mut self: Box<Self>,
        check: &mut Typing<'s>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        check.take(&part)?;
        let raised = self.raised.take().ok_or(Wrong::malformed())?;
        check.argument_ends(raised)?;
        if matches!(self.ends, ItemsEnd::List { .. }) && self.mark == Some(Class::Linear) {
            check.oblige(Obligation::InProgram { type_: self.item })?;
        }
        self.items.push(part);
        self.next_item(check)
    }
}

impl<'s> Items {
    /// Asks the next item where it stands, or ends the list or the array
    /// once each is taken.
    fn next_item(mut self: Box<Self>, check: &mut Typing<'s>) -> Rule<PartStep<Self>> {
        if self.items.len() < self.count {
            check.enter_held(self.item, self.mark, Given::built())?;
            check.given_starts(true);
            self.raised = Some(check.raised());
            let asked = check.expected(self.item);
            return Ok(PartStep::asks(check, self, PartAt::Type(asked)));
        }
        let Self {
            node, ends, items, ..
        } = *self;
        let sort = Value::sort(None);
        let typed = match ends {
            ItemsEnd::List { type_, head } => {
                let stated =
                    check.stated(node, head, sort, |form| form.list().map(|(type_, _)| type_))?;
                let items: Vec<Term> = items.iter().map(|part| check.here(part)).collect();
                check.typed(node, type_, None, |builder| {
                    builder.list(stated, &items).term()
                })
            }
            ItemsEnd::Array { head, cells } => {
                let type_term = array_type_stated(check, node, head, sort)?;
                let cells_term = array_cells_stated(check, node, cells, sort)?;
                let items: Vec<Term> = items.iter().map(|part| check.here(part)).collect();
                let primitive = WrittenPrimitive::Array {
                    cells_type: cells_term,
                    items: &items,
                };
                check.typed(node, head, None, |builder| {
                    builder.primitive(type_term, primitive).term()
                })
            }
        };
        Ok(PartStep::Typed(typed))
    }
}

/// Which part the rule of a list of cells seen as an array asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SizedPart {
    /// The array type, where nothing is counted.
    Type,
    /// The member stated `array_length`, where nothing is counted.
    Statement,
    /// The list of cells, where the array stands.
    Cells,
    /// The proof of its length, where nothing is counted.
    Length,
}

/// The rule of a list of cells seen as an array in work.
pub enum Sized {
    Type {
        node: Fresh,
    },
    Statement {
        node: Fresh,
        type_: Typed,
    },
    Cells {
        node: Fresh,
        type_: Typed,
        statement: Typed,
        array: Value,
        arguments: [Value; 2],
    },
    Length {
        node: Fresh,
        parts: [Typed; 3],
        array: Value,
    },
}

impl crate::kernel::steps::waiting::sealed::Sealed for Sized {}

impl Parts for Sized {
    type Part = SizedPart;
    type Read = ();

    fn asked(&self) -> SizedPart {
        match self {
            Self::Type { .. } => SizedPart::Type,
            Self::Statement { .. } => SizedPart::Statement,
            Self::Cells { .. } => SizedPart::Cells,
            Self::Length { .. } => SizedPart::Length,
        }
    }

    fn reads<'s>(&self, _check: &mut Typing<'s>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `NotAType`, `KnownShape` where the statement is no `array_length`,
    /// `Mismatch` where the type stated is no array, and the unknown a
    /// type waits on.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'s>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        match *self {
            Self::Type { node } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                let next = Self::Statement { node, type_: part };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
            }
            Self::Statement { node, type_ } => {
                check.take(&part)?;
                check.leave();
                let array = check.value(&type_)?;
                let Some((
                    Known::Former {
                        table: Some(luminus_terms::Table::Array),
                        ..
                    },
                    arguments,
                )) = check.known_applied(array)?
                else {
                    return Err(Wrong::Mismatch.into());
                };
                let [held, count] = arguments[..] else {
                    return Err(Wrong::malformed().into());
                };
                let known = check.value(&part)?;
                let Some(rigid) = check
                    .settled_head(known)?
                    .member_applied(check.state().region())
                else {
                    return Err(Wrong::KnownShape.into());
                };
                if rigid.arguments().is_some()
                    || check.known_name(rigid.global()) != Some(Known::ArrayLength)
                {
                    return Err(Wrong::KnownShape.into());
                }
                let next = Self::Cells {
                    node,
                    type_,
                    statement: part,
                    array,
                    arguments: [held, count],
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Fits(array)))
            }
            Self::Cells {
                node,
                type_,
                statement,
                array,
                arguments: [held, count],
            } => {
                check.take(&part)?;
                let list = check.value(&part)?;
                let mut telescope = check.telescope(statement.type_())?;
                for given in [held, count, list] {
                    check.give(&mut telescope, given)?;
                }
                let proved = check.result(&telescope)?;
                check.enter_erased();
                let asked = check.expected(proved);
                let next = Self::Length {
                    node,
                    parts: [type_, part, statement],
                    array,
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Type(asked)))
            }
            Self::Length { node, parts, array } => {
                // Taken where it was asked, where nothing is counted.
                check.take(&part)?;
                check.leave();
                let [type_, cells, statement] = parts;
                let type_ = check.here(&type_);
                let cells = check.here_inferred(&cells)?;
                let statement = check.here_inferred(&statement)?;
                let proof = check.here(&part);
                let primitive = WrittenPrimitive::Sized {
                    cells,
                    proof,
                    statement,
                };
                Ok(PartStep::Typed(check.typed(node, array, None, |builder| {
                    builder.primitive(type_, primitive).term()
                })))
            }
        }
    }
}

impl Typing<'_> {
    /// Whether a content may be forgotten in its cell, its cell left
    /// `.Uninitialized` (`language/memory.md`, Forgetting): its class is
    /// `free`, of the program and not used once. A value used once is
    /// moved out first. The checker asks it before it writes the call of
    /// the instance of `Forgettable` that forgets it. O(the class of the
    /// type).
    ///
    /// # Errors
    ///
    /// `NotForgettable`, the unknown the class waits on, and the bound
    /// of the check.
    pub fn forgettable(&mut self, content: Value) -> Rule<()> {
        let class = self.class_of(content)?;
        if class.in_program == luminus_conversion::class::Answer::Yes
            && class.used_once == luminus_conversion::class::Answer::No
        {
            Ok(())
        } else {
            Err(Wrong::NotForgettable.into())
        }
    }
}
