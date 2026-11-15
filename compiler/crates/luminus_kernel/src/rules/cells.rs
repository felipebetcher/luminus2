//! A record in a cell (`language/memory.md`, A record in a cell, The
//! cells of the fields): the frame of a cell type, the cell of each
//! field, and the address of a field.
//!
//! **The frame.** A cell type is a type whose values have their fields
//! told by their constructor (`typing.rs`, `record_by_constructor`): a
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
//! states it read (`Run::packing`), and each undoes the other by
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
//! Time: O(the binders of the frame up to the field, each walked for the
//! binders before it its type names), per address; O(the values) for a
//! list or an array, in a loop.

use luminus_terms::{Class, Form, Known, Memory, Read, Term};

use crate::rules::check::Check;
use crate::rules::count::{Given, Obligation};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Expected, Over, Typed};
use crate::rules::typing::refusal;
use crate::rules::value::{RigidNode, Value};

/// A binder of the frame of a cell type, given a new variable: its type
/// under the binders before it, its mark, and the variable.
#[derive(Clone, Copy)]
pub(crate) struct FrameBinder<U> {
    pub(crate) type_: Value<U>,
    pub(crate) mark: Option<Class>,
    pub(crate) local: Value<U>,
}

/// The frame of a cell type: the parameters a some-type leaves out, then
/// the fields of its record.
pub(crate) struct Frame<U> {
    pub(crate) parameters: usize,
    pub(crate) binders: Vec<FrameBinder<U>>,
}

/// The cell of a field, as a driver that writes its address reads it.
#[derive(Clone, Copy, Debug)]
pub enum FieldCell<U> {
    /// An erased or `tracked` field: no cell.
    None,
    /// A field that mentions nothing: its cell is its type.
    Type(Value<U>),
    /// A field that mentions others: its cell is a some-type of them.
    Mentions,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The record of the frame of a cell type: the type itself, or the
    /// value of a some-type of one at new variables of its parameters;
    /// none for any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and the unknown the type waits on.
    pub fn cell_record(&mut self, of: Value<R::Unknown>) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        // A packed record's are the record's.
        let of = match self.packed(of)? {
            Some((_, inner)) => inner,
            None => of,
        };
        if let Value::TupleType(closure) = self.weak_head(of)? {
            let mut telescope = self.telescope_of(closure)?;
            let count = telescope.count();
            if count >= 2 {
                let mut erased = true;
                while telescope.given() + 1 < count {
                    if self.next_binder(&telescope)?.mark != Some(Class::Ghost) {
                        erased = false;
                        break;
                    }
                    self.bind(&mut telescope)?;
                }
                if erased {
                    let value = self.parameter(&telescope)?;
                    if self.record_by_constructor(value, None)?.is_some() {
                        return Ok(Some(value));
                    }
                }
            }
        }
        Ok(self.record_by_constructor(of, None)?.map(|_| of))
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
        of: Value<R::Unknown>,
        field: u32,
        given: &[Value<R::Unknown>],
    ) -> Rule<'s, Vec<Value<R::Unknown>>, R> {
        let Some(fresh) = self.frame(of)? else {
            return Err(Wrong::NotARecord.into());
        };
        let position = fresh.parameters + field as usize;
        if position >= fresh.binders.len() {
            return Err(Wrong::FieldCount.into());
        }
        let mentioned = self.mentioned_before(&fresh, position)?;
        // A value of the frame: the values given at the binders the field
        // mentions, new variables elsewhere.
        let mut values: Vec<Value<R::Unknown>> =
            fresh.binders.iter().map(|binder| binder.local).collect();
        for (&before, &value) in mentioned.iter().zip(given) {
            values[before] = value;
        }
        values.truncate(position);
        let Some(frame) = self.frame_from(of, None, &values)? else {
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
    pub fn field_cell(
        &mut self,
        of: Value<R::Unknown>,
        field: u32,
    ) -> Rule<'s, FieldCell<R::Unknown>, R> {
        let Some(frame) = self.frame(of)? else {
            return Err(Wrong::NotARecord.into());
        };
        let position = frame.parameters + field as usize;
        let Some(&binder) = frame.binders.get(position) else {
            return Err(Wrong::FieldCount.into());
        };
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
    pub fn pointed(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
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
    pub(crate) fn frame(
        &mut self,
        of: Value<R::Unknown>,
    ) -> Rule<'s, Option<Frame<R::Unknown>>, R> {
        self.frame_at(of, None)
    }

    /// The frame of a cell type, each binder given the field of `value`,
    /// a value of the type, or where there is none a new variable.
    pub(crate) fn frame_at(
        &mut self,
        of: Value<R::Unknown>,
        value: Option<Value<R::Unknown>>,
    ) -> Rule<'s, Option<Frame<R::Unknown>>, R> {
        self.frame_from(of, value, &[])
    }

    /// The frame of a cell type, each binder given the field of `value`,
    /// or else the value at its place in `each`, or else a new variable.
    fn frame_from(
        &mut self,
        of: Value<R::Unknown>,
        value: Option<Value<R::Unknown>>,
        each: &[Value<R::Unknown>],
    ) -> Rule<'s, Option<Frame<R::Unknown>>, R> {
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
        let frame = self.frame_of_record(of, value, each)?;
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
    fn frame_of_record(
        &mut self,
        of: Value<R::Unknown>,
        value: Option<Value<R::Unknown>>,
        each: &[Value<R::Unknown>],
    ) -> Rule<'s, Option<Frame<R::Unknown>>, R> {
        let mut binders = Vec::new();
        let mut record_type = of;
        let mut record_value = value;
        if let Value::TupleType(closure) = self.weak_head(of)? {
            let mut telescope = self.telescope_of(closure)?;
            let count = telescope.count();
            let mut erased = count >= 2;
            while erased && telescope.given() + 1 < count {
                let mark = self.next_binder(&telescope)?.mark;
                if mark != Some(Class::Ghost) {
                    erased = false;
                    break;
                }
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
            if erased {
                let inner = self.parameter(&telescope)?;
                if self.record_by_constructor(inner, None)?.is_some() {
                    record_type = inner;
                    record_value = match value {
                        Some(value) => Some(self.state.project(&self.run, value, count - 1)?),
                        None => None,
                    };
                } else {
                    binders.clear();
                }
            } else {
                binders.clear();
            }
        }
        let parameters = binders.len();
        let Some((record, _)) = self.record_by_constructor(record_type, record_value)? else {
            return Ok(None);
        };
        let Some(mut telescope) = record.telescope else {
            return Ok(Some(Frame {
                parameters,
                binders,
            }));
        };
        let first = telescope.given();
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            let local = match (record_value, each.get(binders.len())) {
                (Some(record), _) => {
                    let field = telescope.given() - first;
                    let projected = self.state.project(&self.run, record, field)?;
                    self.give(&mut telescope, projected)?;
                    projected
                }
                (None, Some(&given)) => {
                    self.give(&mut telescope, given)?;
                    given
                }
                (None, None) => self.bind(&mut telescope)?,
            };
            binders.push(FrameBinder { type_, mark, local });
        }
        Ok(Some(Frame {
            parameters,
            binders,
        }))
    }

    /// `R` of a cell type that is `Unaligned(R)`, a packed cell; none for
    /// any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn unaligned_of(
        &mut self,
        of: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        Ok(self.packed(of)?.map(|(_, inner)| inner))
    }

    /// The former `Unaligned` and the type of a cell type that is
    /// `Unaligned(R)`, a packed cell; none for any other type.
    fn packed(&mut self, of: Value<R::Unknown>) -> Result<Option<Packed<R::Unknown>>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(of)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        let Some(Known::Former {
            table: Some(luminus_terms::Table::Unaligned),
            ..
        }) = self.known_name(node.global())
        else {
            return Ok(None);
        };
        let Some(given) = node.arguments.filter(|given| given.count == 1) else {
            return Ok(None);
        };
        let inner = self
            .state
            .region
            .value(given.start)
            .ok_or(Wrong::Malformed)?;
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
        of: Value<R::Unknown>,
        packs: bool,
        type_: Value<R::Unknown>,
        item: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        match self.packed(of)? {
            Some((former, _)) => self.packing(former, packs, type_, item),
            None => Ok(None),
        }
    }

    /// `pack(T, item)` (`packs`) or `unpack(T, item)` of the former of
    /// `former`, as a value: through the member the block states it read
    /// (`Run::packing`), checked to be stated so. None where it states
    /// none. O(1) beside evaluating the mention.
    pub(crate) fn packing(
        &mut self,
        former: RigidNode,
        packs: bool,
        type_: Value<R::Unknown>,
        item: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let global = former.global();
        let Some(of) = self.state.block_of(global) else {
            return Ok(None);
        };
        let Some(mention) = self.run.packing(of, global.member, packs) else {
            return Ok(None);
        };
        let read = self.evaluate(mention, crate::rules::value::Environment::EMPTY)?;
        let Value::Rigid(rigid) = read else {
            return Err(Wrong::NoRule);
        };
        let read_global = self.state.region.rigids[rigid.0].global();
        match self.known_name(read_global) {
            Some(Known::Packing {
                packs: stated,
                unaligned,
            }) if stated == packs => {
                let named = self.companion(read_global, unaligned)?;
                if !self.state.same_global(named, global) {
                    return Err(Wrong::NoRule);
                }
            }
            _ => return Err(Wrong::NoRule),
        }
        let run = self.state.run_of(&[type_, item]);
        Ok(Some(self.state.eliminate_value(
            &self.run,
            read,
            crate::rules::value::Elimination::Apply(run),
        )?))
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
        frame: Frame<R::Unknown>,
        valued: bool,
    ) -> Rule<'s, Option<Frame<R::Unknown>>, R> {
        if frame.parameters != 0 {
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
            let given = self.state.run_of(&[binder.type_]);
            let type_ = self.state.region.rigid(RigidNode {
                mention: former.mention,
                arguments: Some(given),
            });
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
        }))
    }

    /// Gives the next binder of a telescope the field of a value at its
    /// place, or a new variable where there is no value.
    fn give_field(
        &mut self,
        telescope: &mut crate::rules::typing::Telescope,
        value: Option<Value<R::Unknown>>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        match value {
            Some(value) => {
                let projected = self.state.project(&self.run, value, telescope.given())?;
                self.give(telescope, projected)?;
                Ok(projected)
            }
            None => self.bind(telescope),
        }
    }

    /// What a binder of a frame mentions among those before it, directly
    /// or through one it mentions, in the order of the frame.
    pub(crate) fn mentioned_before(
        &mut self,
        frame: &Frame<R::Unknown>,
        position: usize,
    ) -> Result<Vec<usize>, Wrong> {
        let mut whole: Vec<Vec<usize>> = Vec::with_capacity(position + 1);
        for at in 0..=position {
            let mut named = Vec::new();
            for before in 0..at {
                let Value::Local(local) = frame.binders[before].local else {
                    return Err(Wrong::Malformed);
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
    fn has_cell(&mut self, binder: FrameBinder<R::Unknown>) -> Rule<'s, bool, R> {
        if matches!(binder.mark, Some(Class::Ghost | Class::Tracked)) {
            return Ok(false);
        }
        let class = self.class_of(binder.type_)?;
        Ok(class.in_program == crate::rules::class::Answer::Yes)
    }

    /// Checks that `cell` is the cell type of the field `field` of the
    /// record of the frame of `of`.
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, `NoCell` where the field is erased or
    /// `tracked`, and `CellType` where `cell` is another type.
    pub(crate) fn cell_stands(
        &mut self,
        of: Value<R::Unknown>,
        field: u32,
        cell: Value<R::Unknown>,
    ) -> Rule<'s, (), R> {
        let Some(frame) = self.frame(of)? else {
            let weak = self.weak_head(of)?;
            return Err(self.refuse(weak, Wrong::NotARecord));
        };
        let position = frame.parameters + field as usize;
        let Some(&binder) = frame.binders.get(position) else {
            return Err(Wrong::FieldCount.into());
        };
        if !self.has_cell(binder)? {
            return Err(Wrong::NoCell.into());
        }
        let mentioned = self.mentioned_before(&frame, position)?;
        if mentioned.is_empty() {
            return self.fits(binder.type_, cell);
        }
        let Value::TupleType(closure) = self.weak_head(cell)? else {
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
            self.fits(named.type_, stated)?;
            self.give(&mut telescope, named.local)?;
        }
        if self.next_binder(&telescope)?.mark != binder.mark {
            return Err(Wrong::CellType.into());
        }
        let stated = self.parameter(&telescope)?;
        self.fits(binder.type_, stated)
    }

    /// The rule of the address of a field: `at` is an address of a cell
    /// type whose frame has the field, in the program, and the address is
    /// of the type `type_` states, which is `Pointer` of the cell of the
    /// field (`cell_stands`). Its value is the address eliminated by the
    /// field (`Elimination::Address`). O(the frame up to the field).
    ///
    /// # Errors
    ///
    /// `Mismatch` where `at` or the type stated is no `Pointer`, and what
    /// `cell_stands` refuses.
    pub fn field_address<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        at: Typed<R::Unknown>,
        field: u32,
        type_: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.take(&at).map_err(Refusal::from)?;
        let Some(of) = self.pointed(at.type_()).map_err(refusal)? else {
            return Err(Refusal::from(Wrong::Mismatch).into());
        };
        self.enter_erased();
        let stated = (|| {
            let type_ = type_(self)?;
            self.take(&type_).map_err(Refusal::from)?;
            self.is_sort(type_.type_())?;
            Ok::<_, E>(type_)
        })();
        self.leave();
        let type_ = stated?;
        let pointer = self.value(&type_).map_err(refusal)?;
        let Some(cell) = self.pointed(pointer).map_err(refusal)? else {
            return Err(Refusal::from(Wrong::Mismatch).into());
        };
        self.cell_stands(of, field, cell)?;
        let parts = [&at, &type_].map(|part| self.here(part));
        Ok(self.typed(node, pointer, None, |builder| {
            builder.field(parts[0], parts[1], field)
        }))
    }
}

/// What the cut of an access to a record gives for one of its fields,
/// in order of declaration (`language/memory.md`, The cut).
#[derive(Clone, Copy, Debug)]
pub enum Piece<U> {
    /// The access to the cell of a field: its number, its cell, and its
    /// value in the content cut, packed with what it mentions where it
    /// mentions any, none where the cell is empty.
    Cell {
        field: u32,
        cell: FieldCell<U>,
        value: Option<Value<U>>,
    },
    /// A `tracked` field out of the content: its number, its type at the
    /// fields of the content, its value there, whether every value of
    /// its type is one (`TypeClass::single`), so that the shell needs not
    /// name it, and, where the access is below the whole, the place of
    /// the part in its type, which comes out scaled by the part of the
    /// access, `part_product(outer, inner)`.
    Token {
        field: u32,
        type_: Value<U>,
        value: Value<U>,
        single: bool,
        scaled: Option<u32>,
    },
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The cell type, the address, the content and the part of an
    /// access; none for any other type.
    pub fn access_parts(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<Option<[Value<R::Unknown>; 4]>, Wrong> {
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
    /// `taken` and `kept`; none for any other type.
    pub fn shell_parts(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<Option<[Value<R::Unknown>; 6]>, Wrong> {
        Ok(match self.known_applied(type_)? {
            Some((
                Known::Former {
                    memory: Some(Memory::Shell),
                    ..
                },
                given,
            )) if given.len() == 6 => {
                Some([given[0], given[1], given[2], given[3], given[4], given[5]])
            }
            _ => None,
        })
    }

    /// What a content is: `.Uninitialized` as none, `.Initialized(v)` as
    /// `v`; nothing where it is no constructor.
    pub fn content_value(
        &mut self,
        content: Value<R::Unknown>,
    ) -> Result<Option<Option<Value<R::Unknown>>>, Wrong> {
        Ok(match self.constructor_arguments(content)? {
            Some((0, _)) => Some(None),
            Some((1, fields)) => fields.last().copied().map(Some),
            _ => None,
        })
    }

    /// The number of the constructor a value is of, and its arguments,
    /// parameters first; none where it is no constructor.
    fn constructor_arguments(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Option<Constructed<R::Unknown>>, Wrong> {
        let value = self.weak_head(value)?;
        let Some((rigid, number)) = self.state.constructor_of(&self.run, value)? else {
            return Ok(None);
        };
        let mut fields = Vec::new();
        if let Some(arguments) = rigid.arguments {
            for at in 0..arguments.count {
                fields.push(
                    self.state
                        .region
                        .value(arguments.start + at)
                        .ok_or(Wrong::Malformed)?,
                );
            }
        }
        Ok(Some((number, fields)))
    }

    /// Whether a part of an access is the whole: the default the former
    /// of the access gives its part.
    pub fn is_whole(
        &mut self,
        access: Value<R::Unknown>,
        part: Value<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        let Value::Rigid(rigid) = self.weak_head(access)? else {
            return Ok(false);
        };
        let rigid = self.state.region.rigids[rigid.0];
        let Some(arguments) = rigid.arguments else {
            return Ok(false);
        };
        let declared = self.state.type_by_rule(&self.run, rigid.global())?;
        let mut telescope = self.telescope(declared)?;
        for at in 0..3 {
            let given = self
                .state
                .region
                .value(arguments.start + at)
                .ok_or(Wrong::Malformed)?;
            self.give(&mut telescope, given)?;
        }
        let crate::rules::shape::DefaultShape::Given(whole) = self.default_of(&telescope)? else {
            return Ok(false);
        };
        Ok(self.converts_as_it_stands(part, whole)?)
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
        of: Value<R::Unknown>,
        content: Value<R::Unknown>,
        whole: bool,
    ) -> Rule<'s, Vec<Piece<R::Unknown>>, R> {
        let Some(value) = self.content_value(content)? else {
            return Err(Wrong::Cut.into());
        };
        let (Some(fresh), Some(frame)) = (self.frame(of)?, self.frame_at(of, value)?) else {
            let weak = self.weak_head(of)?;
            return Err(self.refuse(weak, Wrong::NotARecord));
        };
        let mut pieces = Vec::new();
        for position in frame.parameters..frame.binders.len() {
            let binder = frame.binders[position];
            let field = (position - frame.parameters) as u32;
            if self.has_cell(binder)? {
                let mentioned = self.mentioned_before(&fresh, position)?;
                let (cell, packed) = if mentioned.is_empty() {
                    (FieldCell::Type(binder.type_), binder.local)
                } else {
                    let given = self.state.region.reserve(mentioned.len() + 1);
                    for (at, &before) in mentioned.iter().enumerate() {
                        self.state
                            .region
                            .give(given.start + at as u32, frame.binders[before].local);
                    }
                    self.state
                        .region
                        .give(given.start + mentioned.len() as u32, binder.local);
                    (FieldCell::Mentions, self.state.region.tuple(given))
                };
                pieces.push(Piece::Cell {
                    field,
                    cell,
                    value: value.map(|_| packed),
                });
                continue;
            }
            let class = self.class_of(binder.type_)?;
            let tracked = binder.mark == Some(Class::Tracked)
                || (class.in_program == crate::rules::class::Answer::No
                    && class.used_once == crate::rules::class::Answer::Yes);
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
                single: class.single(),
                scaled,
            });
        }
        Ok(pieces)
    }

    /// Checks that a type stated for a piece of a cut, or found of a part
    /// a mend takes, is the piece: of a cell, the access to the cell of
    /// its field at the address, of the cell type, holding its value and
    /// of the part; of a token, its type.
    fn piece_stands(
        &mut self,
        stated: Value<R::Unknown>,
        piece: Piece<R::Unknown>,
        [of, at, part]: [Value<R::Unknown>; 3],
    ) -> Rule<'s, (), R> {
        match piece {
            Piece::Cell { field, cell, value } => {
                let Some([cell_type, address, content, held]) = self.access_parts(stated)? else {
                    return Err(Wrong::Cut.into());
                };
                match cell {
                    FieldCell::Type(cell) => self.fits(cell, cell_type)?,
                    FieldCell::Mentions => self.cell_stands(of, field, cell_type)?,
                    FieldCell::None => return Err(Wrong::Cut.into()),
                }
                let Some((of, number)) = self.address_of_field(address)? else {
                    return Err(Wrong::Cut.into());
                };
                if number != field {
                    return Err(Wrong::Cut.into());
                }
                self.fits(of, at)?;
                self.fits(part, held)?;
                match (self.content_value(content)?, value) {
                    (Some(None), None) => Ok(()),
                    (Some(Some(stated)), Some(value)) => self.fits(value, stated),
                    _ => Err(Wrong::Cut.into()),
                }
            }
            Piece::Token {
                type_,
                scaled: None,
                ..
            } => self.fits(type_, stated),
            Piece::Token {
                type_,
                scaled: Some(position),
                ..
            } => {
                let (Value::Rigid(own), Value::Rigid(given)) =
                    (self.weak_head(type_)?, self.weak_head(stated)?)
                else {
                    return Err(Wrong::Cut.into());
                };
                let (own, given) = (
                    self.state.region.rigids[own.0],
                    self.state.region.rigids[given.0],
                );
                let (Some(own_arguments), Some(given_arguments)) = (own.arguments, given.arguments)
                else {
                    return Err(Wrong::Cut.into());
                };
                if !self.state.same_global(own.global(), given.global())
                    || own_arguments.count != given_arguments.count
                {
                    return Err(Wrong::Cut.into());
                }
                for at in 0..own_arguments.count {
                    let mine = self
                        .state
                        .region
                        .value(own_arguments.start + at)
                        .ok_or(Wrong::Malformed)?;
                    let theirs = self
                        .state
                        .region
                        .value(given_arguments.start + at)
                        .ok_or(Wrong::Malformed)?;
                    if at == position {
                        if !self.is_part_product(theirs, part, mine)? {
                            return Err(Wrong::Cut.into());
                        }
                    } else {
                        self.fits(mine, theirs)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// The place of the part among the arguments of a token type: the
    /// first binder of its former of type `Part`; none where it has
    /// none.
    pub fn part_position(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Option<u32>, R> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let rigid = self.state.region.rigids[rigid.0];
        let Some(arguments) = rigid.arguments else {
            return Ok(None);
        };
        let declared = self.state.type_by_rule(&self.run, rigid.global())?;
        let mut telescope = self.telescope(declared)?;
        for at in 0..arguments.count {
            if telescope.given() >= telescope.count() {
                break;
            }
            let binder = self.parameter(&telescope)?;
            if self.known_head(binder)? == Some(Known::Part) {
                return Ok(Some(at));
            }
            let given = self
                .state
                .region
                .value(arguments.start + at)
                .ok_or(Wrong::Malformed)?;
            self.give(&mut telescope, given)?;
        }
        Ok(None)
    }

    /// Whether a value is the product of two parts as written, a call of
    /// the member stated to be the product of `Part`, at `outer` and
    /// `inner`.
    fn is_part_product(
        &mut self,
        value: Value<R::Unknown>,
        outer: Value<R::Unknown>,
        inner: Value<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        let Value::Neutral(neutral) = self.force(value)? else {
            return Ok(false);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (
            crate::rules::value::Head::Definition(mention),
            Some(crate::rules::value::Elimination::Apply(arguments)),
        ) = (node.head, node.elimination)
        else {
            return Ok(false);
        };
        if !matches!(
            self.known_name(mention.global()),
            Some(Known::FractionFunction {
                function: luminus_terms::FractionFunction::Product,
                ..
            })
        ) || arguments.count != 2
        {
            return Ok(false);
        }
        let first = self
            .state
            .region
            .value(arguments.start)
            .ok_or(Wrong::Malformed)?;
        let second = self
            .state
            .region
            .value(arguments.start + 1)
            .ok_or(Wrong::Malformed)?;
        Ok(self.converts_as_it_stands(first, outer)?
            && self.converts_as_it_stands(second, inner)?)
    }

    /// The address a field address is of, and the number of its field;
    /// none for any other value.
    pub fn address_of_field(
        &mut self,
        address: Value<R::Unknown>,
    ) -> Result<Option<FieldOf<R::Unknown>>, Wrong> {
        let Value::Neutral(neutral) = self.read_through(address)? else {
            return Ok(None);
        };
        let node = self.state.region.neutrals[neutral.0];
        let Some(crate::rules::value::Elimination::Address(_, field)) = node.elimination else {
            return Ok(None);
        };
        Ok(node.eliminated().map(|of| (of, field)))
    }

    /// Checks that a type stated for the shell of a cut is the shell of
    /// the access: at its cell type, address, content and part, naming in
    /// `taken`, in order, each token out that is not single, and keeping
    /// no constructor.
    fn shell_stands(
        &mut self,
        stated: Value<R::Unknown>,
        access: [Value<R::Unknown>; 4],
        named: &[Named<R::Unknown>],
    ) -> Rule<'s, (), R> {
        let Some([cell, at, content, part, taken, kept]) = self.shell_parts(stated)? else {
            return Err(Wrong::Cut.into());
        };
        let [of, address, held, whole] = access;
        self.fits(of, cell)?;
        self.fits(address, at)?;
        self.fits(held, content)?;
        self.fits(whole, part)?;
        if !matches!(self.constructor_arguments(kept)?, Some((0, _))) {
            return Err(Wrong::Cut.into());
        }
        let items = self.named_pieces(taken)?.ok_or(Wrong::Cut)?;
        if items.len() != named.len() {
            return Err(Wrong::Cut.into());
        }
        for (&(type_, token), &(stated_type, stated_token)) in named.iter().zip(&items) {
            self.fits(type_, stated_type)?;
            self.fits(token, stated_token)?;
        }
        Ok(())
    }

    /// The tokens a list of `Piece` names, each its type and the token;
    /// none where the list is not written out.
    pub fn named_pieces(
        &mut self,
        list: Value<R::Unknown>,
    ) -> Result<Option<Vec<Named<R::Unknown>>>, Wrong> {
        let mut items = Vec::new();
        let mut at = list;
        loop {
            match self.constructor_arguments(at)? {
                Some((0, _)) => return Ok(Some(items)),
                Some((1, fields)) if fields.len() >= 2 => {
                    let (item, rest) = (fields[fields.len() - 2], fields[fields.len() - 1]);
                    let Some((0, piece)) = self.constructor_arguments(item)? else {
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
    /// `Content` gives, in a tuple of the type `pieces` states, the
    /// access to the cell of each field in the program, the `tracked`
    /// fields of its content, and the shell, which names each such token
    /// that is not single (`cut_pieces`). It takes the access and gives
    /// new values. O(the fields).
    ///
    /// # Errors
    ///
    /// `Mismatch` where the part is no access; `Cut` where the pieces
    /// stated are not those; and what `cut_pieces` refuses.
    pub fn cut<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        pieces: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        access: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.enter_erased();
        let stated = (|| {
            let pieces = pieces(self)?;
            self.take(&pieces).map_err(Refusal::from)?;
            self.is_sort(pieces.type_())?;
            Ok::<_, E>(pieces)
        })();
        self.leave();
        let pieces = stated?;
        let stated = self.value(&pieces).map_err(refusal)?;
        // The access is given as to a binder of its type, a token.
        let access = self.token_given(stated, access)?;
        let access_type = access.type_();
        let Some(parts) = self.access_parts(access_type).map_err(refusal)? else {
            return Err(Refusal::from(Wrong::Mismatch).into());
        };
        let [of, at, content, part] = parts;
        let whole = self.is_whole(access_type, part)?;
        let derived = self.cut_pieces(of, content, whole)?;
        let Value::TupleType(closure) = self.weak_head(stated).map_err(refusal)? else {
            return Err(Refusal::from(Wrong::Cut).into());
        };
        let mut telescope = self.telescope_of(closure).map_err(refusal)?;
        if telescope.count() as usize != derived.len() + 1 {
            return Err(Refusal::from(Wrong::Cut).into());
        }
        let mut named = Vec::new();
        for piece in derived {
            let binder = self.parameter(&telescope).map_err(refusal)?;
            self.piece_stands(binder, piece, [of, at, part])?;
            let local = self.bind(&mut telescope).map_err(refusal)?;
            if let Piece::Token {
                type_,
                single: false,
                ..
            } = piece
            {
                named.push((type_, local));
            }
        }
        let shell = self.parameter(&telescope).map_err(refusal)?;
        self.shell_stands(shell, parts, &named)?;
        self.called(
            luminus_terms::Kind::Runs,
            crate::rules::action::Verdict::NoTerm,
            &[],
            false,
        );
        let parts = [&access, &pieces].map(|part| self.here(part));
        Ok(self.typed(node, stated, None, |builder| {
            builder.cut(parts[0], parts[1])
        }))
    }

    /// A token a move takes, walked where a binder of a token type holds
    /// it, as an argument of a `tracked function` is: `holder` is a type
    /// of the class it is held at.
    fn token_given<E: From<Refusal<R::Unknown>>>(
        &mut self,
        holder: Value<R::Unknown>,
        walk: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E>,
    ) -> Result<Typed<R::Unknown>, E> {
        self.enter_held(holder, None, crate::rules::count::Given::Binder)
            .map_err(refusal)?;
        let given = (|| {
            let given = walk(self)?;
            self.take(&given).map_err(Refusal::from)?;
            Ok::<_, E>(given)
        })();
        self.leave();
        given
    }

    /// The rule of a mend: the shell of a cut and a piece for each field
    /// the cut gives give the access of the type `type_` states, at the
    /// shell's cell type, address and part. Where the content stated is
    /// the shell's, each piece is what the cut of that content gives, a
    /// token not single the one the shell names; otherwise the part is
    /// the whole and each piece is what the cut of the content stated
    /// gives, a token the field of that content, or the one the shell
    /// names where that field is the shell's. It takes the shell and the
    /// pieces and gives a new value. O(the fields).
    ///
    /// # Errors
    ///
    /// `Mismatch` where the type stated is no access or the shell no
    /// shell; `Mend` where the pieces are not those, or the content
    /// changes below the whole.
    pub fn mend<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        type_: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        shell: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        count: usize,
        mut piece: impl FnMut(&mut Self, usize) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.enter_erased();
        let stated = (|| {
            let type_ = type_(self)?;
            self.take(&type_).map_err(Refusal::from)?;
            self.is_sort(type_.type_())?;
            Ok::<_, E>(type_)
        })();
        self.leave();
        let type_ = stated?;
        let access = self.value(&type_).map_err(refusal)?;
        let Some([of, at, content, part]) = self.access_parts(access).map_err(refusal)? else {
            return Err(Refusal::from(Wrong::Mismatch).into());
        };
        let shell = self.token_given(access, shell)?;
        let Some([cell, address, held, shell_part, taken, kept]) =
            self.shell_parts(shell.type_()).map_err(refusal)?
        else {
            return Err(Refusal::from(Wrong::Mismatch).into());
        };
        self.fits(cell, of)?;
        self.fits(address, at)?;
        self.fits(shell_part, part)?;
        if !matches!(
            self.constructor_arguments(kept).map_err(refusal)?,
            Some((0, _))
        ) {
            return Err(Refusal::from(Wrong::Mend).into());
        }
        let whole = self.is_whole(access, part)?;
        let same = self.converts_as_it_stands(content, held).map_err(refusal)?;
        if !same && !whole {
            return Err(Refusal::from(Wrong::Mend).into());
        }
        let derived = self.cut_pieces(of, content, whole)?;
        if derived.len() != count {
            return Err(Refusal::from(Wrong::Mend).into());
        }
        // The tokens the shell names, against the fields of its content.
        let named = self
            .named_pieces(taken)
            .map_err(refusal)?
            .ok_or(Refusal::from(Wrong::Mend))?;
        let before = match self.content_value(held).map_err(refusal)? {
            Some(Some(_)) => self.cut_pieces(of, held, whole)?,
            _ => Vec::new(),
        };
        let mut old_tokens = before.iter().filter_map(|old| match *old {
            Piece::Token {
                field,
                value,
                single: false,
                ..
            } => Some((field, value)),
            _ => None,
        });
        let mut names = named.iter().map(|&(_, token)| token);
        let mut known: Vec<(u32, Named<R::Unknown>)> = Vec::new();
        for (field, value) in old_tokens.by_ref() {
            let Some(name) = names.next() else {
                return Err(Refusal::from(Wrong::Mend).into());
            };
            known.push((field, (value, name)));
        }
        let mut parts = Vec::with_capacity(count);
        for (position, &expected) in derived.iter().enumerate() {
            let given = self.token_given(access, |check| piece(check, position))?;
            self.piece_stands(given.type_(), expected, [of, at, part])?;
            if let Piece::Token {
                field,
                value,
                single: false,
                ..
            } = expected
            {
                let token = self.value(&given).map_err(refusal)?;
                let mut holds = self.converts_as_it_stands(token, value).map_err(refusal)?;
                if !holds && let Some(&(_, (old, name))) = known.iter().find(|(at, _)| *at == field)
                {
                    holds = self.converts_as_it_stands(value, old).map_err(refusal)?
                        && self.converts_as_it_stands(token, name).map_err(refusal)?;
                }
                if !holds {
                    return Err(Refusal::from(Wrong::Mend).into());
                }
            }
            parts.push(given);
        }
        self.called(
            luminus_terms::Kind::Runs,
            crate::rules::action::Verdict::NoTerm,
            &[],
            false,
        );
        let type_here = self.here(&type_);
        let shell_here = self.here(&shell);
        let written: Vec<luminus_terms::Term> = parts.iter().map(|part| self.here(part)).collect();
        Ok(self.typed(node, access, None, |builder| {
            builder.mend(type_here, shell_here, &written)
        }))
    }
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// The number of the constructor a value is of, and its arguments.
type Constructed<U> = (u32, Vec<Value<U>>);

/// The address a field address is of, and the number of its field.
type FieldOf<U> = (Value<U>, u32);

/// The former `Unaligned` of a packed cell type, and the type it packs.
type Packed<U> = (RigidNode, Value<U>);

/// A token a shell names: its type, and the token.
pub type Named<U> = (Value<U>, Value<U>);

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a list: its type is the `List` at a type, and each
    /// value has that type, standing where the first field of the
    /// constructor that prepends holds it. `item` is given a position
    /// and the type expected there. O(the values), in a loop.
    ///
    /// # Errors
    ///
    /// `ListUnexpected` where the type is no `List`, the unknown it
    /// waits on, and what `item` refuses.
    pub fn list<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        count: usize,
        mut item: impl FnMut(&mut Self, usize, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let type_ = expected.type_();
        let head = self.weak_head(type_).map_err(refusal)?;
        if let Some(unknown) = self.state.flexible(head) {
            return Err(Refusal::Stuck(unknown).into());
        }
        let rigid = match head {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0],
            other => return Err(self.refuse(other, Wrong::ListUnexpected).into()),
        };
        let (Some(Known::List), Some(parameters)) =
            (self.known_name(rigid.global()), rigid.arguments)
        else {
            return Err(self.refuse(head, Wrong::ListUnexpected).into());
        };
        let prepend = self
            .state
            .constructor_mention(&self.run, rigid.mention, 1)
            .ok_or(Wrong::Malformed)
            .map_err(refusal)?;
        let declared = self
            .state
            .declared_type(&self.run, prepend)
            .map_err(refusal)?;
        let mut telescope = self.telescope(declared)?;
        let of = self
            .state
            .region
            .value(parameters.start)
            .ok_or(Wrong::Malformed)
            .map_err(refusal)?;
        self.give(&mut telescope, of).map_err(refusal)?;
        let mark = self.next_binder(&telescope).map_err(refusal)?.mark;
        let of_item = self.parameter(&telescope).map_err(refusal)?;
        let mut items = Vec::with_capacity(count);
        for position in 0..count {
            self.enter_held(of_item, mark, Given::Built)
                .map_err(refusal)?;
            self.given_starts(true);
            let raised = self.raised();
            let asked = self.expected(of_item);
            let part = item(self, position, asked)?;
            self.part_at::<E>(&part, asked)?;
            self.argument_ends(raised).map_err(refusal)?;
            if mark == Some(Class::Linear) {
                self.oblige(Obligation::InProgram { type_: of_item })
                    .map_err(refusal)?;
            }
            items.push(part);
        }
        let sort = Value::sort(None);
        let stated = self
            .stated(node, head, sort, |form| match form {
                Form::List { type_, .. } => Some(type_),
                _ => None,
            })
            .map_err(E::from)?;
        let items: Vec<Term> = items.iter().map(|part| self.here(part)).collect();
        Ok(self.typed(node, type_, None, |builder| builder.list(stated, &items)))
    }

    /// The rule of an array where code runs (`language/memory.md`,
    /// Arrays): its type is `Array(T, n)`, `n` the number of its items
    /// or, where one item is `repeated`, a closed number written out; the
    /// type of its cells, `cells`, is the `List` of `Content(T)` the
    /// array fits; each item is a `T`, held as a field of the array is,
    /// and a repeated one at class `free`, since it is taken `n` times.
    /// O(the items), in a loop.
    ///
    /// # Errors
    ///
    /// `ListUnexpected` where the type is no array, `Mismatch` where the
    /// count or the cells differ, the unknown it waits on, and what
    /// `item` refuses.
    pub fn array<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        cells: Value<R::Unknown>,
        count: usize,
        repeated: bool,
        mut item: impl FnMut(&mut Self, usize, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let type_ = expected.type_();
        let head = self.weak_head(type_).map_err(refusal)?;
        if let Some(unknown) = self.state.flexible(head) {
            return Err(Refusal::Stuck(unknown).into());
        }
        let Some((
            Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            },
            arguments,
        )) = self.known_applied(head).map_err(refusal)?
        else {
            return Err(self.refuse(head, Wrong::ListUnexpected).into());
        };
        let [held, length] = arguments[..] else {
            return Err(Refusal::from(Wrong::Malformed).into());
        };
        if repeated && count != 1 {
            return Err(Refusal::from(Wrong::Malformed).into());
        }
        let closed = self.natural_form(length).map_err(refusal)?;
        let stated_count = luminus_structures::natural::from_word(count as u64);
        if closed.rest.is_some() || (!repeated && closed.closed != stated_count) {
            return Err(Refusal::from(Wrong::Mismatch).into());
        }
        self.fits(head, cells).map_err(E::from)?;
        let mark = repeated.then_some(Class::Free);
        let mut items = Vec::with_capacity(count);
        for position in 0..count {
            self.enter_held(held, mark, Given::Built).map_err(refusal)?;
            self.given_starts(true);
            let raised = self.raised();
            let asked = self.expected(held);
            let part = item(self, position, asked)?;
            self.part_at::<E>(&part, asked)?;
            self.argument_ends(raised).map_err(refusal)?;
            items.push(part);
        }
        let sort = Value::sort(None);
        let type_term = self
            .stated(node, head, sort, |form| match form {
                Form::Array { type_, .. } => Some(type_),
                _ => None,
            })
            .map_err(E::from)?;
        // A repeated item is taken as many times as a closed number
        // written out says, which evaluation reads off the term.
        if repeated
            && !matches!(
                self.run.root().form(type_term),
                Form::Application { arguments, .. }
                    if arguments.iter().nth(1).is_some_and(|count| matches!(self.run.root().form(count), Form::Number { .. }))
            )
        {
            return Err(Refusal::from(Wrong::Mismatch).into());
        }
        let cells_term = self
            .stated(node, cells, sort, |form| match form {
                Form::Array { cells, .. } => Some(cells),
                _ => None,
            })
            .map_err(E::from)?;
        let items: Vec<Term> = items.iter().map(|part| self.here(part)).collect();
        Ok(self.typed(node, head, None, |builder| {
            builder.array(type_term, cells_term, &items, repeated)
        }))
    }

    /// The rule of a list of cells seen as an array (`language/memory.md`,
    /// The length of a content): `type_` answers the array type,
    /// `Array(T, n)`; `statement` the mention of a member stated
    /// `array_length`; `cells` the list, where the array stands, whose
    /// type the array type fits; and `length` is given the type
    /// `statement` gives at `T`, `n` and the list, where nothing is
    /// counted. The value is the list's. O(1) beside the parts.
    ///
    /// # Errors
    ///
    /// `NotAType`, `KnownShape` where the statement is no `array_length`,
    /// `Mismatch` where the cells or the proof are of another type, and
    /// what the parts refuse.
    pub fn sized<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        type_: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        statement: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        cells: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        length: impl FnOnce(&mut Self, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.enter_erased();
        let stated = (|| {
            let type_ = type_(self)?;
            self.take(&type_).map_err(Refusal::from)?;
            self.is_sort(type_.type_())?;
            let statement = statement(self)?;
            self.take(&statement).map_err(Refusal::from)?;
            Ok::<_, E>((type_, statement))
        })();
        self.leave();
        let (type_, statement) = stated?;
        let array = self.value(&type_).map_err(refusal)?;
        let Some((
            Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            },
            arguments,
        )) = self.known_applied(array).map_err(refusal)?
        else {
            return Err(Refusal::from(Wrong::Mismatch).into());
        };
        let [held, count] = arguments[..] else {
            return Err(Refusal::from(Wrong::Malformed).into());
        };
        let known = self.value(&statement).map_err(refusal)?;
        let Value::Rigid(rigid) = self.weak_head(known).map_err(refusal)? else {
            return Err(Refusal::from(Wrong::KnownShape).into());
        };
        let rigid = self.state.region.rigids[rigid.0];
        if rigid.arguments.is_some() || self.known_name(rigid.global()) != Some(Known::ArrayLength)
        {
            return Err(Refusal::from(Wrong::KnownShape).into());
        }
        let cells = cells(self)?;
        self.take(&cells).map_err(Refusal::from)?;
        self.fits(array, cells.type_()).map_err(E::from)?;
        let list = self.value(&cells).map_err(refusal)?;
        let mut telescope = self.telescope(statement.type_())?;
        for given in [held, count, list] {
            self.give(&mut telescope, given).map_err(refusal)?;
        }
        let proved = self.result(&telescope).map_err(refusal)?;
        self.enter_erased();
        let asked = self.expected(proved);
        let proof = length(self, asked);
        self.leave();
        let proof = proof?;
        self.part_at::<E>(&proof, asked)?;
        let parts = [&type_, &cells, &proof, &statement].map(|part| self.here(part));
        Ok(self.typed(node, array, None, |builder| {
            builder.sized(parts[0], parts[1], parts[2], parts[3])
        }))
    }
}
