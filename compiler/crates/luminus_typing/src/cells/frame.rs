//! The frame of a cell type (`language/memory.md`, A record in a cell).
//!
//! **The frame.** A cell type is a type whose values have their fields
//! told by their constructor (`types.rs`, `record_by_constructor`): a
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
//! Time: O(the binders of the frame up to the field, each walked for the
//! binders before it its type names).

use crate::kernel::layer::Typing;
use crate::value::{RigidNode, Value};
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::rules_only::AddressesForRules;
use luminus_conversion::rules_only::KnownForRules;
use luminus_conversion::rules_only::TelescopeForRules;
use luminus_terms::ConstructorNumber;
use luminus_terms::{Class, Known};
use luminus_work::layer::HoldsWork;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

/// A binder of the frame of a cell type, given a new variable: its type
/// under the binders before it, its mark, and the variable.
#[derive(Clone, Copy)]
pub(super) struct FrameBinder {
    pub(super) type_: Value,
    pub(super) mark: Option<Class>,
    pub(super) local: Value,
}

/// The frame of a cell type: the parameters a some-type leaves out, then
/// the fields of its record, at the number of its constructor.
pub struct Frame {
    parameters: usize,
    pub(super) binders: Vec<FrameBinder>,
    pub(super) constructor: ConstructorNumber,
}

impl Frame {
    /// The place among the binders of the frame of a field, by its number
    /// among the fields: past the parameters in front of the fields. None
    /// past the last field. O(1).
    pub(super) fn field_position(&self, field: u32) -> Option<usize> {
        let position = self.parameters + field as usize;
        (position < self.binders.len()).then_some(position)
    }

    /// Each field of the frame, by its number among the fields, with its
    /// place among the binders. O(1) for each.
    pub(super) fn fields(&self) -> impl Iterator<Item = (u32, usize)> {
        (self.parameters..self.binders.len())
            .zip(0..)
            .map(|(position, field)| (field, position))
    }

    /// Whether a some-type leaves parameters out in front of the fields.
    fn has_parameters(&self) -> bool {
        self.parameters != 0
    }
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
            && let Some(closure) = self.converting().settled_head(of)?.tuple_type()
        {
            let mut telescope = self.converting().telescope_of(closure)?;
            while telescope.given() + 1 < count {
                self.converting().bind(&mut telescope)?;
            }
            let value = self.converting().parameter(&telescope)?;
            if self
                .converting()
                .record_by_constructor(value, None)?
                .is_some()
            {
                return Ok(Some(value));
            }
        }
        Ok(self
            .converting()
            .record_by_constructor(of, None)?
            .map(|_| of))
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
        let Some(closure) = self.converting().settled_head(of)?.tuple_type() else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        let count = telescope.count();
        if count < 2 {
            return Ok(None);
        }
        while telescope.given() + 1 < count {
            if self.converting().next_binder(&telescope)?.mark != Some(Class::Ghost) {
                return Ok(None);
            }
            self.converting().bind(&mut telescope)?;
        }
        Ok(Some(count))
    }

    /// The frame of a cell type, each binder given a new variable; none
    /// where the type is no record and no some-type of one.
    pub(crate) fn frame(&mut self, of: Value) -> Rule<Option<Frame>> {
        self.frame_at(of, None)
    }

    /// The frame of a cell type at the constructor of that number, each
    /// binder given a new variable; none where the type has no such
    /// constructor.
    pub(super) fn frame_of_constructor(
        &mut self,
        of: Value,
        constructor: ConstructorNumber,
    ) -> Rule<Option<Frame>> {
        self.frame_from(of, None, Some(constructor), &[])
    }

    /// The frame of a cell type, each binder given the field of `value`,
    /// a value of the type, or where there is none a new variable.
    pub(super) fn frame_at(&mut self, of: Value, value: Option<Value>) -> Rule<Option<Frame>> {
        self.frame_from(of, value, None, &[])
    }

    /// The frame of a cell type, at the constructor of `value`, or else
    /// the one named, or else the one its type leaves; each binder given
    /// the field of `value`, or else the value at its place in `each`, or
    /// else a new variable. None where the value and the constructor
    /// named differ.
    pub(super) fn frame_from(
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
                    Some(value) => match self.converting().packing(former, false, inner, value)? {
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
            && let Some(closure) = self.converting().settled_head(of)?.tuple_type()
        {
            let mut telescope = self.converting().telescope_of(closure)?;
            while telescope.given() + 1 < count {
                let mark = self.converting().next_binder(&telescope)?.mark;
                let type_ = self.converting().parameter(&telescope)?;
                let local = match each.get(binders.len()) {
                    Some(&given) if value.is_none() => {
                        self.converting().give(&mut telescope, given)?;
                        given
                    }
                    _ => self.give_field(&mut telescope, value)?,
                };
                binders.push(FrameBinder { type_, mark, local });
            }
            let inner = self.converting().parameter(&telescope)?;
            if self
                .converting()
                .record_by_constructor(inner, None)?
                .is_some()
            {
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
            _ => self
                .converting()
                .record_by_constructor(record_type, record_value)?,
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
            let mark = self.converting().next_binder(&telescope)?.mark;
            let type_ = self.converting().parameter(&telescope)?;
            let local = match (record_value, each.get(binders.len())) {
                (Some(record), _) => {
                    let field = telescope.given() - first;
                    let projected =
                        self.evaluating(|machine, work| machine.project(work, record, field))?;
                    self.converting().give(&mut telescope, projected)?;
                    projected
                }
                (None, Some(&given)) => {
                    self.converting().give(&mut telescope, given)?;
                    given
                }
                (None, None) => self.converting().bind(&mut telescope)?.into(),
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
        let Some(node) = self
            .converting()
            .settled_head(of)?
            .member_applied(self.state().region())
        else {
            return Ok(None);
        };
        let Some(Known::Former {
            table: Some(luminus_terms::Table::Unaligned),
            ..
        }) = self.converting().known_name(node.global())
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
            Some((former, _)) => Ok(self.converting().packing(former, packs, type_, item)?),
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
                true => match self
                    .converting()
                    .packing(former, true, binder.type_, binder.local)?
                {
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
                self.converting().give(telescope, projected)?;
                Ok(projected)
            }
            None => Ok(self.converting().bind(telescope)?.into()),
        }
    }

    /// What a binder of a frame mentions among those before it, directly
    /// or through one it mentions, in the order of the frame.
    // tidy(as_it_stands): a binder of a frame holds the variable the frame made for it, or a value
    // its caller gave or a field of the value it is read at, which names a field before it only
    // where it is a variable
    pub(super) fn mentioned_before(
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
                if self
                    .converting()
                    .names_local(frame.binders[at].type_, local)?
                {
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
}

/// The former `Unaligned` of a packed cell type, and the type it packs.
type Packed = (RigidNode, Value);
