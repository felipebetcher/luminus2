//! A record in a cell (`language/memory.md`, A record in a cell, The
//! cells of the fields): the frame of a cell type, the cell of each
//! field, and the address of a field.
//!
//! **The frame.** A cell type is a record, a tuple type or a `type` of
//! one constructor, or a some-type whose value is one: a tuple type whose
//! binders are all erased but the last, the value, whose type is a
//! record. The parameters a some-type leaves out come first in its frame,
//! then the fields of its value. A field **mentions** a binder of the
//! frame before it that its type names as written, directly or through a
//! field it mentions (`mentions.rs`).
//!
//! **The cell of a field.** A field in the program has a cell; an erased
//! or `tracked` field has none. Its cell type is its type where it
//! mentions nothing, and otherwise the some-type of what it mentions, in
//! the order of the frame, each erased, then the field. A value is a term
//! in an environment, so no rule makes that tuple type: the address of a
//! field states its type, and its rule derives the cell and compares, as
//! a `match` states its motive.
//!
//! Time: O(the binders of the frame up to the field, each walked for the
//! binders before it its type names), per address.

use luminus_terms::{Class, Known, Table};

use crate::rules::check::Check;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Over, Typed};
use crate::rules::typing::refusal;
use crate::rules::value::Value;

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
                    if self.record(value)?.is_some() {
                        return Ok(Some(value));
                    }
                }
            }
        }
        Ok(self.record(of)?.map(|_| of))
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
                    table: Some(Table::Address),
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
        let mut binders = Vec::new();
        let mut record_type = of;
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
                let local = self.bind(&mut telescope)?;
                binders.push(FrameBinder { type_, mark, local });
            }
            if erased {
                let value = self.parameter(&telescope)?;
                if self.record(value)?.is_some() {
                    record_type = value;
                } else {
                    binders.clear();
                }
            } else {
                binders.clear();
            }
        }
        let parameters = binders.len();
        let Some(record) = self.record(record_type)? else {
            return Ok(None);
        };
        let Some(mut telescope) = record.telescope else {
            return Ok(Some(Frame {
                parameters,
                binders,
            }));
        };
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            let local = self.bind(&mut telescope)?;
            binders.push(FrameBinder { type_, mark, local });
        }
        Ok(Some(Frame {
            parameters,
            binders,
        }))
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

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;
