//! The cut by field of a token through its former's instance of
//! `Divisible`, and its mend (`language/tokens.md`, Cutting and mending):
//! a token of a record is the tokens at the addresses of its fields in
//! the program, at its part, with no shell.
//!
//! **What the instance tells.** `Divisible(F)` of `memory.lus` holds a
//! family `F = function (T, at, part) { R(...) }`, and an instance at the
//! former `R` is the assumption that a token of `R` is so cut, written as
//! an `external`, since only `memory.lus` writes the constructor. The rule
//! reads of the family where the cell type, the address and the part
//! stand among the arguments of `R` (`places`), as the role of `Access`
//! names them for an access (`cells.rs`, `access_parts`), and checks that
//! the token is `F` at what stands there: so it reads the type, the
//! address and the part off the token and off each piece, and builds
//! nothing. Each piece is `F` at the cell type of a field, the address of
//! that field (`Check::address_step`) and the part of the whole.
//!
//! **One rule of a field step.** The cut of an access with its shell
//! (`cells.rs`, `cut`, `mend`) and this cut read the one frame of the
//! record (`Check::frame`). They differ by what a piece is: an access
//! holding the field of the content, with the shell that keeps the rest,
//! or the token of the family at the field, with nothing kept, since a
//! token of the family holds no content. A field that mentions another
//! is at its cell, a some-type no rule makes: the piece states it, and
//! the rule derives it and compares (`Check::cell_stands`), as for an
//! access. A record with no field in the program is not cut so, since
//! its mend would make a token from nothing.
//!
//! Time: O(the fields of the record) a cut or a mend, each piece a
//! conversion of the family at its arguments.

use crate::rules::cells::{AddressStep, FieldAt, FieldCell};
use crate::rules::check::Check;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::value::Value;

type Rule<T> = Result<T, Refusal>;

/// What an instance of `Divisible` tells: its family, and the places of
/// the cell type, the address and the part among the arguments of the
/// former the family is of.
#[derive(Clone, Copy)]
pub struct Divided {
    family: Value,
    places: [usize; 3],
}

/// The cell type, the address and the part of a token of the family.
pub type Whole = [Value; 3];

impl Check<'_> {
    /// What an instance of the type `instance` tells, where it is
    /// `Divisible(F)` and `F` is a former at its three binders, each at a
    /// place of its own; `Cut` otherwise. O(the arguments of the former).
    pub(crate) fn divided(&mut self, instance: Value) -> Rule<Divided> {
        let Some(family) = self.divisible_family(instance)? else {
            return Err(Wrong::Cut.into());
        };
        let Some((locals, body)) = self.opened_function(family)? else {
            return Err(Wrong::Cut.into());
        };
        let Value::Rigid(rigid) = self.weak_head(body)? else {
            return Err(Wrong::Cut.into());
        };
        let Some(arguments) = self.state.region.rigids[rigid.0].arguments else {
            return Err(Wrong::Cut.into());
        };
        let [
            Value::Local(type_),
            Value::Local(address),
            Value::Local(part),
        ] = locals[..]
        else {
            return Err(Wrong::Cut.into());
        };
        let mut places = [None; 3];
        for place in 0..arguments.count {
            let argument = self
                .state
                .region
                .value(arguments.start + place)
                .ok_or(Wrong::Malformed)?;
            let argument = self.state.force(&self.work, argument)?;
            let Value::Local(local) = argument else {
                continue;
            };
            for (at, sought) in [type_, address, part].into_iter().enumerate() {
                if local == sought && places[at].is_none() {
                    places[at] = Some(place as usize);
                }
            }
        }
        let [Some(type_), Some(address), Some(part)] = places else {
            return Err(Wrong::Cut.into());
        };
        Ok(Divided {
            family,
            places: [type_, address, part],
        })
    }

    /// The cell type, the address and the part of a token of the family,
    /// read at their places, where the token is the family at them;
    /// `Cut` otherwise. O(the arguments of the former).
    pub(crate) fn divided_whole(&mut self, divided: Divided, token: Value) -> Rule<Whole> {
        let Value::Rigid(rigid) = self.weak_head(token)? else {
            return Err(Wrong::Cut.into());
        };
        let Some(arguments) = self.state.region.rigids[rigid.0].arguments else {
            return Err(Wrong::Cut.into());
        };
        let mut read = Vec::with_capacity(3);
        for &place in &divided.places {
            if place as u32 >= arguments.count {
                return Err(Wrong::Cut.into());
            }
            read.push(
                self.state
                    .region
                    .value(arguments.start + place as u32)
                    .ok_or(Wrong::Malformed)?,
            );
        }
        let whole: Whole = read.try_into().map_err(|_| Wrong::Malformed)?;
        let run = self.state.run_of(&whole);
        let family = self.state.applied(&self.work, divided.family, run)?;
        if !self.converts_as_it_stands(family, token)? {
            return Err(Wrong::Cut.into());
        }
        Ok(whole)
    }

    /// The fields of the record a token of the family is at, in the
    /// program, each its number and its cell; `Cut` where none is. O(the
    /// frame).
    pub(crate) fn divided_fields(&mut self, of: Value) -> Rule<Vec<(FieldAt, FieldCell)>> {
        let Some(frame) = self.frame(of)? else {
            let weak = self.weak_head(of)?;
            return Err(self.refuse(weak, Wrong::NotARecord));
        };
        let mut fields = Vec::new();
        for position in frame.parameters..frame.binders.len() {
            let binder = frame.binders[position];
            if !self.has_cell(binder)? {
                continue;
            }
            let field = FieldAt {
                constructor: frame.constructor,
                field: (position - frame.parameters) as u32,
            };
            match self.field_cell(of, field)? {
                cell @ (FieldCell::Type(_) | FieldCell::Mentions) => fields.push((field, cell)),
                FieldCell::None => return Err(Wrong::CellType.into()),
            }
        }
        if fields.is_empty() {
            return Err(Wrong::Cut.into());
        }
        Ok(fields)
    }

    /// Refuses unless `piece` is the token of the family at the field
    /// `field`, of its cell type, of the record at the address of
    /// `whole`, at its part. The cell of a field that mentions others is
    /// the some-type the token states, which `cell_stands` derives and
    /// compares, as the cut of an access does. O(the arguments of the
    /// former), and the frame up to the field where it mentions others.
    pub(crate) fn divided_piece(
        &mut self,
        divided: Divided,
        whole: Whole,
        (field, cell): (FieldAt, FieldCell),
        piece: Value,
    ) -> Rule<()> {
        let [type_, address, part] = self.divided_whole(divided, piece)?;
        let Some((of, AddressStep::Field(number))) = self.address_step(address)? else {
            return Err(Wrong::Cut.into());
        };
        if number != field {
            return Err(Wrong::Cut.into());
        }
        self.fits_alone(of, whole[1])?;
        match cell {
            FieldCell::Type(cell) => self.fits_alone(cell, type_)?,
            FieldCell::Mentions => self.cell_stands(whole[0], field, type_)?,
            FieldCell::None => return Err(Wrong::Cut.into()),
        }
        self.fits_alone(whole[2], part)?;
        Ok(())
    }
}

/// What the cut through an instance of `Divisible` gives of a token, as a
/// proposer reads it: the cell type, the address and the part of the
/// token, the places of each among the arguments of its former, and each
/// field in the program with its cell. A piece is the token with the
/// cell type and the address of its field at their places.
pub struct DividedPieces {
    pub whole: Whole,
    pub places: [u32; 3],
    pub fields: Vec<(FieldAt, FieldCell)>,
}

impl Check<'_> {
    /// What the cut of `token` through an instance of the type `instance`
    /// gives (`DividedPieces`), as the rule checks it.
    ///
    /// # Errors
    ///
    /// `Cut` where the instance or the token is not of the family, or the
    /// record has no field in the program.
    pub fn divided_pieces(&mut self, instance: Value, token: Value) -> Rule<DividedPieces> {
        let divided = self.divided(instance)?;
        let whole = self.divided_whole(divided, token)?;
        let fields = self.divided_fields(whole[0])?;
        Ok(DividedPieces {
            whole,
            places: divided.places.map(|place| place as u32),
            fields,
        })
    }
}
