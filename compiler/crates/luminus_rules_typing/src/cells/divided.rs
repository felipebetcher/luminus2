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
//! names them for an access (`access.rs`, `access_parts`), and checks that
//! the token is `F` at what stands there: so it reads the type, the
//! address and the part off the token and off each piece, and builds
//! nothing. Each piece is `F` at the cell type of a field, the address of
//! that field (`Check::address_step`) and the part of the whole.
//!
//! **One rule of a field step.** The cut of an access with its shell
//! (`cut_and_mend.rs`, `cut`, `mend`) and this cut read the one frame of the
//! record (`Check::frame`). They differ by what a piece is: an access
//! holding the field of the content, with the shell that keeps the rest,
//! or the token of the family at the field, with nothing kept, since a
//! token of the family holds no content. A field that mentions another
//! is at its cell, a some-type no rule makes: the piece states it, and
//! the rule derives it and compares (`Check::cell_stands`), as for an
//! access. A record with no field in the program is not cut so, since
//! its mend would make a token from nothing.
//!
//! **A family with a shell.** A token that holds the content of its cell
//! is cut as an access is, with a shell, through its former's instance of
//! `Shelled(F)`, `F = function (T, at, content, part) { R(...) }`: the
//! rules of `cut_and_mend.rs` read the four off the token and each piece at the
//! places `F` gives them (`Shelled`, `family_whole`), an access by the
//! family of `Access` with no instance (`of_access`). So one reading of a
//! family serves both traits: what it is of, and where each binder
//! stands among the former's arguments (`family`).
//!
//! Time: O(the fields of the record) a cut or a mend, each piece a
//! conversion of the family at its arguments; reading a family is
//! O(the arguments of its former).

use crate::cells::fields::FieldAt;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TypeOfWaitingForRules;

use crate::cells::fields::FieldCell;
use crate::kernel::layer::Typing;
use crate::value::Value;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::addresses::AddressStep;

/// What a family of tokens tells: the family, a function of `N`
/// binders to a former applied, the former, and the place of each binder
/// among the arguments of the former. An instance of `Divisible` holds a
/// family of the cell type, the address and the part (`Divided`); one of
/// `Shelled` and a shell, of those and the content between the address
/// and the part (`Shelled`).
#[derive(Clone, Copy)]
pub struct Family<const N: usize> {
    family: Value,
    former: crate::value::Global,
    places: [usize; N],
}

/// What an instance of `Divisible` tells.
pub(super) type Divided = Family<3>;

/// What the family of a shell tells: the token it was cut from, an
/// access or the token of a former with an instance of `Shelled`.
pub(super) type Shelled = Family<4>;

/// The cell type, the address and the part of a token of the family.
pub(super) type Whole = [Value; 3];

impl<const N: usize> Family<N> {
    /// The family, as a value.
    pub(super) fn value(self) -> Value {
        self.family
    }
}

impl Typing<'_, '_> {
    /// What an instance of the type `instance` tells, where it is
    /// `Divisible(F)` and `F` is a former at its three binders, each at a
    /// place of its own; `Cut` otherwise. O(the arguments of the former).
    pub(super) fn divided(&mut self, instance: Value) -> Rule<Divided> {
        let Some(family) = self.divisible_family(instance)? else {
            return Err(Wrong::Cut.into());
        };
        self.family(family)
    }

    /// What an instance of the type `instance` tells, where it is
    /// `Shelled(F)`; none where it is of another type. O(the arguments of
    /// the former).
    pub(super) fn shelled(&mut self, instance: Value) -> Rule<Option<Shelled>> {
        match self.shelled_family(instance)? {
            Some(family) => Ok(Some(self.family(family)?)),
            None => Ok(None),
        }
    }

    /// What a family tells, where it is a former at its `N` binders, each
    /// at a place of its own; `Cut` otherwise. O(the arguments of the
    /// former).
    pub(super) fn family<const N: usize>(&mut self, family: Value) -> Rule<Family<N>> {
        let Some((locals, body)) = self.converting().opened_function(family)? else {
            return Err(Wrong::Cut.into());
        };
        let Some(node) = self
            .converting()
            .settled_head(body)?
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::Cut.into());
        };
        let Some(arguments) = node.arguments() else {
            return Err(Wrong::Cut.into());
        };
        if locals.len() != N {
            return Err(Wrong::Cut.into());
        }
        let mut sought = Vec::with_capacity(N);
        for local in locals {
            sought.push(local);
        }
        let mut places = [None; N];
        for place in 0..arguments.count() {
            let argument = self
                .machine
                .region()
                .argument(arguments, place)
                .ok_or(Wrong::malformed())?;
            let Some(local) = self.converting().settled_head(argument)?.local() else {
                continue;
            };
            for (at, &binder) in sought.iter().enumerate() {
                if local == binder && places[at].is_none() {
                    places[at] = Some(place as usize);
                }
            }
        }
        let mut found = [0; N];
        for (at, place) in places.into_iter().enumerate() {
            found[at] = place.ok_or(Wrong::Cut)?;
        }
        Ok(Family {
            family,
            former: node.global(),
            places: found,
        })
    }

    /// Whether a shell's family is the access: its former is the
    /// `Access` of `memory.lus`, which is cut with a shell and no
    /// instance. O(1).
    pub(super) fn of_access(&self, shelled: Shelled) -> bool {
        matches!(
            self.machine.known(self.writer, shelled.former),
            Some(luminus_terms::Known::Former {
                memory: Some(luminus_terms::Memory::Access),
                ..
            })
        )
    }

    /// The arguments of a token of the family at the places of its
    /// binders, where the token is the family at them; `Cut` otherwise.
    /// O(the arguments of the former).
    pub(super) fn family_whole<const N: usize>(
        &mut self,
        family: Family<N>,
        token: Value,
    ) -> Rule<[Value; N]> {
        let Some(rigid) = self
            .converting()
            .settled_head(token)?
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::Cut.into());
        };
        let Some(arguments) = rigid.arguments() else {
            return Err(Wrong::Cut.into());
        };
        let mut read = Vec::with_capacity(N);
        for &place in &family.places {
            if place as u32 >= arguments.count() {
                return Err(Wrong::Cut.into());
            }
            read.push(
                self.machine
                    .region()
                    .argument(arguments, place as u32)
                    .ok_or(Wrong::malformed())?,
            );
        }
        let whole: [Value; N] = read.try_into().map_err(|_| Wrong::malformed())?;
        let run = self.machine.run_of(&whole);
        let applied = self.machine.applied(self.writer, family.family, run)?;
        if !self.converting().converts_as_it_stands(applied, token)? {
            return Err(Wrong::Cut.into());
        }
        Ok(whole)
    }

    /// The cell type, the address and the part of a token of the family,
    /// read at their places, where the token is the family at them;
    /// `Cut` otherwise. O(the arguments of the former).
    pub(super) fn divided_whole(&mut self, divided: Divided, token: Value) -> Rule<Whole> {
        self.family_whole(divided, token)
    }

    /// The fields of the record a token of the family is at, in the
    /// program, each its number and its cell; `Cut` where none is. O(the
    /// frame).
    pub(super) fn divided_fields(&mut self, of: Value) -> Rule<Vec<(FieldAt, FieldCell)>> {
        let Some(frame) = self.frame(of)? else {
            // A type that waits on an unknown waits on it here.
            self.converting().settled_head(of)?;
            return Err(Wrong::NotARecord.into());
        };
        let mut fields = Vec::new();
        for (field, position) in frame.fields() {
            let binder = frame.binders[position];
            if !self.has_cell(binder)? {
                continue;
            }
            let field = FieldAt::new(frame.constructor, field);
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
    pub(super) fn divided_piece(
        &mut self,
        divided: Divided,
        whole: Whole,
        (field, cell): (FieldAt, FieldCell),
        piece: Value,
    ) -> Rule<()> {
        let [type_, address, part] = self.divided_whole(divided, piece)?;
        let Some((of, AddressStep::Field(number))) = self.converting().address_step(address)?
        else {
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

impl Typing<'_, '_> {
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
