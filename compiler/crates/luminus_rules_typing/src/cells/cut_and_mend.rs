//! The cut of an access to a record into the accesses of its fields, and
//! its mend (`language/memory.md`, The cut, The mend), each alone or
//! through an instance (`Way`, `divided.rs`); and forgetting a content in
//! its cell.
//!
//! The cut and the mend are rules of parts (`parts.rs`): the cut asks its
//! pieces and the access, the mend its type, the shell and each piece.
//!
//! **Forgetting** (`language/memory.md`, Forgetting). A content may be
//! forgotten in its cell, the cell left `.Uninitialized`, where its class
//! is `free` (`forgettable`): the search for tokens asks it before it
//! writes the forget.
//!
//! Time: O(the fields) for a cut or a mend, beside the frame of the
//! record.

use crate::cells::access::Named;
use crate::cells::divided::{Divided, Shelled, Whole};
use crate::cells::fields::FieldCell;
use crate::kernel::layer::Typing;
use crate::kernel::steps::parts::{PartAt, PartStep, Parts};
use crate::kernel::typed::Typed;
use crate::kernel::typed::TypedPartsForRules;
use crate::value::Value;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::known::TokenHead;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::AddressesForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_terms::ConstructorNumber;
use luminus_terms::{Known, Operation, WrittenPrimitive};
use luminus_values::value::FieldAt;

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

impl<'s> Typing<'_, 's> {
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
            self.converting().settled_head(of)?;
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
                    let given = self.machine.values().reserve(mentioned.len() + 1);
                    for (at, &before) in mentioned.iter().enumerate() {
                        self.machine
                            .values()
                            .give(given, at as u32, frame.binders[before].local);
                    }
                    self.machine
                        .values()
                        .give(given, mentioned.len() as u32, binder.local);
                    (FieldCell::Mentions, self.machine.values().tuple(given))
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
            let tracked = self.converting().held(
                binder.mark,
                binder.type_,
                luminus_rules_conversion::class::Held::Linear,
            )? == luminus_rules_conversion::class::Held::Tracked;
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
                single: self.converting().one_value_type(binder.type_)?,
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
                let Some((record, named)) = self.converting().address_of_field(address)? else {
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
                let (Some((own, own_arguments)), Some((given, given_arguments))) = (
                    self.converting().token_call(type_)?,
                    self.converting().token_call(stated)?,
                ) else {
                    return Err(Wrong::Cut.into());
                };
                if own_arguments.count() != given_arguments.count() {
                    return Err(Wrong::Cut.into());
                }
                match (own, given) {
                    (TokenHead::Former(own), TokenHead::Former(given)) => {
                        if !self.machine.same_global(own.global(), given.global()) {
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
                        .machine
                        .region()
                        .argument(own_arguments, at)
                        .ok_or(Wrong::malformed())?;
                    let theirs = self
                        .machine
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
    fn part_position(&mut self, type_: Value) -> Rule<Option<u32>> {
        let Some((head, arguments)) = self.converting().token_call(type_)? else {
            return Ok(None);
        };
        match head {
            TokenHead::Former(node) => {
                let declared = self.machine.type_by_rule(self.writer, node.global())?;
                let Some((position, _)) = self.converting().part_binder(declared)? else {
                    return Ok(None);
                };
                if self
                    .converting()
                    .instance_premises(luminus_rules_conversion::judgment::Judgment::Splits, node)?
                    .is_none()
                {
                    return Ok(None);
                }
                Ok(Some(position))
            }
            TokenHead::Spine(function) => Ok(self
                .converting()
                .fractional_at_field(function, arguments)?
                .map(|(position, _)| position)),
        }
    }

    /// Whether a value is the product of two parts as written, a call of
    /// the member stated to be the product of `Part`, at `outer` and
    /// `inner`.
    fn is_part_product(&mut self, value: Value, outer: Value, inner: Value) -> Rule<bool> {
        let Some(neutral) = self.converting().settled_forced(value)?.neutral() else {
            return Ok(false);
        };
        let node = self.machine.region()[neutral];
        let (Some(mention), Some(arguments)) = (
            node.head().definition(),
            node.elimination()
                .and_then(crate::value::Elimination::arguments),
        ) else {
            return Ok(false);
        };
        if !matches!(
            self.converting().operation_of(mention.global())?,
            Some((Operation::Product { .. }, Some(Known::Fraction { .. })))
        ) || arguments.count() != 2
        {
            return Ok(false);
        }
        let first = self
            .machine
            .region()
            .argument(arguments, 0)
            .ok_or(Wrong::malformed())?;
        let second = self
            .machine
            .region()
            .argument(arguments, 1)
            .ok_or(Wrong::malformed())?;
        Ok(self.converting().converts_as_it_stands(first, outer)?
            && self.converting().converts_as_it_stands(second, inner)?)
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
        let place = self.count_kept().count_place();
        self.count_kept_mut().enter_type();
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
        let Some(closure) = self.converting().settled_head(stated)?.tuple_type() else {
            return Err(Wrong::Cut.into());
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        if telescope.count() as usize != fields.len() {
            return Err(Wrong::Cut.into());
        }
        for field in fields {
            let binder = self.converting().parameter(&telescope)?;
            self.divided_piece(divided, whole, field, binder)?;
            self.converting().bind(&mut telescope)?;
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
        let Some(closure) = self.converting().settled_head(stated)?.tuple_type() else {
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
        let mut telescope = self.converting().telescope_of(closure)?;
        if telescope.count() as usize != derived.len() + 1 {
            return Err(Wrong::Cut.into());
        }
        let mut named = Vec::new();
        for piece in derived {
            let binder = self.converting().parameter(&telescope)?;
            self.piece_stands(binder, piece, family, [of, at, part])?;
            let local = self.converting().bind(&mut telescope)?;
            // A token is named at the type of its piece, which a cut below
            // the whole scales.
            if let Piece::Token { single: false, .. } = piece {
                named.push((binder, local.into()));
            }
        }
        let shell = self.converting().parameter(&telescope)?;
        self.shell_stands(shell, parts, &named)
    }

    /// The constructor the shell of a stated cut keeps, its last binder,
    /// none where it keeps none (`.None`), and the family it names.
    /// O(the binders).
    fn stated_shell(
        &mut self,
        closure: crate::value::Closure,
    ) -> Rule<(Option<ConstructorNumber>, Shelled)> {
        let mut telescope = self.converting().telescope_of(closure)?;
        while telescope.given() + 1 < telescope.count() {
            self.converting().bind(&mut telescope)?;
        }
        let shell = self.converting().parameter(&telescope)?;
        let Some([.., kept, family]) = self.shell_parts(shell)? else {
            return Err(Wrong::Cut.into());
        };
        Ok((self.kept_constructor(kept)?, self.family(family)?))
    }

    /// A token a move takes is walked where a binder of a token type
    /// holds it, as an argument of a `tracked function` is: `holder` is a
    /// type of the class it is held at. The position is left where the
    /// token is taken.
    pub(crate) fn token_begins(&mut self, holder: Value) -> Rule<()> {
        Ok(self.counting().enter_held(
            holder,
            None,
            luminus_rules_use_count::log::Given::binder(),
        )?)
    }

    /// A move gives a new value, and emits no code: it moves tokens, as a
    /// tracked function does. `place` is where it began.
    pub(super) fn moved(&mut self, place: Spot) {
        self.count_kept_mut().called(
            place,
            luminus_terms::Kind::Tracked,
            luminus_rules_block_in_work::entries::Verdict::NoTerm,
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
        let place = self.count_kept().count_place();
        self.count_kept_mut().enter_type();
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
        let same = self.converting().converts_as_it_stands(content, held)?;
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
            let mut holds = self.converting().converts_as_it_stands(token, value)?;
            if !holds
                && let Some(&(_, (old, name))) = mending.known.iter().find(|(at, _)| *at == field)
            {
                holds = self.converting().converts_as_it_stands(value, old)?
                    && self.converting().converts_as_it_stands(token, name)?;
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
        check: &mut Typing<'_, '_>,
        at: (Fresh, Spot),
        pieces: Typed,
        stated: Value,
    ) -> Rule<PartStep<Cut<Self>>>;

    /// The step after the instance of a cut, which only a cut through one
    /// asks.
    fn instance_taken(
        check: &mut Typing<'_, '_>,
        asking: Self::Asking,
        cut: (Fresh, Spot, Typed, Value),
        part: Typed,
    ) -> Rule<PartStep<Cut<Self>>>;

    /// What a cut reads of its access: that the pieces stated are those
    /// it gives.
    fn access_stands(
        check: &mut Typing<'_, '_>,
        stated: Value,
        access: &Typed,
        instance: &Self::Instance,
    ) -> Rule<()>;

    /// The primitive a cut writes of its access.
    fn cut_written(
        check: &mut Typing<'_, '_>,
        instance: Self::Instance,
        access: luminus_terms::Inferable,
    ) -> Rule<WrittenPrimitive<'static>>;

    /// What a mend does once the type of its access is taken: it asks the
    /// shell, a token, or the instance, where nothing is counted.
    fn type_taken(check: &mut Typing<'_, '_>, access: Value) -> Rule<()>;

    /// What a mend reads off its shell, or its instance, against the
    /// token it states.
    fn mend_reads(
        check: &mut Typing<'_, '_>,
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
        check: &mut Typing<'_, '_>,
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
        _check: &mut Typing<'_, '_>,
        asking: std::convert::Infallible,
        _: (Fresh, Spot, Typed, Value),
        _part: Typed,
    ) -> Rule<PartStep<Cut<Self>>> {
        match asking {}
    }

    fn access_stands(
        check: &mut Typing<'_, '_>,
        stated: Value,
        access: &Typed,
        (): &(),
    ) -> Rule<()> {
        check.cut_stands(stated, access.type_(), None)
    }

    fn cut_written(
        _check: &mut Typing<'_, '_>,
        (): (),
        access: luminus_terms::Inferable,
    ) -> Rule<WrittenPrimitive<'static>> {
        Ok(WrittenPrimitive::Cut { access })
    }

    fn type_taken(check: &mut Typing<'_, '_>, access: Value) -> Rule<()> {
        check.token_begins(access)
    }

    fn mend_reads(
        check: &mut Typing<'_, '_>,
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
        check: &mut Typing<'_, '_>,
        (node, place): (Fresh, Spot),
        pieces: Typed,
        stated: Value,
    ) -> Rule<PartStep<Cut<Self>>> {
        check.count_kept_mut().enter_type();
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
        check: &mut Typing<'_, '_>,
        (): (),
        (node, place, pieces, stated): (Fresh, Spot, Typed, Value),
        part: Typed,
    ) -> Rule<PartStep<Cut<Self>>> {
        check.take(&part)?;
        check.count_kept_mut().leave();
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
        check: &mut Typing<'_, '_>,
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
        check: &mut Typing<'_, '_>,
        (instance, _): (Typed, CutThrough),
        access: luminus_terms::Inferable,
    ) -> Rule<WrittenPrimitive<'static>> {
        Ok(WrittenPrimitive::CutThrough {
            instance: check.here_inferred(&instance)?,
            token: access,
        })
    }

    fn type_taken(check: &mut Typing<'_, '_>, _access: Value) -> Rule<()> {
        check.count_kept_mut().enter_type();
        Ok(())
    }

    fn mend_reads(
        check: &mut Typing<'_, '_>,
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
    fn reads<'s>(&self, check: &mut Typing<'_, 's>, part: &Typed) -> Rule<()> {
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
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        match *self {
            Self::Pieces { node, place, .. } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                check.count_kept_mut().leave();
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
                check.count_kept_mut().leave();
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
    fn reads<'s>(&self, check: &mut Typing<'_, 's>, part: &Typed) -> Rule<Option<Mending>> {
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
        check: &mut Typing<'_, 's>,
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
                check.count_kept_mut().leave();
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
                check.count_kept_mut().leave();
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
                check.count_kept_mut().leave();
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
    fn next_piece(self, check: &mut Typing<'_, 's>) -> Rule<PartStep<Self>> {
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

impl Typing<'_, '_> {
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
        let class = self.converting().class_of(content)?;
        if class.in_program == luminus_rules_conversion::class::Answer::Yes
            && class.used_once == luminus_rules_conversion::class::Answer::No
        {
            Ok(())
        } else {
            Err(Wrong::NotForgettable.into())
        }
    }
}
