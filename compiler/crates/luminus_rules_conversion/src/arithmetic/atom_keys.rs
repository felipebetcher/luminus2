//! The key of an atom of decided arithmetic: a number that two atoms
//! which convert share (`language/proofs.md`, Decided arithmetic, Terms:
//! "Two atoms of one type are one unknown when they convert"), so a new
//! atom is compared by conversion only with the atoms of its key, and
//! not with every atom of its sort before it (`reader.rs`, An atom
//! found).
//!
//! **What the sources do.** Normalization by evaluation reads a value
//! back as its normal form, and two terms that convert have one normal
//! form up to what the reading back does not decide; its shape is then
//! the key of the class (Berger and Schwichtenberg, LICS 1991; Abel,
//! "Normalization by Evaluation", 2013; the readback here is
//! `luminus_rules_typing`, `quote.rs`). `grind` of Lean 4 puts each term in a
//! canonical form before its e-graph interns it, up to reducible
//! definitional equality (`Lean.Meta.Grind.Canon`): it unfolds what is
//! reducible, keeps instances and types up to definitional equality, and
//! where two arguments of a canonical form may still be one it compares
//! them, once, against the few already met at that place, and leaves
//! the rest to its congruence closure. A congruence closure interns each
//! term as its head applied to the classes of its arguments, its
//! signature, so a congruent term is found in a table and compared with
//! nothing (Downey, Sethi and Tarjan, JACM 1980; Nieuwenhuis and Oliveras,
//! RTA 2005, whose union-find undoes its merges by a trail). A key here is
//! such a signature over the form conversion opens a value to: what the
//! reading opens, then each argument opened alike.
//!
//! **What conversion holds that a normal form does not**
//! (`language/theory.md`, Conversion and equality), and how each is
//! kept:
//!
//! - computation, the rules of computation with no condition, the steps
//!   a comparison opens (`spine.rs`, `compared_step`) and a definition
//!   held until its arguments are closed, which conversion opens against
//!   another head: the key is of the value opened by all of them, so it
//!   is the head of what conversion compares; but a `match` that waits,
//!   which conversion compares as it stands, is keyed so, by the value
//!   it was given (`opened.rs`, `waiting_match`);
//! - linear arithmetic: a value a head of a number system reads is read
//!   by the one reader at the extent of conversion (`reader.rs`), and
//!   its key is its form over the keys of its atoms; one atom alone is
//!   that atom's key, so `0 + x` and `x` share one;
//! - proofs and values of a type of one value, and eta of functions and
//!   records: an argument at a position the type of the callee declares
//!   of a type of one value at its head is one, and one of a function
//!   type, a tuple type, a record, or a type the key cannot tell, the
//!   only types of one value the head does not tell, is not read; so is
//!   the value a `match` waits on, by its type (`position_kind`);
//! - what a member with no body gives, compared with the members at
//!   their arguments: keyed by the member and its arguments, whether it
//!   stands as a value or at the head of a spine;
//! - two `match`es of two terms with the same branches, the reads of a
//!   `match`, a cast, a constructor and its fields, a move and a join:
//!   the key keeps of each only what conversion asks before anything else
//!   (what a `match` waits on, and for which constructors it has
//!   branches), and leaves the rest to conversion, which compares the few
//!   atoms of one key;
//! - rules with a condition and the equations of the scope are no part
//!   of conversion: the two procedures read them as equations
//!   (`luminus_checker_theories`, `conditional.rs`), never as one atom;
//! - an unknown not solved yet: a key that meets one says so
//!   (`AtomKey::MetAnUnknown`), and the atom is compared with every atom of
//!   its sort, as each new atom is compared with it, so what its
//!   solution may make one is asked of conversion as it stands when it
//!   is asked. A key that met none reads nothing a solution changes, and
//!   lasts the reading, which lasts no longer than the question.
//!
//! So two atoms that convert have one key, and the key of an atom is a
//! function of the keys of its parts: two atoms of one key may still be
//! two, which the comparison by conversion says.
//!
//! **Where a key pays.** A key opens each argument it reads, where
//! conversion stops at the first difference: it pays where one value is
//! compared with many, as each atom of a reading of decided arithmetic
//! with those before it. One value compared with one, as the scrutinee
//! of a `match` with each value of a type its motive abstracts, is
//! compared by conversion: a key there cost seven times the comparison
//! in the counts of `rounding.lus`. The readings of conversion hold a few
//! atoms each, compared as before.
//!
//! Time: each value keyed once in a reading (`AtomKeys::of`): the steps
//! that open it, one lookup, its arguments, and for a number the reading
//! of its linear form; the classes of the positions of a callee once in
//! a reading. Space: one entry for each value keyed and each key.
//!
//! tidy(as_it_stands): the key of an atom of the reader of numbers: a step of a comparison or of a
//! decider's reading: an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or
//! of a refutation answers blocked where its reading met one (`different_after`,
//! `Failure::refuted`)

use crate::rules_only::HeldForRules;
use crate::rules_only::TelescopeForRules;
use luminus_structures::{Map, Rational};
use luminus_terms::Member;
use luminus_values::value::ValueForm;

use crate::layer::Converting;
use crate::value::{Elimination, Head, Local, Neutral, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::{Refusal, Wrong};

/// What a reading keyed: each key numbered once, the key of each value,
/// and what each position of a callee is to the key.
#[derive(Default)]
pub(super) struct AtomKeys {
    // tidy(table): no answer: the number given each part of a key, once in a reading
    numbers: Map<KeyPart, u32>,
    // tidy(table): an answer read again: the key of each value keyed, in one reading, which lasts
    // no longer than its question; a key that met an unknown not solved says so
    // (`AtomKey::MetAnUnknown`) and its atom is compared with every atom of its sort
    of: Map<Value, AtomKey>,
    // tidy(table): an answer read again, as `of`: the key of each spine keyed
    spines: Map<Neutral, Option<u32>>,
    // tidy(table): an answer read again: what each position of a callee is to the key, read off its
    // declared type once in a reading, over which the position does not move
    positions: Map<(usize, Member, u32), Vec<Position>>,
}

/// The key of an atom: a number two atoms that convert share, or that
/// the key met an unknown not solved yet.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum AtomKey {
    Of(u32),
    MetAnUnknown,
}

/// What a position of a callee is to the key.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    /// Its argument is read.
    Read,
    /// Its type has one value: every argument there is one.
    One,
    /// Its type is a function type, a record, or one the key cannot
    /// tell: eta may make two arguments one, which the key does not read.
    Unread,
}

/// One node of a key, its parts by their numbers.
#[derive(Clone, PartialEq, Eq, Hash)]
enum KeyPart {
    /// A variable.
    Local(Local),
    /// A definition or a member with no body, by its block and place.
    Member(usize, Member),
    /// A head the key does not look into: a cast, a proof the checker
    /// wrote, a move, a join, by its kind.
    Unlooked(u8),
    /// A constructor or a member at its arguments, or a literal that is
    /// no number: compared by conversion.
    Constructed,
    /// A function, a tuple, a type or any other value the key does not
    /// look into.
    Other,
    /// An argument at a position the key does not read.
    Unread,
    /// A value of a type of one value.
    One,
    /// A call of what a key is, at the keys of its arguments.
    Applied(u32, Vec<u32>),
    /// A field of what a key is.
    Field(u32, u32),
    /// A case that waits on what a key is, naming those constructors,
    /// of those many fields, its rest's among them, and with a default or
    /// not.
    Cased(u32, Vec<(luminus_terms::ConstructorNumber, usize)>, bool),
    /// An address of a field, or a view, of what a key is.
    Pointed(u32),
    /// A linear form: each atom by its key and the part of it read (the
    /// whole, or the part above or below zero of an integer), with its
    /// coefficient, and the constant.
    Linear(Vec<(u32, u8, Rational)>, Rational),
    /// A number the linear form does not say: a product of atoms, or what
    /// a call stands for.
    Arithmetic,
}

/// Where the keys stood, to come back to (`AtomKeys::back`).
#[derive(Clone, Copy)]
pub(super) struct AtomKeysMark {
    numbers: usize,
    of: usize,
    spines: usize,
    positions: usize,
}

impl AtomKeys {
    /// Where the keys stand: their lengths. O(1).
    pub(super) fn mark(&self) -> AtomKeysMark {
        AtomKeysMark {
            numbers: self.numbers.len(),
            of: self.of.len(),
            spines: self.spines.len(),
            positions: self.positions.len(),
        }
    }

    /// Comes back to a mark: what was keyed since goes. A key made
    /// since names parts numbered before or since, never one the other
    /// way, so what stays names only what stays. O(what was keyed
    /// since).
    pub(super) fn back(&mut self, mark: AtomKeysMark) {
        self.numbers.truncate(mark.numbers);
        self.of.truncate(mark.of);
        self.spines.truncate(mark.spines);
        self.positions.truncate(mark.positions);
    }

    fn number(&mut self, part: KeyPart) -> u32 {
        let next = self.numbers.len() as u32;
        *self.numbers.entry(part).or_insert(next)
    }

    /// The one key of a number the linear form does not say.
    pub(super) fn arithmetic(&mut self) -> u32 {
        self.number(KeyPart::Arithmetic)
    }

    /// The key of a linear form, its terms by the key of their atom and
    /// the part read: each atom once, by its key, with no term of
    /// coefficient zero. One atom alone, its whole or its part above zero
    /// less its part below, is the atom's key.
    pub(super) fn linear(
        &mut self,
        mut terms: Vec<(u32, u8, Rational)>,
        constant: Rational,
    ) -> u32 {
        terms.sort_by_key(|&(key, part, _)| (key, part));
        let mut merged: Vec<(u32, u8, Rational)> = Vec::with_capacity(terms.len());
        for (key, part, coefficient) in terms {
            match merged.last_mut() {
                Some(last) if (last.0, last.1) == (key, part) => {
                    last.2 = last.2.plus(&coefficient);
                }
                _ => merged.push((key, part, coefficient)),
            }
        }
        merged.retain(|(_, _, coefficient)| !coefficient.is_zero());
        let one = Rational::whole(luminus_structures::Integer::ONE);
        if constant.is_zero() {
            match merged.as_slice() {
                [(key, 0, coefficient)] if *coefficient == one => return *key,
                [(key, 1, above), (other, 2, below)]
                    if key == other && *above == one && *below == one.negated() =>
                {
                    return *key;
                }
                _ => {}
            }
        }
        self.number(KeyPart::Linear(merged, constant))
    }
}

impl<'s> Converting<'_, 's> {
    /// The key of an atom, as the reading opened it. O(the values of it
    /// not keyed before in the table).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(super) fn atom_key(&mut self, keys: &mut AtomKeys, value: Value) -> Result<AtomKey, Wrong> {
        let met = self.machine.region().met_mark();
        let key = self.key_of(keys, value)?;
        Ok(match key {
            Some(key) if !self.machine.region().met_past(&met) => AtomKey::Of(key),
            _ => AtomKey::MetAnUnknown,
        })
    }

    /// The key of a value: none where it meets an unknown not solved yet.
    pub(super) fn key_of(
        &mut self,
        keys: &mut AtomKeys,
        value: Value,
    ) -> Result<Option<u32>, Wrong> {
        if let Some(&known) = keys.of.get(&value) {
            return Ok(match known {
                AtomKey::Of(key) => Some(key),
                AtomKey::MetAnUnknown => None,
            });
        }
        let met = self.machine.region().met_mark();
        let opened = self.opened_for_key(value)?;
        let key = match opened {
            Some(opened) => self.nested(|check| check.key_of_opened(keys, opened))?,
            None => None,
        };
        let known = match key {
            Some(key) if !self.machine.region().met_past(&met) => AtomKey::Of(key),
            _ => AtomKey::MetAnUnknown,
        };
        keys.of.insert(value, known);
        Ok(key)
    }

    /// A value opened as conversion opens it before it compares two that
    /// wait: by the steps the reading takes (`reader.rs`), and a
    /// definition held until its arguments are closed, which conversion
    /// opens against another head. A value of a number system is not
    /// opened past the head the reading reads. None where it waits on an
    /// unknown.
    // tidy(decides opened_value): a value opened as conversion opens it, for its key
    fn opened_for_key(&mut self, value: Value) -> Result<Option<Value>, Wrong> {
        let mut value = self.machine.force(self.writer, value)?;
        loop {
            self.machine.step()?;
            if self.machine.flexible(value).is_some() {
                return Ok(None);
            }
            if self.is_arithmetic(value) {
                return Ok(Some(value));
            }
            // A `match` that waits is compared as it stands, and any
            // other value with a case in it at its weak head
            // (`opened.rs`, `waiting_match`).
            if self.outermost_case(value).is_some() {
                let (head, waits) = self.compared_head(value)?;
                if waits {
                    return Ok(Some(value));
                }
                if head != value {
                    value = head;
                    continue;
                }
            }
            if let Some(neutral) = value.as_it_stands().neutral()
                && let Some(read) = self.rule_step_where_stuck(neutral)?
            {
                value = self.machine.force(self.writer, read)?;
                continue;
            }
            let mut next = self.opened_value(value)?;
            if next.is_none()
                && let Some(neutral) = value.as_it_stands().neutral()
            {
                next = self.compared_step(neutral)?;
                if next.is_none()
                    && let Some(mention) = self.machine.region()[neutral].head().definition()
                    && self.machine.only_when_closed(self.writer, mention.global())
                {
                    next = self.held_step(neutral, true)?;
                }
            }
            match next {
                Some(next) => value = self.machine.force(self.writer, next)?,
                None => return Ok(Some(value)),
            }
        }
    }

    /// The key of a value opened.
    fn key_of_opened(&mut self, keys: &mut AtomKeys, value: Value) -> Result<Option<u32>, Wrong> {
        if self.is_arithmetic(value) {
            return self.linear_key(keys, value);
        }
        let part = match value.as_it_stands() {
            ValueForm::Local(local) => KeyPart::Local(local),
            // What a member with no body gives at its arguments is
            // compared with the members at their arguments.
            ValueForm::Rigid(rigid) => return self.rigid_key(keys, rigid),
            ValueForm::Literal(_) | ValueForm::Constructed(_) => KeyPart::Constructed,
            ValueForm::Neutral(neutral) => return self.spine_key(keys, neutral),
            ValueForm::Unknown(_) => return Ok(None),
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_) => KeyPart::Other,
        };
        Ok(Some(keys.number(part)))
    }

    /// The key of a value that waits, from its head outward, as
    /// conversion compares two (`spines.rs`, `spines_begin`): each level
    /// of the spine as it stands, but what a case waits on, which is
    /// compared as a value.
    fn spine_key(&mut self, keys: &mut AtomKeys, neutral: Neutral) -> Result<Option<u32>, Wrong> {
        if let Some(&known) = keys.spines.get(&neutral) {
            return Ok(known);
        }
        let node = self.machine.region()[neutral];
        let key = match node.elimination() {
            Some(Elimination::Case(closure, cursor)) => {
                let Some(waited) = node.eliminated() else {
                    return Err(Wrong::malformed());
                };
                let closure = self.machine.region()[closure];
                let arms = self.machine.case_arms(self.writer, closure, cursor)?;
                let default = arms.default.is_some();
                self.waited_key(keys, waited)?
                    .map(|waited| keys.number(KeyPart::Cased(waited, arms.named, default)))
            }
            elimination => {
                let below = match (node.of(), node.head()) {
                    (Some(of), _) => self.nested(|check| check.spine_key(keys, of))?,
                    (None, Head::Member(rigid)) => self.rigid_key(keys, rigid)?,
                    (None, Head::Unknown(_)) => None,
                    (None, head) => Some(self.head_key(keys, head)),
                };
                match (below, elimination) {
                    (None, _) => None,
                    (Some(below), None) => Some(below),
                    (Some(below), Some(Elimination::Apply(arguments))) => {
                        self.applied_key(keys, node, below, arguments)?
                    }
                    (Some(below), Some(Elimination::Project(field))) => {
                        Some(keys.number(KeyPart::Field(below, field)))
                    }
                    (Some(below), Some(_)) => Some(keys.number(KeyPart::Pointed(below))),
                }
            }
        };
        keys.spines.insert(neutral, key);
        Ok(key)
    }

    /// The key of a constructor or a member at its arguments: what a
    /// member with no body gives is compared with the members at their
    /// arguments (`spines.rs`, `spines_begin`), so it is keyed by the
    /// member at the positions its type declares; a constructor is
    /// compared by conversion.
    fn rigid_key(
        &mut self,
        keys: &mut AtomKeys,
        rigid: crate::value::Rigid,
    ) -> Result<Option<u32>, Wrong> {
        let node = self.machine.region()[rigid];
        let global = node.global();
        if !self.machine.has_no_body(self.writer, global) {
            return Ok(Some(keys.number(KeyPart::Constructed)));
        }
        let member = keys.number(KeyPart::Member(
            self.machine.block_key(global.source()),
            global.member(),
        ));
        let Some(arguments) = node.arguments() else {
            return Ok(Some(member));
        };
        Ok(self
            .arguments_key(keys, Some(global), arguments)?
            .map(|read| keys.number(KeyPart::Applied(member, read))))
    }

    /// The key of the head of a value that waits.
    fn head_key(&mut self, keys: &mut AtomKeys, head: Head) -> u32 {
        let part = match head {
            Head::Local(local) => KeyPart::Local(local),
            Head::Definition(mention) => {
                let global = mention.global();
                KeyPart::Member(self.machine.block_key(global.source()), global.member())
            }
            // A member at its arguments is keyed by `rigid_key`.
            Head::Member(rigid) => {
                let global = self.machine.region()[rigid].global();
                KeyPart::Member(self.machine.block_key(global.source()), global.member())
            }
            // An unknown at the head has no key (`spine_key`).
            Head::Unknown(_) | Head::Cast(_) => KeyPart::Unlooked(0),
            Head::Ap(_) | Head::Decided(_) => KeyPart::Unlooked(1),
            Head::Unopened(_) => KeyPart::Unlooked(2),
            Head::Join(..) => KeyPart::Unlooked(3),
        };
        keys.number(part)
    }

    /// The key of what a `match` or a sequence waits on: a value of a
    /// type of one value is one, and any other its key. None where it
    /// meets an unknown.
    fn waited_key(&mut self, keys: &mut AtomKeys, waited: Value) -> Result<Option<u32>, Wrong> {
        match self.waited_kind(waited)? {
            Some(Position::One) => Ok(Some(keys.number(KeyPart::One))),
            Some(Position::Unread) => Ok(Some(keys.number(KeyPart::Unread))),
            Some(Position::Read) => self.key_of(keys, waited),
            None => Ok(None),
        }
    }

    /// The key of a call: of a definition called first at the positions
    /// its type declares, each read where the key reads it; of anything
    /// else at no argument read.
    fn applied_key(
        &mut self,
        keys: &mut AtomKeys,
        node: crate::value::NeutralNode,
        below: u32,
        arguments: crate::value::Arguments,
    ) -> Result<Option<u32>, Wrong> {
        let callee = match (node.head(), node.of()) {
            (Head::Definition(mention), Some(of)) if self.machine.region()[of].of().is_none() => {
                Some(mention.global())
            }
            _ => None,
        };
        Ok(self
            .arguments_key(keys, callee, arguments)?
            .map(|read| keys.number(KeyPart::Applied(below, read))))
    }

    /// The keys of the arguments of a call of a member, at the positions
    /// its type declares (`positions`); of no member, none is read.
    fn arguments_key(
        &mut self,
        keys: &mut AtomKeys,
        callee: Option<crate::value::Global>,
        arguments: crate::value::Arguments,
    ) -> Result<Option<Vec<u32>>, Wrong> {
        let positions = match callee {
            Some(global) => self.positions(keys, global, arguments.count())?,
            None => vec![Position::Unread; arguments.count() as usize],
        };
        let mut read = Vec::with_capacity(positions.len());
        for (place, position) in positions.into_iter().enumerate() {
            let Some(argument) = self.machine.region().argument(arguments, place as u32) else {
                read.push(keys.number(KeyPart::Unread));
                continue;
            };
            // Each argument is forced, so an unknown it waits on is met
            // where the key does not read it.
            self.machine.force(self.writer, argument)?;
            let key = match position {
                Position::One => keys.number(KeyPart::One),
                Position::Unread => keys.number(KeyPart::Unread),
                Position::Read => match self.key_of(keys, argument)? {
                    Some(key) => key,
                    None => return Ok(None),
                },
            };
            read.push(key);
        }
        Ok(Some(read))
    }

    /// What the value a `match` waits on is to its key, by its type, as
    /// an argument at a position of that type is (`position_kind`). None
    /// where its type waits on an unknown.
    // tidy(decides type_of_waiting): what the value a `match` waits on is to its key, by its type
    fn waited_kind(&mut self, waited: Value) -> Result<Option<Position>, Wrong> {
        let Some(type_) = self.type_of_waiting(waited)? else {
            return Ok(None);
        };
        self.position_kind(type_).map(Some)
    }

    /// What each of the first `count` positions of a definition is to
    /// the key, read off its declared type once in a reading.
    fn positions(
        &mut self,
        keys: &mut AtomKeys,
        global: crate::value::Global,
        count: u32,
    ) -> Result<Vec<Position>, Wrong> {
        let key = (
            self.machine.block_key(global.source()),
            global.member(),
            count,
        );
        if let Some(positions) = keys.positions.get(&key) {
            return Ok(positions.clone());
        }
        let mut positions = Vec::with_capacity(count as usize);
        let declared = self.machine.type_by_rule(self.writer, global)?;
        if let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() {
            let mut telescope = self.telescope_of(closure)?;
            while positions.len() < count as usize && telescope.given() < telescope.count() {
                let type_ = self.parameter(&telescope)?;
                positions.push(self.position_kind(type_)?);
                self.bind(&mut telescope)?;
            }
        }
        positions.resize(count as usize, Position::Unread);
        keys.positions.insert(key, positions.clone());
        Ok(positions)
    }

    /// What a position of a type is to the key: one where the type has
    /// one value at its head (`one_value.rs`, `single_type`); unread where
    /// it is a function type, a tuple type or a record, which eta reads
    /// and which are the only types of one value the head does not tell
    /// (`unless_one_value`), or where it is no former or waits; read
    /// otherwise.
    fn position_kind(&mut self, type_: Value) -> Result<Position, Wrong> {
        match self.single_type(type_) {
            Ok(true) => return Ok(Position::One),
            Ok(false) | Err(Refusal::Wrong(Wrong::NotAType)) => {}
            Err(Refusal::Stuck(_)) => return Ok(Position::Unread),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
        }
        Ok(match self.weak_head(type_)?.as_it_stands() {
            weak @ ValueForm::Rigid(_) => match self.record_read(weak)? {
                Some(_) => Position::Unread,
                None => Position::Read,
            },
            ValueForm::Sort(..) => Position::Read,
            ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Constructed(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => Position::Unread,
        })
    }
}
