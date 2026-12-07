//! **`depth(P)`** (`Known::Depth`) is the largest of the bounds of a mask
//! `P` reaches (`judgment.rs`, `reach`), each read as a number and a part
//! that nothing computes as `depth` of it, an atom, folded as
//! `natural_maximum`: `b + (a - b)`, the difference truncated. A goal
//! `depth(P) < level` is then refuted case by case, each bound below the
//! level. Where `P` reaches only itself, a mask at `.Top`, or a bound that
//! names a binder inside `P`, it is an atom. A part a fact over parameters
//! bounds, a hypothesis read before (`Reader::depth_facts`), is the atom
//! of its `depth` too, and what the fact proves of it at the part is
//! stated, at the fact's place, once the reading of that atom made it
//! (`Reader::bounded`): the term then holds the fact. A part that names
//! a binder inside `P` is `depth` of it at a value of the binder, and is
//! read so only where its bound reads to atoms that name no binder
//! inside `P` (`free_of`): every value of the binder is then below that
//! bound, so the largest of them is too.
//!
//! Time: O(the heads read), and O(the bounds the mask reaches) for a
//! `depth`.
//!
//! tidy(as_it_stands): the one reader of numbers: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::arithmetic::polynomials::add;
use crate::arithmetic::polynomials::constant;
use crate::arithmetic::polynomials::polynomial_of;
use crate::arithmetic::quotients::natural_extreme;
use crate::arithmetic::reader::Polynomial;
use crate::arithmetic::reader::Reader;
use crate::arithmetic::reader::Sort;
use crate::arithmetic::reader::StandsFor;
use crate::arithmetic::reader::Unread;
use crate::layer::Converting;
use crate::rules_only::ConstructorsForRules;
use crate::rules_only::EqualityForRules;
use crate::rules_only::KnownForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::rules_only::ValuesOfForRules;
use crate::types::judgment::{Bound, Reached};
use crate::value::{Local, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::Integer;
use luminus_terms::Known;
use luminus_terms::arithmetic::Form;

impl<'s> Converting<'_, 's> {
    /// Whether `nodes` reads a value of a type by its constructors: a
    /// `type` that is no proposition and no quotient. Two proofs of one
    /// proposition are one value, and so are two related classes, so
    /// reading their constructors would give one value two numbers.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn counts_nodes(&mut self, type_: Value) -> Result<bool, Wrong> {
        let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        if !self
            .machine
            .declaration(self.writer, node.global())
            .and_then(luminus_terms::Declaration::former)
            .is_some()
            || self.values_of(node.global()).by_constructors().is_none()
        {
            return Ok(false);
        }
        Ok(match self.class_of(type_) {
            Ok(class) => !class.proposition,
            Err(_) => false,
        })
    }

    /// `nodes(T, v)` (`language/values.md`, How it ends): one for the
    /// constructor `v` is written with and the `nodes` of each of its
    /// fields, and `n + 1` for a closed `Natural` `n`. None where the value
    /// is no `nodes`, or where it stays an atom: `T` is no `type` its
    /// constructors count (`counts_nodes`), or `v` is written with none.
    /// There is a model, the count of constructors of a closed value, so
    /// the reading is sound.
    pub(super) fn read_nodes(
        &mut self,
        reader: &mut Reader,
        value: Value,
    ) -> Result<Option<Result<Polynomial, Unread>>, Wrong> {
        let Some(node) = value.as_it_stands().member_applied(self.machine.region()) else {
            return Ok(None);
        };
        let (Some(Known::Nodes { .. }), Some(arguments)) =
            (self.known_name(node.global()), node.arguments())
        else {
            return Ok(None);
        };
        let at = |check: &mut Self, position: u32| {
            check
                .machine
                .region()
                .argument(arguments, position)
                .ok_or(Wrong::malformed())
        };
        if arguments.count() != 2 {
            return Ok(None);
        }
        let (of, counted) = (at(self, 0)?, at(self, 1)?);
        if !self.counts_nodes(of)? {
            return Ok(None);
        }
        let counted = self.weak_head(counted)?;
        if self.machine.flexible(counted).is_some() {
            return Ok(Some(Err(Unread)));
        }
        let nodes_of = |check: &mut Self, type_, value| {
            let run = check.values(&[type_, value]);
            check.machine.member_at(check.writer, node.at(Some(run)))
        };
        // A closed number, or one more than a value, read in one step.
        let layer = self.machine.layer(self.writer, counted);
        if layer.of().is_some() {
            let mut read = constant(Integer::from_natural(layer.closed()));
            let rest = match layer.rest() {
                None => constant(Integer::ONE),
                Some(rest) => {
                    let part = nodes_of(self, of, rest)?;
                    match self.nested(|check| check.read_number(reader, part, Sort::Natural))? {
                        Ok(rest) => rest,
                        Err(unread) => return Ok(Some(Err(unread))),
                    }
                }
            };
            add(&mut read, rest, &Integer::ONE);
            return Ok(Some(Ok(read)));
        }
        let Some((number, fields)) = self.machine.taken(self.writer, counted)? else {
            return Ok(None);
        };
        let Some(former) = self
            .weak_head(of)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let constructors = self
            .machine
            .constructor_mentions(self.writer, former.mention());
        let constructor = *number.item(&constructors).ok_or(Wrong::malformed())?;
        let mut read = constant(Integer::ONE);
        if let (Some(mut telescope), _) = self.fields_of(former, constructor)? {
            for position in 0..fields.count() {
                let field_type = self.parameter(&telescope)?;
                let field = self
                    .machine
                    .region()
                    .argument(fields, position)
                    .ok_or(Wrong::malformed())?;
                self.give(&mut telescope, field)?;
                let part = nodes_of(self, field_type, field)?;
                match self.nested(|check| check.read_number(reader, part, Sort::Natural))? {
                    Ok(part) => add(&mut read, part, &Integer::ONE),
                    Err(unread) => return Ok(Some(Err(unread))),
                }
            }
        }
        Ok(Some(Ok(read)))
    }

    /// `depth(P)` (`language/proofs.md`, Depth): the largest of the
    /// bounds `P` reaches, read as nested `natural_maximum`, `0` where it
    /// reaches none; each bound a part reaches is `depth` of that part,
    /// an atom, and what a fact over parameters proves of it where one
    /// bounds it is stated once the atom is made. None where the value
    /// is no `depth`, or where it is one that stays an atom: `P` reaches
    /// only itself, a mask at `.Top`, or a bound that names a binder
    /// inside `P`, but for a part a fact bounds by a number that names
    /// none.
    pub(super) fn read_depth(
        &mut self,
        reader: &mut Reader,
        value: Value,
    ) -> Result<Option<Result<Polynomial, Unread>>, Wrong> {
        let Some(node) = value.as_it_stands().member_applied(self.machine.region()) else {
            return Ok(None);
        };
        let (Some(Known::Depth { .. }), Some(arguments)) =
            (self.known_name(node.global()), node.arguments())
        else {
            return Ok(None);
        };
        if arguments.count() != 1 {
            return Ok(None);
        }
        let of = self
            .machine
            .region()
            .argument(arguments, 0)
            .ok_or(Wrong::malformed())?;
        let Reached { bounds, inside } = match self.reach_of(of, &reader.depth_facts) {
            Ok(Some(reached)) => reached,
            // A bound under a binder of `P`: an atom, and still a `depth`.
            Ok(None) => {
                reader.reading.depth = true;
                return Ok(None);
            }
            Err(luminus_rules_block_in_work::run::Refusal::Stuck(_)) => {
                return Ok(Some(Err(Unread)));
            }
            Err(
                luminus_rules_block_in_work::run::Refusal::Wrong(wrong)
                | luminus_rules_block_in_work::run::Refusal::Differs(wrong, _),
            ) => return Err(wrong),
        };
        reader.reading.depth = true;
        let mut largest: Option<Form> = None;
        for bound in bounds {
            let read = match bound {
                Bound::Top => return Ok(None),
                Bound::Number(number) => {
                    self.nested(|check| check.read_number(reader, number, Sort::Natural))?
                }
                Bound::Part(part) | Bound::Bounded { part, .. } => {
                    let one = self.machine.region().argument(arguments, 0);
                    if bounds_itself(self, one, part)? {
                        if let Bound::Bounded { fact, proved, .. } = bound {
                            let source =
                                *reader.depth_sources.get(fact).ok_or(Wrong::malformed())?;
                            if !reader.bounded.contains(&(reader.level, proved, source)) {
                                reader.bounded.push((reader.level, proved, source));
                            }
                        }
                        return Ok(None);
                    }
                    // A part that names a binder inside `P` is `depth` of
                    // it at a value of the binder, which is no more than
                    // the bound its fact proves, where that bound names
                    // no binder inside `P`: the largest over every value.
                    if let Bound::Bounded { bound: higher, .. } = bound
                        && self.may_name_any(part, &inside)?
                    {
                        match self.nested(|check| check.free_of(reader, higher, &inside))? {
                            Ok(true) => {}
                            Ok(false) => return Ok(None),
                            Err(unread) => return Ok(Some(Err(unread))),
                        }
                    }
                    let run = self.values(&[part]);
                    let part_depth = self.machine.member_at(self.writer, node.at(Some(run)))?;
                    self.nested(|check| check.read_number(reader, part_depth, Sort::Natural))?
                }
            };
            let read = match read {
                Ok(read) => reader.form(read),
                Err(unread) => return Ok(Some(Err(unread))),
            };
            largest = Some(match largest {
                None => read,
                Some(before) => natural_extreme(reader, false, before, read),
            });
        }
        Ok(Some(Ok(match largest {
            None => Polynomial::default(),
            Some(largest) => polynomial_of(reader, &largest),
        })))
    }

    /// Whether a number, read, is over atoms that name none of `locals`:
    /// an unknown a call stands for, or a product, is not. O(the terms
    /// of the number read, and a walk of each atom for each local).
    fn free_of(
        &mut self,
        reader: &mut Reader,
        number: Value,
        locals: &[Local],
    ) -> Result<Result<bool, Unread>, Wrong> {
        let read = match self.read_number(reader, number, Sort::Natural)? {
            Ok(read) => read,
            Err(unread) => return Ok(Err(unread)),
        };
        for unknown in read.keys().flatten() {
            let atom = match reader.reading.unknowns.get(*unknown as usize) {
                Some(
                    StandsFor::Natural(atom)
                    | StandsFor::Above(atom)
                    | StandsFor::Below(atom)
                    | StandsFor::Fraction(atom),
                ) => *atom,
                Some(StandsFor::Made | StandsFor::Product(_)) | None => return Ok(Ok(false)),
            };
            if self.may_name_any(atom, locals)? {
                return Ok(Ok(false));
            }
        }
        Ok(Ok(true))
    }
}

/// Whether a part `P` reaches is `P` itself, so that `depth(P)` is an
/// atom.
fn bounds_itself<'s>(
    check: &mut Converting<'_, 's>,
    of: Option<Value>,
    part: Value,
) -> Result<bool, Wrong> {
    let of = of.ok_or(Wrong::malformed())?;
    let of = check.weak_head(of)?;
    check.converts_as_it_stands(of, part)
}
