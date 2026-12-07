//! The comparisons a check owes: each one conversion left blocked that a
//! rule or a question went on past.
//!
//! A rule that waits on a comparison (`Waiting`) goes on once its driver
//! solved what it could from the pairs, and a question that compared on
//! the way (`Fitted`) gives its answer then. Where the rules, asking the
//! pairs again, still find them blocked, the walk goes on as if the two
//! were one, and the comparison is **owed**: a row of the check, with
//! where the driver stood (`Check::at`). A comparison the rules keep for
//! themselves is owed the same way: a value a node states that waits on
//! an entry (`Check::stated_value`), and one the driver of a finished
//! term leaves blocked reading a term written back (`read_at`, `written_back`).
//!
//! A row is discharged in one way: the rules ask the comparison again and
//! conversion answers equal (`Check::owed_asked`, `Fitted::answered`). An
//! attempt given up takes back the rows made since and the discharges
//! since, as it takes back what was solved. No function takes a verdict
//! from whoever drives the rules, and none marks a row discharged on its
//! word. A comparison answered apart is refused where it is asked, and
//! its row stays owed. Where the block ends (`Check::block_ends`), the
//! rules ask each row still owed once more, whole, two calls of one
//! definition compared by their arguments (`Check::at_last`), and a row
//! that is not equal then refuses the block (`Unmet`), with where it was
//! asked, so the block is admitted only where every comparison the walk
//! went on past was found equal by conversion itself.
//!
//! An entry given a value whose rules asked of classes what waited on
//! an unknown is owed the same way (`recheck_at_end`): where the block
//! ends its value is checked again, every unknown known, and one that
//! does not stand refuses the block.
//!
//! Which unknown a row waits on, and when to ask it again, is the
//! driver's search: it holds a handle (`Owed`) on the list of the unknown
//! it waits on, and asks the row again when that one is solved
//! (`luminus_checker_unification`, `unify.rs`). A driver that never asks a row again
//! leaves it owed, and the block is refused where it ends. This is the
//! constraint store of Agda (`Agda.TypeChecking.Constraints`): a
//! constraint postponed stays in the state until it is solved, and a
//! definition with one left is not accepted.
//!
//! Time: O(1) to owe a row, to discharge it and to tell it; an attempt
//! given up takes back each row made and each discharge since in O(1).
//! The end of the block asks each row still owed once, O(its
//! comparison), and passes over the others in O(1) each. Space: one row
//! for each comparison owed in the block, and one entry for each
//! discharge while an attempt is open.

use luminus_rules_conversion::layer::ConversionReads;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::UndecidedForRules;
use luminus_structures::Part;
use luminus_terms::Unknown;

use crate::kernel::layer::Typing;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::Fitted;
use crate::value::Value;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::layer::Aside;
use luminus_rules_conversion::undecided::Comparison;
use luminus_rules_conversion::undecided::Conversion;

/// The rows a check owes (the top of the module).
#[derive(Default)]
pub(in crate::kernel) struct Owing {
    rows: Vec<Row>,
    /// The rows discharged while an attempt is open, in the order
    /// discharged: giving it up owes each again.
    discharged: Vec<u32>,
    /// The rows the rules made for themselves since the driver last took
    /// them (`Check::take_owed`).
    told: Vec<OwedMade>,
    /// The entries given a value whose rules asked of classes what waited
    /// on an unknown then, with where the driver stood: each is checked
    /// again where the block ends (`recheck_at_end`).
    rechecks: Vec<(Unknown, Spot)>,
    /// How many marks are open on the rows: a discharge while one is is
    /// kept to take back, and forgotten once none is.
    marks: u32,
}

/// A comparison owed, with where the driver stood when it was owed.
struct Row {
    comparison: Comparison,
    spot: Spot,
    owed: bool,
}

/// Where the rows stood at a checkpoint, moved into the one `back` that
/// comes back to it.
#[derive(Debug)]
#[must_use]
pub(in crate::kernel) struct OwingMark {
    rows: usize,
    discharged: usize,
    told: usize,
    rechecks: usize,
}

/// Giving up a mark owes again, newest first, each row discharged since,
/// and drops the rows made since. O(1) to mark and to keep; going back
/// O(the rows made and discharged since).
impl Part for Owing {
    type Mark = OwingMark;

    fn mark(&mut self) -> OwingMark {
        let Self {
            rows,
            discharged,
            told,
            rechecks,
            marks,
        } = self;
        *marks += 1;
        OwingMark {
            rows: rows.len(),
            discharged: discharged.len(),
            told: told.len(),
            rechecks: rechecks.len(),
        }
    }

    fn keep(&mut self, _: OwingMark) {
        self.marks -= 1;
        self.settled();
    }

    fn back(&mut self, mark: OwingMark) {
        self.marks -= 1;
        for index in self.discharged.drain(mark.discharged..).rev() {
            if let Some(row) = self.rows.get_mut(index as usize) {
                row.owed = true;
            }
        }
        self.rows.truncate(mark.rows);
        self.told.truncate(mark.told);
        self.rechecks.truncate(mark.rechecks);
        self.settled();
    }
}

impl Owing {
    /// Forgets the discharges once no mark is open: no attempt can take
    /// them back.
    fn settled(&mut self) {
        if self.marks == 0 {
            self.discharged.clear();
        }
    }
}

/// A handle on a comparison owed, for the driver to ask it again
/// (`Check::owed_asked`). Only the rules make one.
#[derive(Clone, Copy, Debug)]
pub struct Owed {
    index: u32,
    comparison: Comparison,
    waits_on: Option<Unknown>,
}

impl Owed {
    pub(super) fn index(&self) -> u32 {
        self.index
    }

    /// The comparison owed, which is asked again where it was asked
    /// (`Check::where_asked`).
    #[must_use]
    pub fn comparison(&self) -> Comparison {
        self.comparison
    }

    /// The unknown the first pair left blocked waited on, where the
    /// rules last asked it.
    #[must_use]
    pub fn waits_on(&self) -> Option<Unknown> {
        self.waits_on
    }
}

/// A comparison the rules owe for themselves, told to the driver
/// (`Check::take_owed`): it is asked again once `on` is given its value,
/// or at once where it is none. `entry` is the entry written in the
/// place of a value a node states, which the comparison makes one with
/// that value.
#[derive(Clone, Copy, Debug)]
pub struct OwedMade {
    pub owed: Owed,
    pub on: Option<Unknown>,
    pub entry: Option<Unknown>,
}

/// A comparison still owed where the block ends that is not equal then:
/// the two types, where the driver stood when it was owed, and why.
#[derive(Clone, Copy, Debug)]
pub struct Unmet {
    pub found: Value,
    pub expected: Value,
    pub spot: Spot,
    pub reason: Wrong,
}

impl<'s> Typing<'_, 's> {
    /// Owes a comparison, whose pairs left blocked first wait on
    /// `waits_on`. O(1).
    pub(crate) fn owe(&mut self, comparison: Comparison, waits_on: Option<Unknown>) -> Owed {
        let spot = self.work.driver_spot();
        let owing = self.kept.owing_mut();
        let index = u32::try_from(owing.rows.len()).unwrap_or(u32::MAX);
        owing.rows.push(Row {
            comparison,
            spot,
            owed: true,
        });
        Owed {
            index,
            comparison,
            waits_on,
        }
    }

    /// Owes a comparison the rules keep for themselves, and tells the
    /// driver to ask it again once `on` is given (`take_owed`). O(1).
    pub(in crate::kernel) fn owe_told(
        &mut self,
        comparison: Comparison,
        on: Option<Unknown>,
        entry: Option<Unknown>,
    ) {
        let owed = self.owe(comparison, on);
        self.kept
            .owing_mut()
            .told
            .push(OwedMade { owed, on, entry });
    }

    /// The row a handle names, as the rules last told it.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was made in an attempt given up, or names no
    /// row of this check.
    fn owed_row(&self, owed: &Owed) -> Result<u32, Wrong> {
        self.work.alive(owed.comparison.attempt())?;
        match self.kept.owing().rows.get(owed.index as usize) {
            Some(row) if row.comparison == owed.comparison => Ok(owed.index),
            _ => Err(Wrong::Misplaced),
        }
    }

    /// Asks a row owed again, whole, where it was asked: the refinement
    /// it was asked under must be in force (`Check::where_asked`). Where
    /// conversion finds it equal the row is discharged and the answer
    /// waits on nothing; where it is blocked, the answer holds the pairs,
    /// which the asker goes on from as from any question
    /// (`Fitted::answered`), and they answer for this row. O(the
    /// comparison).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the handle names no row of this check, its
    /// attempt was given up or its refinement is not in force; `Mismatch`
    /// or `Level` where the two are apart, and the row stays owed.
    pub fn owed_asked(&mut self, owed: Owed) -> Result<Fitted<()>, Refusal> {
        let row = self.owed_row(&owed)?;
        let comparison = owed.comparison;
        if !self.in_force(comparison.refined()) {
            return Err(Wrong::Misplaced.into());
        }
        let (found, expected) = (comparison.found(), comparison.expected());
        let compared = match comparison.fit() {
            true => self.fit_or_waits(found, expected)?,
            false => {
                let levels = self.conversion.levels_mark();
                let asked = self.converting().comparison_to_be_one(found, expected);
                match self.converting().conversion(found, expected)? {
                    Conversion::Blocked(blocked) => Compared::Waits(blocked, asked),
                    answer @ (Conversion::Equal | Conversion::Apart(_)) => {
                        let refused = self.conversion.levels_refused_since(levels);
                        self.converting().fitted_after(asked, answer, refused)?;
                        Compared::Holds
                    }
                }
            }
        };
        match compared {
            Compared::Holds => {
                self.kept.owing_mut().discharge(row);
                Ok(Fitted::of_row((), None, row))
            }
            Compared::Waits(blocked, asked) => Ok(Fitted::of_row((), Some((blocked, asked)), row)),
        }
    }

    /// Whether a row is still owed. O(1).
    #[must_use]
    pub fn still_owed(&self, owed: &Owed) -> bool {
        self.owed_row(owed)
            .is_ok_and(|index| self.kept.owing().rows[index as usize].owed)
    }

    /// The comparisons the rules owed for themselves since this was last
    /// asked, in the order owed: whoever drives asks each again once what
    /// it waits on is given. An attempt given up takes back those it
    /// owed. O(1) beside the list.
    pub fn take_owed(&mut self) -> Vec<OwedMade> {
        std::mem::take(&mut self.kept.owing_mut().told)
    }

    /// Checks the value given to an entry again where the block ends:
    /// what its rules ask of classes waited on an unknown where it was
    /// given, and every unknown is known there. The value stands in the
    /// block, so what it owes is owed, as a comparison left blocked is.
    /// O(1).
    pub(in crate::kernel) fn recheck_at_end(&mut self, unknown: Unknown) {
        let spot = self.work.driver_spot();
        self.kept.owing_mut().rechecks.push((unknown, spot));
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait OwedForRules<'s> {
    /// Asks each row still owed once more, whole, under the refinement
    /// it was asked under, two calls of one definition compared by their
    /// arguments: the first that is not equal, where one is. O(the rows,
    /// and the comparison of each still owed).
    ///
    /// # Errors
    ///
    /// The first row not equal.
    fn owed_at_end(&mut self) -> Result<(), Unmet>;
}

impl<'s> OwedForRules<'s> for Typing<'_, 's> {
    fn owed_at_end(&mut self) -> Result<(), Unmet> {
        for index in 0..self.kept.owing().rows.len() {
            let row = &self.kept.owing().rows[index];
            if !row.owed {
                continue;
            }
            let (comparison, spot) = (row.comparison, row.spot);
            let (found, expected) = (comparison.found(), comparison.expected());
            let around = self.conversion.comparing_at_last(true);
            let levels = self.conversion.levels_mark();
            let answer = self.refined_as(comparison.refined(), |check| match comparison.fit() {
                true => check.converting().conversion_fit(found, expected),
                false => check.converting().conversion(found, expected),
            });
            self.conversion.comparing_at_last(around);
            let reason = match answer {
                Ok(Conversion::Equal) => continue,
                Ok(Conversion::Apart(_)) if self.conversion.levels_refused_since(levels) => {
                    Wrong::Level
                }
                Ok(_) => Wrong::Mismatch,
                Err(wrong) => wrong,
            };
            return Err(Unmet {
                found,
                expected,
                spot,
                reason,
            });
        }
        for index in 0..self.kept.owing().rechecks.len() {
            let (unknown, spot) = self.kept.owing().rechecks[index];
            let Some(value) = luminus_terms::Read::solution(self.writer, unknown) else {
                continue;
            };
            let luminus_rules_block_in_work::entries::Entry::Of {
                type_,
                environment,
                refined,
            } = self.entries.row(unknown)
            else {
                continue;
            };
            let reason =
                match self.refined_as(refined, |check| check.shown(value, environment, type_)) {
                    Ok(None) => continue,
                    Ok(Some(_)) | Err(Refusal::Stuck(_)) => {
                        Wrong::Given(luminus_rules_block_in_work::run::Given::Type)
                    }
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => wrong,
                };
            return Err(Unmet {
                found: type_,
                expected: type_,
                spot,
                reason,
            });
        }
        Ok(())
    }
}

impl Owing {
    /// Discharges a row: conversion found the comparison equal. O(1).
    pub(super) fn discharge(&mut self, index: u32) {
        let owing = self;
        if let Some(row) = owing.rows.get_mut(index as usize)
            && row.owed
        {
            row.owed = false;
            if owing.marks > 0 {
                owing.discharged.push(index);
            }
        }
    }

    /// The handle on a row, its first pair left blocked waiting on
    /// `waits_on`.
    pub(super) fn owed_handle(&self, index: u32, waits_on: Option<Unknown>) -> Option<Owed> {
        let row = self.rows.get(index as usize)?;
        Some(Owed {
            index,
            comparison: row.comparison,
            waits_on,
        })
    }
}
