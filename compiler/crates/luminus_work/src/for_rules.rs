//! What the layer of work offers the layers of the rules above it and
//! no one else: each method is the method of the same name of
//! `Work`, which is private to this crate. `luminus_rules` does not
//! re-export this trait, so whoever drives the rules, which depends on
//! `luminus_rules` alone, cannot name it, and calls of the layer only
//! what is public on it: the rules a driver runs and the reads that
//! make nothing.
//!
//! Time and space: those of each method.

#![allow(clippy::too_many_arguments)]

use crate::builder::Writer;
use crate::entries::Entries;
use crate::evaluate::State;
use crate::layer::Identity;
use crate::layer::{Ledger, Work};
use crate::run::{Limits, Spot, Wrong};
use crate::stated::{RowsInForce, StatedRow};
use crate::value::Region;
use luminus_terms::Site;

/// What the layer of work offers the layers above it.
pub trait WorkForRules<'s> {
    /// The layer itself, read.
    fn work_for_rules(&self) -> &Work<'s>;
    /// The layer itself.
    fn work_for_rules_mut(&mut self) -> &mut Work<'s>;

    /// The writer of the block in work, read.
    fn work<'a>(&'a self) -> &'a Writer<'s>
    where
        's: 'a,
    {
        &WorkForRules::work_for_rules(self).work
    }
    /// The writer of the block in work.
    fn work_mut<'a>(&'a mut self) -> &'a mut Writer<'s>
    where
        's: 'a,
    {
        &mut WorkForRules::work_for_rules_mut(self).work
    }
    /// The machine of evaluation and the region, read.
    fn state<'a>(&'a self) -> &'a State<'s>
    where
        's: 'a,
    {
        &WorkForRules::work_for_rules(self).state
    }
    /// The machine of evaluation and the region.
    fn state_mut<'a>(&'a mut self) -> &'a mut State<'s>
    where
        's: 'a,
    {
        &mut WorkForRules::work_for_rules_mut(self).state
    }
    /// The open entries of the block in work, read.
    fn entries<'a>(&'a self) -> &'a Entries
    where
        's: 'a,
    {
        &WorkForRules::work_for_rules(self).ledger.entries
    }
    /// The open entries of the block in work.
    fn entries_mut<'a>(&'a mut self) -> &'a mut Entries
    where
        's: 'a,
    {
        &mut WorkForRules::work_for_rules_mut(self).ledger.entries
    }
    /// The writer of the block in work, read, beside the machine of
    /// evaluation, for a question of the machine that reads the block.
    fn state_and_work<'a>(&'a mut self) -> (&'a mut State<'s>, &'a Writer<'s>)
    where
        's: 'a,
    {
        let layer = WorkForRules::work_for_rules_mut(self);
        (&mut layer.state, &layer.work)
    }

    /// The writer, the machine and the ledger, each lent on its own, for
    /// a view of a layer above (`luminus_conversion`, `ConversionView`).
    #[inline]
    fn work_parts<'a>(&'a mut self) -> (&'a mut Writer<'s>, &'a mut State<'s>, &'a mut Ledger<'s>)
    where
        's: 'a,
    {
        let layer = WorkForRules::work_for_rules_mut(self);
        (&mut layer.work, &mut layer.state, &mut layer.ledger)
    }

    // layer.rs
    fn new(
        region: Region,
        limits: Limits,
        in_force: crate::rules_in_force::InForceForBlock<'s>,
    ) -> Self
    where
        Self: Sized;
    fn over(
        builder: luminus_terms::TermBuilder<'s>,
        region: Region,
        limits: Limits,
        in_force: crate::rules_in_force::InForceForBlock<'s>,
    ) -> Self
    where
        Self: Sized;
    fn attempts(&self) -> u32 {
        WorkForRules::work_for_rules(self).attempts()
    }
    fn attempt_now(&self) -> u32 {
        WorkForRules::work_for_rules(self).attempt_now()
    }
    fn innermost_attempt_is_a_part(&mut self) {
        WorkForRules::work_for_rules_mut(self).innermost_attempt_is_a_part();
    }
    fn may_take_back(&self, member: luminus_terms::Member) -> bool {
        WorkForRules::work_for_rules(self).may_take_back(member)
    }
    fn identity(&self) -> Identity {
        WorkForRules::work_for_rules(self).identity()
    }
    fn alive(&self, serial: u32) -> Result<(), Wrong> {
        WorkForRules::work_for_rules(self).alive(serial)
    }
    fn stated_row(
        &mut self,
        row: StatedRow,
    ) -> Result<
        Option<(
            &'s std::sync::Arc<luminus_terms::Block>,
            luminus_terms::Member,
        )>,
        crate::run::Wrong,
    > {
        WorkForRules::work_for_rules_mut(self).stated_row(row)
    }
    fn rows_asked_since(&mut self) -> Vec<StatedRow> {
        WorkForRules::work_for_rules_mut(self).rows_asked_since()
    }
    fn rows_stated(&self) -> &RowsInForce<'s> {
        WorkForRules::work_for_rules(self).rows_stated()
    }
    fn rules_of_computation(&self) -> crate::rules_in_force::InForce<'s> {
        WorkForRules::work_for_rules(self).rules_of_computation()
    }
    fn evaluating<T>(&mut self, ask: impl FnOnce(&mut State<'s>, &Writer<'s>) -> T) -> T {
        WorkForRules::work_for_rules_mut(self).evaluating(ask)
    }
    fn driver_spot(&self) -> Spot {
        WorkForRules::work_for_rules(self).driver_spot()
    }
    fn stand_at(&mut self, spot: Spot) {
        WorkForRules::work_for_rules_mut(self).stand_at(spot)
    }
    fn site_made(&mut self, site: Site) {
        WorkForRules::work_for_rules_mut(self).site_made(site)
    }
}

impl<'s> WorkForRules<'s> for Work<'s> {
    #[inline]
    fn work_for_rules(&self) -> &Work<'s> {
        self
    }
    #[inline]
    fn work_for_rules_mut(&mut self) -> &mut Work<'s> {
        self
    }
    fn new(
        region: Region,
        limits: Limits,
        in_force: crate::rules_in_force::InForceForBlock<'s>,
    ) -> Self {
        Work::new(region, limits, in_force)
    }
    fn over(
        builder: luminus_terms::TermBuilder<'s>,
        region: Region,
        limits: Limits,
        in_force: crate::rules_in_force::InForceForBlock<'s>,
    ) -> Self {
        Work::over(builder, region, limits, in_force)
    }
}
