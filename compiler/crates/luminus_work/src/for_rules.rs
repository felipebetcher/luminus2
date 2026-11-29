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
use crate::layer::Work;
use crate::layer::WorkMark;
use crate::run::{Limits, Spot, Wrong};
use crate::stated::{RowsInForce, StatedRow};
use crate::value::Region;
use luminus_terms::Site;

/// What the layer of work offers the layers above it.
pub trait WorkForRules<'s> {
    /// The layer itself, read.
    fn layer_for_rules(&self) -> &Work<'s>;
    /// The layer itself.
    fn layer_for_rules_mut(&mut self) -> &mut Work<'s>;

    /// The writer of the block in work, read.
    fn work<'a>(&'a self) -> &'a Writer<'s>
    where
        's: 'a,
    {
        &WorkForRules::layer_for_rules(self).work
    }
    /// The writer of the block in work.
    fn work_mut<'a>(&'a mut self) -> &'a mut Writer<'s>
    where
        's: 'a,
    {
        &mut WorkForRules::layer_for_rules_mut(self).work
    }
    /// The machine of evaluation and the region, read.
    fn state<'a>(&'a self) -> &'a State<'s>
    where
        's: 'a,
    {
        &WorkForRules::layer_for_rules(self).state
    }
    /// The machine of evaluation and the region.
    fn state_mut<'a>(&'a mut self) -> &'a mut State<'s>
    where
        's: 'a,
    {
        &mut WorkForRules::layer_for_rules_mut(self).state
    }
    /// The open entries of the block in work, read.
    fn entries<'a>(&'a self) -> &'a Entries
    where
        's: 'a,
    {
        &WorkForRules::layer_for_rules(self).entries
    }
    /// The open entries of the block in work.
    fn entries_mut<'a>(&'a mut self) -> &'a mut Entries
    where
        's: 'a,
    {
        &mut WorkForRules::layer_for_rules_mut(self).entries
    }
    /// The writer of the block in work, read, beside the machine of
    /// evaluation, for a question of the machine that reads the block.
    fn state_and_work<'a>(&'a mut self) -> (&'a mut State<'s>, &'a Writer<'s>)
    where
        's: 'a,
    {
        let layer = WorkForRules::layer_for_rules_mut(self);
        (&mut layer.state, &layer.work)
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
    fn mark(&mut self) -> WorkMark<'s> {
        WorkForRules::layer_for_rules_mut(self).mark()
    }
    fn back(&mut self, mark: WorkMark<'s>) {
        WorkForRules::layer_for_rules_mut(self).back(mark)
    }
    fn attempts(&self) -> u32 {
        WorkForRules::layer_for_rules(self).attempts()
    }
    fn attempt_now(&self) -> u32 {
        WorkForRules::layer_for_rules(self).attempt_now()
    }
    fn identity(&self) -> Identity {
        WorkForRules::layer_for_rules(self).identity()
    }
    fn finish(self) -> (Writer<'s>, Region)
    where
        Self: Sized;
    fn alive(&self, serial: u32) -> Result<(), Wrong> {
        WorkForRules::layer_for_rules(self).alive(serial)
    }
    fn stated_row(
        &mut self,
        row: StatedRow,
    ) -> Option<(
        &'s std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
    )> {
        WorkForRules::layer_for_rules_mut(self).stated_row(row)
    }
    fn rows_asked_since(&mut self) -> Vec<StatedRow> {
        WorkForRules::layer_for_rules_mut(self).rows_asked_since()
    }
    fn rows_stated(&self) -> &RowsInForce<'s> {
        WorkForRules::layer_for_rules(self).rows_stated()
    }
    fn rules_of_computation(&self) -> crate::rules_in_force::InForce<'s> {
        WorkForRules::layer_for_rules(self).rules_of_computation()
    }
    fn evaluating<T>(&mut self, ask: impl FnOnce(&mut State<'s>, &Writer<'s>) -> T) -> T {
        WorkForRules::layer_for_rules_mut(self).evaluating(ask)
    }
    fn driver_spot(&self) -> Spot {
        WorkForRules::layer_for_rules(self).driver_spot()
    }
    fn stand_at(&mut self, spot: Spot) {
        WorkForRules::layer_for_rules_mut(self).stand_at(spot)
    }
    fn site_made(&mut self, site: Site) {
        WorkForRules::layer_for_rules_mut(self).site_made(site)
    }
    fn commit(&mut self, mark: &WorkMark<'s>) {
        WorkForRules::layer_for_rules_mut(self).commit(mark)
    }
}

impl<'s> WorkForRules<'s> for Work<'s> {
    fn layer_for_rules(&self) -> &Work<'s> {
        self
    }
    fn layer_for_rules_mut(&mut self) -> &mut Work<'s> {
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
    fn finish(self) -> (Writer<'s>, Region) {
        Work::finish(self)
    }
}
