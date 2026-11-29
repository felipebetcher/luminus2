//! What the layer of the writer offers the layers of the rules above it and
//! no one else: each method is the method of the same name of
//! `Writing`, which is private to this crate. `luminus_rules` does not
//! re-export this trait, so whoever drives the rules, which depends on
//! `luminus_rules` alone, cannot name it, and calls of the layer only
//! what is public on it: the rules a driver runs and the reads that
//! make nothing.
//!
//! Time and space: those of each method.

#![allow(clippy::too_many_arguments)]

use crate::layer::Writing;
use luminus_typing::layer::Typing;
use luminus_work::layer::Work;

/// What the layer of the writer offers the layers above it.
pub trait WritingForRules<'s> {
    /// The layer itself, read.
    fn layer_for_rules(&self) -> &Writing<'s>;
    /// The layer itself.
    fn layer_for_rules_mut(&mut self) -> &mut Writing<'s>;

    // layer.rs
    fn new(below: Typing<'s>) -> Self
    where
        Self: Sized;
    fn with(work: Work<'s>, keeping: Option<Box<luminus_levels::Keeping<'s>>>) -> Self
    where
        Self: Sized;
    fn finish(self) -> Typing<'s>
    where
        Self: Sized;
}

impl<'s> WritingForRules<'s> for Writing<'s> {
    fn layer_for_rules(&self) -> &Writing<'s> {
        self
    }
    fn layer_for_rules_mut(&mut self) -> &mut Writing<'s> {
        self
    }
    fn new(below: Typing<'s>) -> Self {
        Writing::new(below)
    }
    fn with(work: Work<'s>, keeping: Option<Box<luminus_levels::Keeping<'s>>>) -> Self {
        Writing::with(work, keeping)
    }
    fn finish(self) -> Typing<'s> {
        Writing::finish(self)
    }
}
