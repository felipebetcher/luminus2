//! The check at the layer of the writer: the layer of typing beneath. The
//! writer keeps no state of its own: what it writes it writes through
//! the rules beneath, and makes no `Typed` but by them.
//!
//! Cost: none; each method of the writer states its own.

use luminus_typing::layer::Typing;
use luminus_work::layer::{Layer, Work};

/// The check at the layer of the writer.
pub struct Writing<'s> {
    below: Typing<'s>,
}

impl<'s> Writing<'s> {
    pub(crate) fn new(below: Typing<'s>) -> Self {
        Self { below }
    }

    /// A check up to the writer that keeps no fact about levels: each it
    /// is asked holds. It writes no block that is admitted, and asks of
    /// blocks that stood (`rule_stands.rs`).
    pub(crate) fn asking(
        work: luminus_work::builder::Writer<'s>,
        region: crate::value::Region,
        limits: luminus_work::run::Limits,
    ) -> Self {
        Self::with(work, region, limits, None)
    }

    /// The layers up to the writer over the block in work, keeping the
    /// facts about levels where `keeping` is some.
    pub(crate) fn with(
        work: luminus_work::builder::Writer<'s>,
        region: crate::value::Region,
        limits: luminus_work::run::Limits,
        keeping: Option<Box<luminus_levels::Keeping<'s>>>,
    ) -> Self {
        let work = Work::new(work, region, limits);
        let converting = luminus_conversion::layer::Converting::new(work, keeping);
        let counting = luminus_count::layer::Counting::new(converting);
        Self::new(Typing::new(counting))
    }

    /// Ends the check and gives back the layer of typing.
    pub(crate) fn finish(self) -> Typing<'s> {
        self.below
    }
}

impl<'s> std::ops::Deref for Writing<'s> {
    type Target = Typing<'s>;

    fn deref(&self) -> &Typing<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for Writing<'s> {
    fn deref_mut(&mut self) -> &mut Typing<'s> {
        &mut self.below
    }
}

impl<'s> Layer<'s> for Writing<'s> {
    fn work_layer(&mut self) -> &mut Work<'s> {
        self.below.work_layer()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.work_layer().walk_stack()
    }
}

impl<'s> luminus_conversion::layer::ConvertingLayer<'s> for Writing<'s> {
    fn converting(&mut self) -> &mut luminus_conversion::layer::Converting<'s> {
        self
    }
}
