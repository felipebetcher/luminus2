//! The check at the layer of the writer: the layer of typing beneath. The
//! writer keeps no state of its own: what it writes it writes through
//! the rules beneath, and makes no `Typed` but by them.
//!
//! Cost: none; each method of the writer states its own.

use luminus_typing::for_rules::TypingForRules;
use luminus_typing::layer::Typing;
use luminus_work::layer::{Layer, Work};

/// The check at the layer of the writer.
// tidy(layer): the fifth layer of the rules, which reaches `Typing`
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
    pub(crate) fn asking(work: Work<'s>) -> Self {
        Self::with(work, None)
    }

    /// The layers up to the writer over the block in work, keeping the
    /// facts about levels where `keeping` is some.
    pub(crate) fn with(work: Work<'s>, keeping: Option<Box<luminus_levels::Keeping<'s>>>) -> Self {
        let converting = luminus_conversion::layer::new_conversion(work, keeping);
        let counting = luminus_count::layer::new_count(converting);
        Self::new(Typing::new(counting))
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

/// A rule of this layer that walks a part of its own in a bracket
/// (`Check::with_its_type`) drives it.
impl<'s> luminus_typing::brackets::Driver<'s> for Writing<'s> {
    type Mark = ();

    fn check(&mut self) -> &mut Typing<'s> {
        &mut self.below
    }

    fn attempt_marks(&mut self) {}

    fn attempt_kept(&mut self, (): ()) {}

    fn attempt_given_up(&mut self, (): ()) {}
}

impl<'s> Layer<'s> for Writing<'s> {
    fn steps(&mut self) -> luminus_work::layer::Steps<'_, 's> {
        self.below.steps()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.below.walk_stack()
    }
}

impl<'s> luminus_conversion::layer::HoldsConverting<'s> for Writing<'s> {
    #[inline]
    fn converting(&mut self) -> luminus_conversion::layer::Converting<'_, 's> {
        self.below.converting()
    }
}

impl<'s> luminus_count::layer::HoldsCounting<'s> for Writing<'s> {
    #[inline]
    fn counting(&mut self) -> luminus_count::layer::Counting<'_, 's> {
        self.below.counting()
    }
}

impl luminus_count::layer::ReadsCountKept for Writing<'_> {
    #[inline]
    fn count_kept(&self) -> &luminus_count::log::CountKept {
        self.below.count_kept()
    }
}

impl luminus_count::layer::HoldsCountKept for Writing<'_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut luminus_count::log::CountKept {
        self.below.count_kept_mut()
    }
}

impl<'s> luminus_work::layer::Ends<'s> for Writing<'s> {
    type Beneath = Typing<'s>;

    /// Ends the check and gives back the layer of typing.
    fn into_beneath(self) -> Typing<'s> {
        self.below
    }
}
