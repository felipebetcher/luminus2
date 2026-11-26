//! What the store reads of a language (`Engine.v`, `language`): a
//! value's shape, the imitation's rebuild, the measure every walk down a
//! value ends on, the order by structure of values and heads, which holes
//! a maker described and which a rule decides, and each fact's join.
//!
//! The store is generic over it. Each method is one of a listing's erased
//! reads (`luminus_rules::engine::Rules`: `shape`, `hole_value`,
//! `with_parts`, `depth`, `compare_values`, `compare_heads`, `fact_join`)
//! or what the engine's names of holes say; the reference's terms give it
//! for the store's test.
//!
//! Time and space: what the language's own functions cost.

use std::cmp::Ordering;
use std::fmt::Debug;
use std::hash::Hash;

/// What the holes read of a value (`Engine.v`, `shape`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Shape<H, X> {
    /// The value is this hole.
    Hole(X),
    /// A head over the parts pushed: two values of one head over as many
    /// parts are one exactly where their parts are one.
    Head(H),
    /// A head over the parts pushed that the language makes from the
    /// value, under which no hole is (`luminus_rules::Shape::Leaf`): it is
    /// met as a head, and two leaves are one exactly where their parts
    /// are the same values, each a leaf or a head of no part that the
    /// language keeps one value for. No walk goes down its parts: no hole
    /// lies there, and no cycle, since a class at rest that holds a leaf
    /// moves only to the classes of the leaf's parts, each a leaf lower or
    /// a head of no part.
    Leaf(H),
    /// A value only the language's equation compares.
    Other,
    /// A value whose head waits on a hole: the language's equation tells
    /// the hole its head once it has one.
    Waits,
}

/// The language the store reads. Every datum has equality and a hash and
/// no order: an order is `compare_values` or `compare_heads`.
pub(crate) trait Language {
    type Value: Copy + Eq + Hash + Debug;
    type Head: Copy + Eq + Hash + Debug;
    type Hole: Copy + Eq + Hash + Debug;
    type Fact: Copy + Eq + Hash + Debug;

    /// What the holes read of `value`, its parts pushed on `parts` where
    /// it is a head over them.
    fn shape(
        &self,
        value: Self::Value,
        parts: &mut Vec<Self::Value>,
    ) -> Shape<Self::Head, Self::Hole>;
    /// The value that is `hole`.
    fn hole_value(&self, hole: Self::Hole) -> Self::Value;
    /// `head` over `parts`.
    fn with_parts(&self, head: Self::Head, parts: &[Self::Value]) -> Self::Value;
    /// What two values of `head` share (`head_key`): two of one key are
    /// taken apart and compared by the language's equation; of two keys,
    /// never one.
    fn head_key(&self, head: Self::Head) -> Self::Head;
    /// The head of `hole`'s imitation at the key `key` (`own_head`).
    fn own_head(&self, hole: Self::Hole, key: Self::Head) -> Self::Head;
    /// How deep `value` goes: each of its parts lies below it.
    fn depth(&self, value: Self::Value) -> u32;
    /// Two values by the order by structure.
    fn compare_values(&self, one: Self::Value, other: Self::Value) -> Ordering;
    /// Two heads by the order by structure.
    fn compare_heads(&self, one: Self::Head, other: Self::Head) -> Ordering;
    /// Whether `hole`'s rule alone decides it.
    fn decides(&self, hole: Self::Hole) -> bool;
    /// Whether a maker described `hole` and its rule does not decide it:
    /// neither a decided hole nor a part of an imitation.
    fn opened(&self, hole: Self::Hole) -> bool;
    /// Two values of `fact`, in no order; `None` refuses.
    fn fact_join(
        &self,
        fact: Self::Fact,
        one: Self::Value,
        other: Self::Value,
    ) -> Option<Self::Value>;
}

/// Of two values, the one the order by structure puts first.
pub(crate) fn least_of<L: Language>(language: &L, one: L::Value, other: L::Value) -> L::Value {
    if language.compare_values(other, one) == Ordering::Less {
        other
    } else {
        one
    }
}

/// The imitation of `hole` at `key` over `parts` (`imitation`): the
/// hole's own head of that key, rebuilt over them.
pub(crate) fn imitation<L: Language>(
    language: &L,
    hole: L::Hole,
    key: L::Head,
    parts: &[L::Value],
) -> L::Value {
    language.with_parts(language.own_head(hole, key), parts)
}
