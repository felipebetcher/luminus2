//! The engine's crossing: what `luminus_machine` alone reads and makes,
//! and no rule. A rule's code that names this module is refused by
//! `clippy.toml` (the functions that make what a rule must not) and by the
//! structure test (`only_the_engine_names_its_crossing`).
//!
//! The engine holds every datum as an opaque word (`ValueId`), with
//! equality and no order, and reads a language only through the listing's
//! erased reads (`Rules`): the joins, the rule runs, the places, the order
//! by structure, and what the language's `Solution` says of a value. It
//! makes the holes (`hole`), the data it hands back with their kind
//! (`erased`), and its own refusal (`taken_back`).
//!
//! `scratchpad/kernel-on-machine/boundary.md` says what the engine's
//! inside fills against this.

use std::any::TypeId;

pub use crate::datum::{Answer, Making, ValueId};
pub use crate::driving::{Conflict, Met, Waited};
pub use crate::listing::{Candidate, Declared, FrameRef, Posing, Rules, Step};
pub use crate::runs::{Content, InOrder, reading};
pub use crate::verbs::{DescriptionOrder, Owned, Posed, Reply, Verb};

use crate::datum::{DecidedHole, Descriptions, Erased, Hole, Refusal, TakenBack};

/// The hole the engine numbers `number`, made as `making` says. The
/// number is the engine's, and no rule reads it.
#[must_use]
pub fn hole(number: u32, making: Making) -> Hole {
    Hole::numbered(number, making)
}

/// The engine's number of a hole, as `hole` made it.
#[must_use]
pub fn number(hole: Hole) -> u32 {
    hole.word >> 2
}

/// The engine's number of a decided hole.
#[must_use]
pub fn decided_number(hole: DecidedHole) -> u32 {
    hole.word >> 2
}

/// `write` run while the engine writes what it holds for a person (its
/// trace): there a hole is written with the engine's number.
pub fn writing<T>(write: impl FnOnce() -> T) -> T {
    crate::datum::writing(write)
}

/// The word of a fact's form, of the kind `Owned::kind`: what the trace
/// writes of the fact.
#[must_use]
pub fn form_of(fact: Owned) -> ValueId {
    fact.form
}

/// The engine's refusal (`Engine.v`, `TakenBack`).
#[must_use]
pub fn taken_back() -> Refusal {
    Refusal::TakenBack(TakenBack(()))
}

/// A datum the engine holds, handed back with its kind: a value of the
/// language's `Solution`, a head, a description.
#[must_use]
pub fn erased(kind: TypeId, word: ValueId) -> Erased {
    Erased { kind, word }
}

/// The kind and the word of a datum handed with its kind.
#[must_use]
pub fn parts_of(datum: Erased) -> (TypeId, ValueId) {
    (datum.kind, datum.word)
}

/// What the makers of holes said, as the engine reads it off its names:
/// what `Placed::place` and `Solution::part` are handed.
#[must_use]
pub fn descriptions(said: &dyn Fn(Hole) -> Erased) -> Descriptions<'_> {
    Descriptions { said }
}

/// What the engine reads for `in_order` (`Content::in_order`): the set's
/// items sorted by `contents`, the world's stores with the engine's order
/// of holes (`Contents::with_holes`), kept as an array in the world's
/// `kept`, by its word.
#[must_use]
pub fn in_order(
    order: InOrder,
    kept: &luminus_structures::Kept,
    contents: &luminus_structures::Contents<'_>,
) -> u64 {
    (order.put)(kept, order.set, contents)
}

/// Two descriptions of the kind `order` is of, by the order by structure.
#[must_use]
pub fn compare_described(
    order: DescriptionOrder,
    one: ValueId,
    other: ValueId,
    contents: &luminus_structures::Contents<'_>,
) -> std::cmp::Ordering {
    (order.compare)(one, other, contents)
}

/// The kind of description `order` is of: two kinds are ordered by where
/// the language lists them (`Rules::description_rank`).
#[must_use]
pub fn described_kind(order: DescriptionOrder) -> std::any::TypeId {
    order.kind
}
