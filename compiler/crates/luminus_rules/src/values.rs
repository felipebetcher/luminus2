//! Values as the engine holds them.
//!
//! A type the engine holds (an answer, what a fact holds, a question)
//! gives itself a `ValueId`, a word it can be read back from. Equal values
//! give one word: a type that is more than a word interns itself. So the
//! engine compares two values by their words, and never knows their types.

use std::hash::Hash;

use luminus_structures::{Handle, InternedSet};

/// A value, as the engine holds it: a word that a type's `id` makes and its
/// `of` reads back. It has equality and no order, and only this crate
/// reads the word: the word of a handle is numbered by the order of the
/// steps, so an order or a sum of words could differ between runs. A
/// type made of a handle and more is made of values (`Value for (A, B)`).
///
/// ```compile_fail,E0369
/// # use luminus_rules::Value;
/// let _ = 1u32.id() < 2u32.id();
/// ```
///
/// ```compile_fail,E0616
/// # use luminus_rules::Value;
/// let _ = 1u32.id().word;
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ValueId {
    word: u64,
}

/// The word of the number `word`, as the old kernel writes it; it goes
/// with the old kernel. Elsewhere a number is a value: `word.id()`.
#[allow(non_snake_case)]
#[must_use]
pub const fn ValueId(word: u64) -> ValueId {
    ValueId { word }
}

/// A type the engine can hold.
pub trait Value: Copy + Eq + Hash + 'static {
    fn id(self) -> ValueId;
    fn of(id: ValueId) -> Self;
    /// Whether the value mentions a hole: a block's fact may hold none
    /// (`holds_no_hole`).
    fn holds_a_hole(self) -> bool {
        false
    }
}

impl Value for u64 {
    fn id(self) -> ValueId {
        ValueId { word: self }
    }
    fn of(id: ValueId) -> u64 {
        id.word
    }
}

impl Value for u32 {
    fn id(self) -> ValueId {
        ValueId {
            word: u64::from(self),
        }
    }
    fn of(id: ValueId) -> u32 {
        u32::try_from(id.word).expect("a u32 was given")
    }
}

impl Value for () {
    fn id(self) -> ValueId {
        ValueId { word: 0 }
    }
    fn of(_: ValueId) {}
}

impl Value for bool {
    fn id(self) -> ValueId {
        ValueId {
            word: u64::from(self),
        }
    }
    fn of(id: ValueId) -> bool {
        id.word != 0
    }
}

/// A handle crosses to the engine as its word, which is never zero; this
/// is the one place a handle's word is read (`clippy.toml`).
#[expect(
    clippy::disallowed_methods,
    reason = "the crossing of a handle to the engine"
)]
impl<T: 'static> Value for Option<Handle<T>> {
    fn id(self) -> ValueId {
        ValueId {
            word: self.map_or(0, |handle| u64::from(handle.word())),
        }
    }
    fn of(id: ValueId) -> Option<Handle<T>> {
        Handle::from_word(u32::try_from(id.word).expect("a handle was given"))
    }
}

impl<T: 'static> Value for Handle<T> {
    fn id(self) -> ValueId {
        Some(self).id()
    }
    fn of(id: ValueId) -> Handle<T> {
        Option::of(id).expect("a handle was given")
    }
}

impl<T: 'static> Value for InternedSet<T> {
    fn id(self) -> ValueId {
        self.root().id()
    }
    fn of(id: ValueId) -> InternedSet<T> {
        InternedSet::of_root(Option::of(id))
    }
}

/// Two values, each of a word of 32 bits: the first in the low half.
impl<A: Value, B: Value> Value for (A, B) {
    fn id(self) -> ValueId {
        let (low, high) = (self.0.id().word, self.1.id().word);
        assert!(
            low >> 32 == 0 && high >> 32 == 0,
            "each value of a pair is a word of 32 bits"
        );
        ValueId {
            word: low | high << 32,
        }
    }
    fn of(id: ValueId) -> (A, B) {
        (
            A::of(ValueId {
                word: id.word & 0xffff_ffff,
            }),
            B::of(ValueId {
                word: id.word >> 32,
            }),
        )
    }
    fn holds_a_hole(self) -> bool {
        self.0.holds_a_hole() || self.1.holds_a_hole()
    }
}

/// A cell the engine made: a hole, filled once, or a name, an identity
/// that holds nothing. Which it is is in its word, so it is known without
/// asking the engine.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cell(u64);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CellKind {
    Hole,
    Name,
}

impl Cell {
    pub fn new(index: usize, kind: CellKind) -> Cell {
        Cell((index as u64) << 1 | u64::from(kind == CellKind::Hole))
    }

    pub fn index(self) -> usize {
        (self.0 >> 1) as usize
    }

    pub fn kind(self) -> CellKind {
        if self.0 & 1 == 1 {
            CellKind::Hole
        } else {
            CellKind::Name
        }
    }

    pub fn is_hole(self) -> bool {
        self.kind() == CellKind::Hole
    }
}

impl Value for Cell {
    fn id(self) -> ValueId {
        ValueId { word: self.0 }
    }
    fn of(id: ValueId) -> Cell {
        Cell(id.word)
    }
    fn holds_a_hole(self) -> bool {
        self.is_hole()
    }
}

/// Why a question was not answered: data its rule gives, or one of the
/// engine's reasons.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Refusal {
    Data(ValueId),
    Reason(Reason),
}

/// The engine's reasons for refusing, numbered as Design.v numbers them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reason {
    /// No variable open at that level.
    NoEntry = 1,
    /// The attempt's body met a conflict.
    Conflicted = 2,
    /// A refinement of what is already known.
    AlreadyKnown = 3,
    /// A question that asks itself and assumes nothing.
    AsksItself = 4,
    /// A question of a later stage is chosen, not asked.
    LaterStage = 5,
    /// An answer its question does not admit.
    NotAdmitted = 6,
}

/// What a question gives: an answer, or a refusal.
pub type Answer = Result<ValueId, Refusal>;
