//! Values as the engine holds them.
//!
//! A type the engine holds (an answer, what a fact holds, a question)
//! gives itself a `ValueId`, a word it can be read back from. Equal values
//! give one word: a type that is more than a word interns itself. So the
//! engine compares two values by their words, and never knows their types.

use std::hash::Hash;

use luminus_structures::{Handle, Identity, InternedSet};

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

/// A type the engine can hold. It has identity (`Identity`), and need
/// have no equality: a value of the checker that waits on a hole does not.
pub trait Value: Copy + Identity + 'static {
    fn id(self) -> ValueId;
    fn of(id: ValueId) -> Self;
}

impl Value for u64 {
    fn id(self) -> ValueId {
        ValueId { word: self }
    }
    fn of(id: ValueId) -> u64 {
        id.word
    }
}

/// What a hole's class is read as at its lead (`lead`): the value told
/// first, which follows the order of the steps. A language declares it of
/// a type of its own whose form no reader of the language's rules sees,
/// only what reads it at its weak head, so a lead decides no term written
/// and no branch.
pub trait Leads: Value {}

/// A raw language, as the machine's tests write one after Machine.v, reads
/// a hole's lead as its word.
#[cfg(feature = "raw")]
impl Leads for u32 {}

/// A value whose word is 32 bits: a half of a pair. Its type says so
/// once, here, and is a `Value` by it; a value of a wider word, a `Cell`,
/// a `u64` or a pair, is no half, so a pair of it does not compile.
///
/// ```compile_fail,E0599
/// # use luminus_rules::{Cell, CellKind, Value};
/// let _ = (Cell::new(1, CellKind::Hole), 2u32).id();
/// ```
pub trait Half: Copy + Eq + Hash + 'static {
    fn half(self) -> u32;
    fn of_half(half: u32) -> Self;
}

impl<T: Half> Value for T {
    fn id(self) -> ValueId {
        ValueId {
            word: u64::from(self.half()),
        }
    }
    fn of(id: ValueId) -> T {
        T::of_half(u32::try_from(id.word).expect("the word a half gave"))
    }
}

impl Half for u32 {
    fn half(self) -> u32 {
        self
    }
    fn of_half(half: u32) -> u32 {
        half
    }
}

impl Half for () {
    fn half(self) -> u32 {
        0
    }
    fn of_half(_: u32) {}
}

impl Half for bool {
    fn half(self) -> u32 {
        u32::from(self)
    }
    fn of_half(half: u32) -> bool {
        half != 0
    }
}

/// A handle crosses to the engine as its word, which is never zero; this
/// is the one place a handle's word is read (`clippy.toml`).
#[expect(
    clippy::disallowed_methods,
    reason = "the crossing of a handle to the engine"
)]
impl<T: 'static> Half for Option<Handle<T>> {
    fn half(self) -> u32 {
        self.map_or(0, Handle::word)
    }
    fn of_half(half: u32) -> Option<Handle<T>> {
        Handle::from_word(half)
    }
}

impl<T: 'static> Half for Handle<T> {
    fn half(self) -> u32 {
        Some(self).half()
    }
    fn of_half(half: u32) -> Handle<T> {
        Option::of_half(half).expect("a handle was given")
    }
}

impl<T: 'static> Half for InternedSet<T> {
    fn half(self) -> u32 {
        self.root().half()
    }
    fn of_half(half: u32) -> InternedSet<T> {
        InternedSet::of_root(Option::of_half(half))
    }
}

/// Two halves, in one word: the first in the low half.
impl<A: Half, B: Half> Value for (A, B) {
    fn id(self) -> ValueId {
        ValueId {
            word: u64::from(self.0.half()) | u64::from(self.1.half()) << 32,
        }
    }
    fn of(id: ValueId) -> (A, B) {
        let (low, high) = (id.word & 0xffff_ffff, id.word >> 32);
        (
            A::of_half(u32::try_from(low).expect("a half")),
            B::of_half(u32::try_from(high).expect("a half")),
        )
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

    /// The cell as a hole, where it is one.
    pub fn hole(self) -> Option<Hole> {
        self.is_hole().then_some(Hole(self))
    }
}

/// A cell that is a hole: what a read of a hole's value, settled or as it
/// is, and a wait on a hole filled name, so none of them can name a cell
/// that holds nothing and wait on it for ever.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Hole(Cell);

impl Hole {
    pub fn cell(self) -> Cell {
        self.0
    }
}

impl Value for Cell {
    fn id(self) -> ValueId {
        ValueId { word: self.0 }
    }
    fn of(id: ValueId) -> Cell {
        Cell(id.word)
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
    /// The run of its rule began more waiting calls than its fuel: a
    /// limit, which only refuses.
    Spent = 7,
}

/// What a question gives: an answer, or a refusal.
pub type Answer = Result<ValueId, Refusal>;
