//! Values as the engine holds them.
//!
//! A type the engine holds (an answer, what a fact holds, a question)
//! gives itself a `ValueId`, a word it can be read back from. Equal values
//! give one word: a type that is more than a word interns itself. So the
//! engine compares two values by their words, and never knows their types.

use std::hash::Hash;

/// A value, as the engine holds it. It has equality and no order: the
/// word of an interned value is numbered by the order of the steps, so an
/// order of words could differ between runs.
///
/// ```compile_fail,E0369
/// let _ = luminus_rules::ValueId(1) < luminus_rules::ValueId(2);
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ValueId(pub u64);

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

impl Value for u32 {
    fn id(self) -> ValueId {
        ValueId(u64::from(self))
    }
    fn of(id: ValueId) -> u32 {
        u32::try_from(id.0).expect("a u32 was given")
    }
}

impl Value for () {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) {}
}

impl Value for bool {
    fn id(self) -> ValueId {
        ValueId(u64::from(self))
    }
    fn of(id: ValueId) -> bool {
        id.0 != 0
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
        ValueId(self.0)
    }
    fn of(id: ValueId) -> Cell {
        Cell(id.0)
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
