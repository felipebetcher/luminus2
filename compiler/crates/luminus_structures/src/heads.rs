//! The heads of a reading that assumes what it is finding.
//!
//! A reading that meets again what it is reading answers by an
//! assumption, and what it finds under that assumption is provisional
//! until the reading that assumed it ends: the walk of a type that meets
//! itself again, the check of positivity that meets a definition it is
//! reading. The readings in work are a stack, and the assumption of the
//! reading at a depth of it is a head (rustc's search graph,
//! `rustc_type_ir/src/search_graph/mod.rs`, whose cycle heads are keyed by
//! their depth on the stack and kept in its entries). An answer is kept
//! only where it leaned on no head further out than its own reading:
//! that reading may yet add to it.
//!
//! `Heads` keeps the outermost head leaned on since it was last raised.
//! A table of such answers keeps one only with a `Settled`, which only
//! `Heads::leave` makes, where the reading that ends leaned on nothing
//! further out: so no answer can be kept without asking.
//!
//! Time: O(1) for each operation. Space: one word.

/// The outermost head an answer leaned on since it was last raised.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Heads {
    /// Its depth on the stack of readings; `usize::MAX` for none.
    lowest: usize,
}

/// That an answer leaned on no head further out than its reading
/// (`Heads::leave`): what a table of such answers asks to keep one.
#[derive(Debug)]
#[must_use]
pub struct Settled(());

impl Default for Heads {
    fn default() -> Self {
        Self::new()
    }
}

impl Heads {
    /// No head leaned on.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { lowest: usize::MAX }
    }

    /// The reading in work answered by the assumption of the reading at
    /// `depth` of the stack.
    #[inline]
    pub fn lean_on(&mut self, depth: usize) {
        self.lowest = self.lowest.min(depth);
    }

    /// The reading at `depth` of the stack ends: settled where it leaned
    /// on no head further out, and then what it leaned on is raised, since
    /// its own assumption is answered. Where it leaned on one further out,
    /// that stays for the readings around it.
    #[inline]
    pub fn leave(&mut self, depth: usize) -> Option<Settled> {
        if self.lowest < depth {
            return None;
        }
        self.lowest = usize::MAX;
        Some(Settled(()))
    }

    /// Whether an answer leaned on a head since it was last raised.
    #[inline]
    #[must_use]
    pub fn leaned(&self) -> bool {
        self.lowest != usize::MAX
    }
}

/// The answers of readings that may assume what they find, each kept
/// only where it settled (`Heads::leave`). O(1) expected to read and to
/// keep; one entry for each answer.
#[derive(Debug)]
pub struct SettledMap<K, V> {
    answers: crate::Map<K, V>,
}

impl<K: std::hash::Hash + Eq, V> Default for SettledMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: std::hash::Hash + Eq, V> SettledMap<K, V> {
    #[must_use]
    pub fn new() -> Self {
        Self {
            answers: crate::Map::default(),
        }
    }

    /// The answer kept for a key.
    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
        self.answers.get(key)
    }

    /// Keeps an answer that settled.
    #[inline]
    pub fn keep(&mut self, key: K, answer: V, _: Settled) {
        self.answers.insert(key, answer);
    }
}
