//! A typed index of 32 bits and the dense table it indexes.
//!
//! An `Id<T>` is never zero inside, so `Option<Id<T>>` is 4 bytes too. A
//! lookup, a push and a truncation are O(1); a table of `n` values is `n`
//! values and nothing else.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::num::NonZeroU32;
use std::ops::{Index, IndexMut};

/// The index of a value in a table of `T`.
pub struct Id<T> {
    word: NonZeroU32,
    of: PhantomData<fn() -> T>,
}

impl<T> Id<T> {
    /// The id of the value at `index`.
    ///
    /// # Panics
    ///
    /// When `index` does not fit: a table holds fewer than 2^32 - 1 values.
    #[must_use]
    pub fn from_index(index: usize) -> Self {
        let word = u32::try_from(index)
            .ok()
            .and_then(|index| index.checked_add(1))
            .and_then(NonZeroU32::new)
            .expect("a table holds fewer than 2^32 - 1 values");
        Self {
            word,
            of: PhantomData,
        }
    }

    #[must_use]
    pub fn index(self) -> usize {
        self.word.get() as usize - 1
    }

    /// The id as one word, never zero.
    #[must_use]
    pub fn word(self) -> u32 {
        self.word.get()
    }

    /// The id a word stands for; zero stands for none.
    #[must_use]
    pub fn from_word(word: u32) -> Option<Self> {
        NonZeroU32::new(word).map(|word| Self {
            word,
            of: PhantomData,
        })
    }
}

impl<T> Clone for Id<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Id<T> {}

impl<T> PartialEq for Id<T> {
    fn eq(&self, other: &Self) -> bool {
        self.word == other.word
    }
}

impl<T> Eq for Id<T> {}

impl<T> PartialOrd for Id<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for Id<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        crate::census::ordered(
            u64::from(self.word.get()),
            u64::from(other.word.get()),
            crate::census::engine_type::<T>(),
        )
    }
}

impl<T> Hash for Id<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u32(self.word.get());
    }
}

impl<T> fmt::Debug for Id<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "#{}", self.index())
    }
}

/// The values of type `T`, each under the `Id<T>` its push gave.
pub struct Table<T> {
    values: Vec<T>,
}

impl<T> Table<T> {
    #[must_use]
    pub fn new() -> Self {
        Self { values: Vec::new() }
    }

    pub fn push(&mut self, value: T) -> Id<T> {
        let id = Id::from_index(self.values.len());
        self.values.push(value);
        id
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.values.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    #[must_use]
    pub fn get(&self, id: Id<T>) -> Option<&T> {
        self.values.get(id.index())
    }

    pub fn get_mut(&mut self, id: Id<T>) -> Option<&mut T> {
        self.values.get_mut(id.index())
    }

    /// Drops every value pushed after the table held `length` values.
    pub fn truncate(&mut self, length: usize) {
        self.values.truncate(length);
    }
}

impl<T: Copy> Table<T> {
    /// Slides the kept values down over the others, in their order, and
    /// drops the rest: each kept value is given to `moved` first, to
    /// rename what it holds. O(the values from the base of the marks).
    pub fn keep(&mut self, marks: &crate::Marks, mut moved: impl FnMut(&mut T)) {
        let base = marks.base().min(self.values.len());
        let mut to = base;
        for from in base..self.values.len() {
            if marks.is_marked(from) {
                let mut value = self.values[from];
                moved(&mut value);
                self.values[to] = value;
                to += 1;
            }
        }
        self.values.truncate(to);
    }
}

impl<T> Default for Table<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Index<Id<T>> for Table<T> {
    type Output = T;

    fn index(&self, id: Id<T>) -> &T {
        &self.values[id.index()]
    }
}

impl<T> IndexMut<Id<T>> for Table<T> {
    fn index_mut(&mut self, id: Id<T>) -> &mut T {
        &mut self.values[id.index()]
    }
}
