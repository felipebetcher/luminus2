//! What the checker appends over a block as it goes, held in one value
//! so that an attempt given up drops all it appended.
//!
//! **Logs.** Each field of `Logs` is a `Part`: it says what a mark of it
//! is and how it comes back to one. `logs!` makes `Logs`, its mark and
//! the two functions over every field from one list, so a field added
//! does not compile until its type says how it is dropped.
//!
//! **Cost.** A mark is O(the fields). Coming back to one is O(what was
//! appended since, or what a map changed since): a list is truncated,
//! and a map undoes its changes, newest first, from the record it keeps
//! while a mark is open.
//!
//! **What only appends while a mark is open.** A log is shrunk (taken,
//! split, kept in part, cleared) only at the end of a statement, of a
//! sequence or of a block, which no attempt spans. Each shrink asserts
//! that no mark is open: shrinking inside one would lose what coming
//! back to the mark must restore. The one exception is what was appended
//! since the innermost mark open (`take_since_mark`), which coming back
//! to that mark drops and no mark before it holds: a statement of a block
//! that is a part of another statement ends inside the attempts of that
//! statement's parts, and gives up there only what it appended.

use luminus_structures::Part;

/// A list that only grows while a mark is open, but in what was
/// appended since the innermost one. Each mark open is kept as the
/// length where it stands, innermost last.
pub struct Appended<T> {
    items: Vec<T>,
    marks: Vec<usize>,
}

impl<T> Default for Appended<T> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            marks: Vec::new(),
        }
    }
}

impl<T> std::ops::Deref for Appended<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.items
    }
}

impl<T> Appended<T> {
    pub fn push(&mut self, item: T) {
        self.items.push(item);
    }

    pub(crate) fn extend(&mut self, items: impl IntoIterator<Item = T>) {
        self.items.extend(items);
    }

    fn shrinks(&self) {
        assert!(
            self.marks.is_empty(),
            "a log shrinks only where no attempt is open"
        );
    }

    /// Takes the items appended since the innermost mark open, or every
    /// item where none is: coming back to that mark drops them, and no
    /// mark before it holds them. O(the items taken).
    pub fn take_since_mark(&mut self) -> Vec<T> {
        let since = self.marks.last().copied().unwrap_or(0);
        self.items.split_off(since)
    }

    /// The items, where the log ends.
    pub fn into_vec(self) -> Vec<T> {
        self.shrinks();
        self.items
    }

    /// Takes every item.
    pub fn take(&mut self) -> Vec<T> {
        self.shrinks();
        std::mem::take(&mut self.items)
    }

    /// Takes the items after the first `since`.
    pub(crate) fn split_off(&mut self, since: usize) -> Vec<T> {
        self.shrinks();
        self.items.split_off(since)
    }

    pub(crate) fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        self.shrinks();
        self.items.retain(keep);
    }

    pub fn clear(&mut self) {
        self.shrinks();
        self.items.clear();
    }
}

/// What was appended since a mark is dropped where it is taken back.
impl<T> Part for Appended<T> {
    type Mark = usize;

    fn mark(&mut self) -> usize {
        self.marks.push(self.items.len());
        self.items.len()
    }

    fn keep(&mut self, _: usize) {
        self.marks.pop();
    }

    fn back(&mut self, mark: usize) {
        self.marks.pop();
        self.items.truncate(mark);
    }
}

/// Makes `Logs`, its `Mark`, and `mark`, `keep` and `truncate` over each
/// field, from one list.
/// The logs of a crate, each a field of `Logs` that its `Mark` marks:
/// `logs! { Logs, Mark; name: Type, ... }`.
#[macro_export]
macro_rules! logs {
    ($logs:ident, $mark:ident; $($(#[$doc:meta])* $name:ident: $type:ty,)*) => {
        #[derive(Default)]
        pub(crate) struct $logs {
            $($(#[$doc])* pub(crate) $name: $type,)*
        }

        pub(crate) struct $mark {
            $($name: <$type as luminus_structures::Part>::Mark,)*
        }

        impl luminus_structures::Part for $logs {
            type Mark = $mark;

            fn mark(&mut self) -> $mark {
                let Self { $($name,)* } = self;
                $mark {
                    $($name: luminus_structures::Part::mark($name),)*
                }
            }

            fn keep(&mut self, mark: $mark) {
                let Self { $($name,)* } = self;
                $(luminus_structures::Part::keep($name, mark.$name);)*
            }

            fn back(&mut self, mark: $mark) {
                let Self { $($name,)* } = self;
                $(luminus_structures::Part::back($name, mark.$name);)*
            }
        }
    };
}
