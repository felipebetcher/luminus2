//! What the checker appends over a block as it goes, held in one value
//! so that an attempt given up drops all it appended.
//!
//! **Logs.** Each field of `Logs` is a `Log`: it says what a mark of it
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

use std::hash::Hash;

use luminus_diagnostics::Diagnostic;
use luminus_rules::Local;
use luminus_rules::terms::Member;

use luminus_names::names::Place;
use luminus_structures::{TrailMark, TrailedMap};

/// What an attempt appends to, and drops when it is given up.
pub trait Log {
    type Mark;

    /// Marks where the log stands. Marks nest: the last one made is the
    /// first one closed, by `keep` or `truncate`.
    fn mark(&mut self) -> Self::Mark;

    /// Keeps what was appended since the mark.
    fn keep(&mut self, mark: Self::Mark);

    /// Drops what was appended since the mark.
    fn truncate(&mut self, mark: Self::Mark);
}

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
    pub fn split_off(&mut self, since: usize) -> Vec<T> {
        self.shrinks();
        self.items.split_off(since)
    }

    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        self.shrinks();
        self.items.retain(keep);
    }

    pub fn clear(&mut self) {
        self.shrinks();
        self.items.clear();
    }
}

impl<T> Log for Appended<T> {
    type Mark = usize;

    fn mark(&mut self) -> usize {
        self.marks.push(self.items.len());
        self.items.len()
    }

    fn keep(&mut self, _: usize) {
        self.marks.pop();
    }

    fn truncate(&mut self, mark: usize) {
        self.marks.pop();
        self.items.truncate(mark);
    }
}

/// A map an attempt changes, which comes back to a mark by its trail.
impl<K: Copy + Eq + Hash, V> Log for TrailedMap<K, V> {
    type Mark = TrailMark;

    fn mark(&mut self) -> TrailMark {
        TrailedMap::mark(self)
    }

    fn keep(&mut self, mark: TrailMark) {
        self.commit(mark);
    }

    fn truncate(&mut self, mark: TrailMark) {
        self.back(mark);
    }
}

/// Makes `Logs`, its `Mark`, and `mark`, `keep` and `truncate` over each
/// field, from one list.
/// The logs of a layer, each a field of `Logs` that its `Mark` marks:
/// `logs! { Logs, Mark; name: Type, ... }`.
#[macro_export]
macro_rules! logs {
    ($logs:ident, $mark:ident; $($(#[$doc:meta])* $name:ident: $type:ty,)*) => {
        #[derive(Default)]
        pub struct $logs {
            $($(#[$doc])* pub(crate) $name: $type,)*
        }

        pub struct $mark {
            $($name: <$type as $crate::logs::Log>::Mark,)*
        }

        impl $logs {
            pub fn mark(&mut self) -> $mark {
                $mark {
                    $($name: $crate::logs::Log::mark(&mut self.$name),)*
                }
            }

            pub fn keep(&mut self, mark: $mark) {
                $($crate::logs::Log::keep(&mut self.$name, mark.$name);)*
            }

            pub fn truncate(&mut self, mark: $mark) {
                $($crate::logs::Log::truncate(&mut self.$name, mark.$name);)*
            }
        }
    };
}

// tidy(scope table): the logs of the state, kept across the steps of the walk
logs! {
    Logs, Mark;
    diagnostics: Appended<Diagnostic<Place>>,
    /// The diagnostics, by their place in `diagnostics`, that rest on an
    /// error said before them in their statement: withdrawn where the
    /// statement ends (`CheckerState::withdraw_resting`).
    resting: Appended<usize>,
    /// The parts that failed and were walked past, each with the errors
    /// it said and where it stood (`checker.rs`, `failing`).
    failed: Appended<crate::checker::FailedPart>,
    /// The externals of the block that cross to C (`luminus_checker_asking`, `crossing.rs`).
    symbols: Appended<luminus_names::names::ExternalSymbol>,
    /// The reasons found for the members that have their bodies.
    reasons: Appended<(Member, luminus_rules::Reason)>,
    /// The part as written that each local bound in front with no name
    /// was bound for, which a message names it by (`luminus_checker_tokens`, `in_front.rs`,
    /// `bound_local`).
    // tidy(table): no answer: the text a local bound with no name was written as
    as_written: TrailedMap<Local, String>,
    /// The erased and `tracked` fields a start gave a value, by the shell
    /// of the start:
    /// each field's number and the local with no name that holds its
    /// value, which the mend takes where it is in scope (`luminus_checker`, `starts.rs`).
    // tidy(table): no answer: the erased fields a start gave a value, by the shell of the start
    started: TrailedMap<Local, Vec<(u32, Local)>>,
}
