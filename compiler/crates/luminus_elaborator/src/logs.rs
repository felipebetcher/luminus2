//! What the elaboration of a block appends as it goes, held in one value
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
//! back to the mark must restore.

use std::hash::Hash;

use luminus_diagnostics::Diagnostic;
use luminus_kernel::{Local, Value};
use luminus_terms::{Member, Unknown};

use crate::names::{At, NotChecked, Place};
use luminus_structures::Map;

/// What an attempt appends to, and drops when it is given up.
pub(crate) trait Log {
    type Mark;

    /// Marks where the log stands. Marks nest: the last one made is the
    /// first one closed, by `keep` or `truncate`.
    fn mark(&mut self) -> Self::Mark;

    /// Keeps what was appended since the mark.
    fn keep(&mut self, mark: Self::Mark);

    /// Drops what was appended since the mark.
    fn truncate(&mut self, mark: Self::Mark);
}

/// A list that only grows while a mark is open.
pub(crate) struct Appended<T> {
    items: Vec<T>,
    marks: u32,
}

impl<T> Default for Appended<T> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            marks: 0,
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
    pub(crate) fn push(&mut self, item: T) {
        self.items.push(item);
    }

    pub(crate) fn extend(&mut self, items: impl IntoIterator<Item = T>) {
        self.items.extend(items);
    }

    fn shrinks(&self) {
        assert_eq!(self.marks, 0, "a log shrinks only where no attempt is open");
    }

    /// The items, where the log ends.
    pub(crate) fn into_vec(self) -> Vec<T> {
        self.shrinks();
        self.items
    }

    /// Takes every item.
    pub(crate) fn take(&mut self) -> Vec<T> {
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

    pub(crate) fn clear(&mut self) {
        self.shrinks();
        self.items.clear();
    }
}

impl<T> Log for Appended<T> {
    type Mark = usize;

    fn mark(&mut self) -> usize {
        self.marks += 1;
        self.items.len()
    }

    fn keep(&mut self, _: usize) {
        self.marks -= 1;
    }

    fn truncate(&mut self, mark: usize) {
        self.marks -= 1;
        self.items.truncate(mark);
    }
}

/// A map whose changes are undone back to a mark: while one is open,
/// each change keeps what the key held before.
pub(crate) struct Keyed<K, V> {
    map: Map<K, V>,
    changes: Vec<(K, Option<V>)>,
    marks: u32,
}

impl<K, V> Default for Keyed<K, V> {
    fn default() -> Self {
        Self {
            map: Map::default(),
            changes: Vec::new(),
            marks: 0,
        }
    }
}

impl<K: Copy + Eq + Hash, V> Keyed<K, V> {
    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        self.map.get(key)
    }

    pub(crate) fn insert(&mut self, key: K, value: V) {
        let before = self.map.insert(key, value);
        if self.marks > 0 {
            self.changes.push((key, before));
        }
    }

    /// Inserts where the key holds nothing yet.
    pub(crate) fn insert_absent(&mut self, key: K, value: impl FnOnce() -> V) {
        if !self.map.contains_key(&key) {
            self.insert(key, value());
        }
    }

    pub(crate) fn remove(&mut self, key: &K) {
        let before = self.map.remove(key);
        if self.marks > 0 && before.is_some() {
            self.changes.push((*key, before));
        }
    }

    pub(crate) fn clear(&mut self) {
        assert_eq!(self.marks, 0, "a log shrinks only where no attempt is open");
        self.map.clear();
    }
}

impl<K: Copy + Eq + Hash, V> Log for Keyed<K, V> {
    type Mark = usize;

    fn mark(&mut self) -> usize {
        self.marks += 1;
        self.changes.len()
    }

    fn keep(&mut self, _: usize) {
        self.marks -= 1;
        if self.marks == 0 {
            self.changes.clear();
        }
    }

    fn truncate(&mut self, mark: usize) {
        for (key, before) in self.changes.drain(mark..).rev() {
            match before {
                Some(before) => self.map.insert(key, before),
                None => self.map.remove(&key),
            };
        }
        self.marks -= 1;
    }
}

/// Makes `Logs`, its `Mark`, and `mark`, `keep` and `truncate` over each
/// field, from one list.
macro_rules! logs {
    ($($(#[$doc:meta])* $name:ident: $type:ty,)*) => {
        #[derive(Default)]
        pub(crate) struct Logs {
            $($(#[$doc])* pub(crate) $name: $type,)*
        }

        pub(crate) struct Mark {
            $($name: <$type as Log>::Mark,)*
        }

        impl Logs {
            pub(crate) fn mark(&mut self) -> Mark {
                Mark {
                    $($name: self.$name.mark(),)*
                }
            }

            pub(crate) fn keep(&mut self, mark: Mark) {
                $(self.$name.keep(mark.$name);)*
            }

            pub(crate) fn truncate(&mut self, mark: Mark) {
                $(self.$name.truncate(mark.$name);)*
            }
        }
    };
}

logs! {
    diagnostics: Appended<Diagnostic<Place>>,
    /// The definitions that failed and gave no type.
    not_checked: Appended<NotChecked>,
    /// The externals of the block that cross to C (`crossing.rs`).
    symbols: Appended<crate::names::ExternalSymbol>,
    /// The reasons found for the members that have their bodies.
    reasons: Appended<(Member, luminus_kernel::Reason)>,
    /// The bindings whose values wait for the end of the block, which
    /// decides the members their calls lean on (`front::decided_late`).
    late: Appended<luminus_kernel::Late>,
    /// The comparisons that wait on one of those values at the end of
    /// their statement, asked again when the block ends.
    late_comparisons: Appended<crate::elaboration::LateComparison>,
    /// The functions the statement in work wrote as members of their
    /// own, each with its type and its term: they are given their bodies
    /// when the statement stands (`expression.rs`, `lifted`).
    lifted: Appended<(Member, luminus_kernel::Typed)>,
    /// The definitions of the statement in work that may be names the
    /// rules know: each is stated once its cycle of calls is closed
    /// (`definition.rs`, `state_role`).
    known_owed: Appended<((crate::roles::Role, luminus_syntax::Node), Member)>,
    /// The types whose class was asked of a rule while another type of
    /// the block lacked constructors, each with the statement and the
    /// place of its name: they are asked again when the block ends.
    formers_owed: Appended<(Member, u32, At)>,
    /// The addresses an access was thawed at for a call that gives it
    /// back, to be frozen again after the read or the statement, with
    /// where and the former of the token, whose instance of `Freezable`
    /// freezes it (`tokens/`, `refrozen`).
    thawed: Appended<(Value, luminus_syntax::Node, crate::names::Key)>,
    /// What the entry of a join point with a fuel passes, at the measure
    /// of the values it calls with (`measure.rs`).
    fuel_makers: Appended<(Local, Value)>,
    /// Each join point of the definition that has a fuel, with the
    /// position of its fuel binder.
    fueled: Appended<(Local, usize)>,
    /// Each call of a loop that waits, by the loop's join point and the
    /// node of the call (`loops.rs`, `waits_at_call`): its fuel is the
    /// entry's at its values, since a wait leaves the measure free.
    waited: Appended<(Value, luminus_syntax::Node)>,
    /// Each use of a token of the scope around a lambda read through its
    /// environment (`environment.rs`).
    environments: Appended<crate::environment::Reached>,
    /// What a statement reserved in front of a statement of a sequence
    /// gave once its part was walked, for the sequence to hold when it
    /// ends (`front::settle`).
    held_late: Appended<(u32, luminus_kernel::Verdict, Vec<crate::front::Leaned>)>,
    /// The fields written of locals with no address (`records.rs`).
    written_fields: Appended<crate::records::Written>,
    /// The part as written that each local bound in front with no name
    /// was bound for, which a message names it by (`front.rs`,
    /// `bound_local`).
    as_written: Keyed<Local, String>,
    /// Each decided hole that waits, with the hypotheses of its scope it
    /// is decided again from (`deciders.rs`, `Kept`).
    kept_decisions: Keyed<Unknown, crate::deciders::Kept>,
    /// The holes a part left to the stages that say the part's own error
    /// where they fail (`deciders.rs`, `Failing`).
    hole_fails: Keyed<Unknown, crate::deciders::Failing>,
    /// The cells of the locals with an address in scope, by their
    /// address, which their name stands for (`cells.rs`).
    cells: Keyed<Local, crate::cells::Cell>,
    /// The erased and `tracked` fields a start gave a value, by the shell
    /// of the start:
    /// each field's number and the local with no name that holds its
    /// value, which the mend takes where it is in scope (`starts.rs`).
    started: Keyed<Local, Vec<(u32, Local)>>,
    /// The hypotheses of the scope, by the head of their type
    /// (`unify.rs`, `Hypotheses`).
    hypotheses: crate::unify::Hypotheses,
}
