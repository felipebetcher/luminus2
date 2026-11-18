//! Lists that are never changed, sharing their tails: a scope, the
//! contexts in force, the questions open, a place. Each is a handle to
//! its first link, so keeping one for later (an asker, a trial) copies a
//! word, and pushing onto one makes a link and copies nothing.
//!
//! `Chains::interned` makes equal lists one handle, so that two places
//! are compared in O(1).
//!
//! Time: O(1) to push and to read the first link (expected, where
//! interned); O(i) to read the i-th link. Space: one link for each push
//! that made a new list.

use std::hash::Hash;

use crate::{Id, Map, Table};

/// A link: a value and the list below it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Link<T> {
    pub value: T,
    pub below: List<T>,
    pub length: u32,
}

/// A list: its first link, or none.
pub type List<T> = Option<Id<Link<T>>>;

/// Where interned, each link once, by its value and the list below.
type Interned<T> = Map<(T, List<T>), Id<Link<T>>>;

pub struct Chains<T> {
    links: Table<Link<T>>,
    interned: Option<Interned<T>>,
}

impl<T: Copy + Eq + Hash> Chains<T> {
    pub fn new() -> Self {
        Chains {
            links: Table::new(),
            interned: None,
        }
    }

    /// Lists equal link for link are one handle.
    pub fn interned() -> Self {
        Chains {
            links: Table::new(),
            interned: Some(Map::new()),
        }
    }

    pub fn push(&mut self, below: List<T>, value: T) -> Id<Link<T>> {
        let length = below.map_or(0, |below| self.links[below].length) + 1;
        let link = Link {
            value,
            below,
            length,
        };
        match &mut self.interned {
            None => self.links.push(link),
            Some(interned) => {
                let links = &mut self.links;
                *interned
                    .entry((value, below))
                    .or_insert_with(|| links.push(link))
            }
        }
    }

    pub fn link(&self, id: Id<Link<T>>) -> &Link<T> {
        &self.links[id]
    }

    pub fn length(&self, list: List<T>) -> usize {
        list.map_or(0, |id| self.links[id].length as usize)
    }

    /// The values from the first link down.
    pub fn values(&self, list: List<T>) -> impl Iterator<Item = T> + '_ {
        let mut at = list;
        std::iter::from_fn(move || {
            let link = &self.links[at?];
            at = link.below;
            Some(link.value)
        })
    }
}

impl<T: Copy + Eq + Hash> Default for Chains<T> {
    fn default() -> Self {
        Chains::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_list_pushed_onto_keeps_its_tail() {
        let mut chains = Chains::new();
        let a = chains.push(None, 1);
        let b = chains.push(Some(a), 2);
        let c = chains.push(Some(a), 3);
        assert_eq!(chains.values(Some(b)).collect::<Vec<_>>(), [2, 1]);
        assert_eq!(chains.values(Some(c)).collect::<Vec<_>>(), [3, 1]);
        assert_eq!(chains.length(Some(c)), 2);
    }

    #[test]
    fn interned_lists_equal_link_for_link_are_one() {
        let mut chains = Chains::interned();
        let a = chains.push(None, 0);
        let b = chains.push(Some(a), 1);
        let a2 = chains.push(None, 0);
        assert_eq!(a, a2);
        assert_eq!(chains.push(Some(a2), 1), b);
    }
}
