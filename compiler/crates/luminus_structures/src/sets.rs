//! Sets of items that only grow, each held by a handle that is the same
//! for the same items, however and in whatever order they were added: a
//! set is a value of the engine, which compares it by its handle.
//!
//! Each item is interned, and a set is a treap of the items' handles,
//! ordered by their numbers, whose priorities are the hashes of the
//! handles, its nodes interned (Seidel and Aragon, "Randomized search
//! trees", 1996; the operations of Blelloch and Reid-Miller, "Fast set
//! operations using treaps", SPAA 1998). A treap's shape is fixed by its
//! items and their priorities, and an interned node is the same handle for
//! the same item and children, so equal sets are one handle; the union of
//! two sets that share a subtree reads it once.
//!
//! The numbers of the handles follow the order the items were first
//! interned, which differs between two orders of the same steps. So the
//! shape is shown to no reader: a reader is given the items sorted by an
//! order of its own, of what they are, which tells every two apart.
//!
//! Time: a union of a set of m items into one of n, m <= n, is expected
//! O(m log(n / m + 1)), and O(1) where the two are one set; adding an item
//! is expected O(log n). The listing is O(n log n) comparisons. The depth
//! of a treap is expected O(log n), and the operations recurse to it.
//! Space: each item once, and each union makes the nodes on the paths it
//! changes, kept as long as the sets.

use std::hash::{BuildHasher, Hash};

use crate::{Handle, Interned, WordBuildHasher};

/// An item of a set, by its handle.
type Item<T> = Handle<T>;

/// A node: its item and its two subtrees.
pub struct TreapNode<T> {
    item: Item<T>,
    left: Option<Handle<TreapNode<T>>>,
    right: Option<Handle<TreapNode<T>>>,
}

impl<T> Clone for TreapNode<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for TreapNode<T> {}
impl<T> PartialEq for TreapNode<T> {
    fn eq(&self, other: &Self) -> bool {
        (self.item, self.left, self.right) == (other.item, other.left, other.right)
    }
}
impl<T> Eq for TreapNode<T> {}
impl<T> Hash for TreapNode<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.item, self.left, self.right).hash(state);
    }
}

/// A set, by its handle: equal sets are one handle.
pub struct InternedSet<T>(Option<Handle<TreapNode<T>>>);

impl<T> Clone for InternedSet<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for InternedSet<T> {}
impl<T> PartialEq for InternedSet<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl<T> Eq for InternedSet<T> {}
impl<T> Hash for InternedSet<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}
impl<T> std::fmt::Debug for InternedSet<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "InternedSet({:?})", self.0)
    }
}

impl<T> InternedSet<T> {
    pub const EMPTY: InternedSet<T> = InternedSet(None);

    /// The handle of the set's root, none for the empty set: what it
    /// crosses to the engine as.
    #[must_use]
    pub fn root(self) -> Option<Handle<TreapNode<T>>> {
        self.0
    }

    /// The set whose root is `root`.
    #[must_use]
    pub fn of_root(root: Option<Handle<TreapNode<T>>>) -> InternedSet<T> {
        InternedSet(root)
    }
}

/// The nodes of sets of `T`, shared by every set made of them.
pub struct InternedSets<T> {
    items: Interned<T>,
    nodes: Interned<TreapNode<T>>,
}

impl<T: Eq + Hash> Default for InternedSets<T> {
    fn default() -> Self {
        InternedSets::new()
    }
}

/// An item's place in a treap: its priority, the hash of its handle,
/// then its number, so that no two items of a set tie.
fn priority<T>(item: Item<T>) -> (u64, crate::Id<T>) {
    (WordBuildHasher::default().hash_one(item), item.id)
}

impl<T: Eq + Hash> InternedSets<T> {
    #[must_use]
    pub fn new() -> Self {
        InternedSets {
            items: Interned::new(),
            nodes: Interned::new(),
        }
    }

    /// The set of `items`.
    pub fn of(&self, items: impl IntoIterator<Item = T>) -> InternedSet<T> {
        items.into_iter().fold(InternedSet::EMPTY, |set, item| {
            self.union(set, self.single(self.items.intern(item)))
        })
    }

    fn single(&self, item: Item<T>) -> InternedSet<T> {
        self.node(item, None, None)
    }

    fn node(
        &self,
        item: Item<T>,
        left: Option<Handle<TreapNode<T>>>,
        right: Option<Handle<TreapNode<T>>>,
    ) -> InternedSet<T> {
        InternedSet(Some(self.nodes.intern(TreapNode { item, left, right })))
    }

    /// Whether `first` is above `second` in a treap.
    fn above(first: Item<T>, second: Item<T>) -> bool {
        priority(first) > priority(second)
    }

    /// The union of two sets.
    pub fn union(&self, first: InternedSet<T>, second: InternedSet<T>) -> InternedSet<T> {
        let (Some(first_root), Some(second_root)) = (first.0, second.0) else {
            return if first.0.is_none() { second } else { first };
        };
        if first_root == second_root {
            return first;
        }
        let (top, other) = if Self::above(
            self.nodes.get(first_root).item,
            self.nodes.get(second_root).item,
        ) {
            (*self.nodes.get(first_root), second)
        } else {
            (*self.nodes.get(second_root), first)
        };
        let (below, above) = self.split(other, top.item);
        let left = self.union(InternedSet(top.left), below);
        let right = self.union(InternedSet(top.right), above);
        self.node(top.item, left.0, right.0)
    }

    /// The items of `set` below `item`, and those above it.
    fn split(&self, set: InternedSet<T>, item: Item<T>) -> (InternedSet<T>, InternedSet<T>) {
        let Some(root) = set.0 else {
            return (InternedSet::EMPTY, InternedSet::EMPTY);
        };
        let node = *self.nodes.get(root);
        match node.item.id.cmp(&item.id) {
            std::cmp::Ordering::Equal => (InternedSet(node.left), InternedSet(node.right)),
            std::cmp::Ordering::Less => {
                let (below, above) = self.split(InternedSet(node.right), item);
                (self.node(node.item, node.left, below.0), above)
            }
            std::cmp::Ordering::Greater => {
                let (below, above) = self.split(InternedSet(node.left), item);
                (below, self.node(node.item, above.0, node.right))
            }
        }
    }

    /// The items of `set`, sorted by `order`, which tells every two apart:
    /// a walk with a stack of its own, then a sort. Where assertions run,
    /// two items `order` finds equal are a fault, since their order would
    /// follow the numbers of their handles.
    pub fn items_by(
        &self,
        set: InternedSet<T>,
        mut order: impl FnMut(&T, &T) -> std::cmp::Ordering,
    ) -> Vec<&T> {
        let mut items = Vec::new();
        let mut stack = Vec::new();
        let mut at = set.0;
        loop {
            while let Some(id) = at {
                stack.push(id);
                at = self.nodes.get(id).left;
            }
            let Some(id) = stack.pop() else {
                break;
            };
            let node = self.nodes.get(id);
            items.push(self.items.get(node.item));
            at = node.right;
        }
        items.sort_unstable_by(|first, second| order(first, second));
        debug_assert!(
            items.windows(2).all(|pair| order(pair[0], pair[1]).is_ne()),
            "an order that ties two items of a set"
        );
        items
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Equal sets are one handle, whatever the order they were made in.
    #[test]
    fn equal_sets_are_one_handle() {
        let sets: InternedSets<u32> = InternedSets::new();
        let forward = sets.of(0..200);
        let backward = sets.of((0..200).rev());
        let halves = sets.union(sets.of((0..200).step_by(2)), sets.of((1..200).step_by(2)));
        assert_eq!(forward, backward);
        assert_eq!(forward, halves);
        assert_eq!(
            sets.items_by(forward, Ord::cmp),
            (0..200).collect::<Vec<_>>().iter().collect::<Vec<_>>()
        );
        assert_eq!(sets.union(forward, sets.of([7, 9])), forward);
        assert_ne!(forward, sets.of(0..199));
        assert_eq!(sets.of([]), InternedSet::EMPTY);
    }
}
