//! A list kept in order, whose labels are compared in O(1): which of two
//! comes first is a comparison of two words. An element is put after or
//! before another, and none is ever taken out, so a label stays valid as
//! long as the list.
//!
//! Each element holds a tag, a word, and the tags increase along the list.
//! An element put between two whose tags are apart takes the one halfway.
//! Where they are next to each other, the smallest range of tags around
//! them, of a size a power of two, that is sparse enough is labelled anew,
//! its elements spaced evenly. This is the first algorithm of Bender,
//! Cole, Demaine, Farach-Colton and Zito, "Two simplified algorithms for
//! maintaining order in a list" (ESA 2002): a range of 2^i tags is sparse
//! enough where it holds at most (2/T)^i elements, here with T = 1.4.
//!
//! Time: O(1) to compare; O(log n) amortized to put an element in, n the
//! elements in the list. Space: three words for each element.

use crate::{Id, Table};

/// An element of the list.
pub type Label = Id<Element>;

pub struct Element {
    tag: u64,
    before: Option<Label>,
    after: Option<Label>,
}

/// The tags of the elements lie strictly between these two.
const LOWEST: u64 = 0;
const HIGHEST: u64 = 1 << 62;

/// The density allowed: a range of 2^i tags holds at most (2/T)^i
/// elements.
const T: f64 = 1.4;

pub struct OrderList {
    elements: Table<Element>,
}

impl OrderList {
    /// A list of one element, given back.
    #[must_use]
    pub fn new() -> (Self, Label) {
        let mut elements = Table::new();
        let first = elements.push(Element {
            tag: HIGHEST / 2,
            before: None,
            after: None,
        });
        (OrderList { elements }, first)
    }

    /// Whether `a` comes before `b`.
    #[must_use]
    pub fn precedes(&self, a: Label, b: Label) -> bool {
        self.elements[a].tag < self.elements[b].tag
    }

    /// A new element right after `at`.
    pub fn insert_after(&mut self, at: Label) -> Label {
        let upper = self.tag_after(at);
        if upper - self.elements[at].tag < 2 {
            self.relabel(at);
        }
        let lower = self.elements[at].tag;
        let upper = self.tag_after(at);
        let after = self.elements[at].after;
        let new = self.elements.push(Element {
            tag: lower + (upper - lower) / 2,
            before: Some(at),
            after,
        });
        self.elements[at].after = Some(new);
        if let Some(after) = after {
            self.elements[after].before = Some(new);
        }
        new
    }

    /// A new element right before `at`.
    pub fn insert_before(&mut self, at: Label) -> Label {
        match self.elements[at].before {
            Some(before) => self.insert_after(before),
            None => {
                if self.elements[at].tag - LOWEST < 2 {
                    self.relabel(at);
                }
                let tag = self.elements[at].tag;
                let new = self.elements.push(Element {
                    tag: LOWEST + (tag - LOWEST) / 2,
                    before: None,
                    after: Some(at),
                });
                self.elements[at].before = Some(new);
                new
            }
        }
    }

    fn tag_after(&self, at: Label) -> u64 {
        self.elements[at]
            .after
            .map_or(HIGHEST, |after| self.elements[after].tag)
    }

    /// The smallest range of tags around `at` that is sparse enough, with
    /// one element more, labelled anew with its elements spaced evenly.
    /// A loop over the elements of the range.
    fn relabel(&mut self, at: Label) {
        let tag = self.elements[at].tag;
        for bits in 1..=62u32 {
            let size = 1u64 << bits;
            let base = tag & !(size - 1);
            // The elements whose tags lie in [base, base + size), in order.
            let mut first = at;
            while let Some(before) = self.elements[first].before
                && self.elements[before].tag >= base
            {
                first = before;
            }
            let mut count = 1u64;
            let mut last = first;
            while let Some(after) = self.elements[last].after
                && self.elements[after].tag < base + size
            {
                last = after;
                count += 1;
            }
            let allowed = (2.0 / T).powi(bits as i32);
            let step = size / (count + 2);
            if (count + 1) as f64 <= allowed && step >= 2 {
                let mut at = Some(first);
                let mut k = 1;
                while let Some(element) = at {
                    self.elements[element].tag = base + k * step;
                    k += 1;
                    if element == last {
                        break;
                    }
                    at = self.elements[element].after;
                }
                return;
            }
        }
        panic!("an order list holds fewer elements than its tags allow");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The labels in the order of the list.
    fn walk(list: &OrderList, first: Label) -> Vec<Label> {
        let mut at = first;
        while let Some(before) = list.elements[at].before {
            at = before;
        }
        let mut labels = vec![at];
        while let Some(after) = list.elements[at].after {
            labels.push(after);
            at = after;
        }
        labels
    }

    fn in_order(list: &OrderList, labels: &[Label]) -> bool {
        labels
            .windows(2)
            .all(|pair| list.precedes(pair[0], pair[1]))
    }

    #[test]
    fn many_put_after_one_element_stay_in_order() {
        let (mut list, first) = OrderList::new();
        let mut last = first;
        for _ in 0..10_000 {
            last = list.insert_after(first);
        }
        let labels = walk(&list, first);
        assert_eq!(labels.len(), 10_001);
        assert!(in_order(&list, &labels));
        assert!(list.precedes(first, last));
    }

    #[test]
    fn put_before_and_after_in_any_pattern_stay_in_order() {
        let (mut list, first) = OrderList::new();
        let mut labels = vec![first];
        let mut seed = 7u64;
        for _ in 0..20_000 {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let at = labels[(seed >> 33) as usize % labels.len()];
            let new = if seed & 1 == 0 {
                list.insert_after(at)
            } else {
                list.insert_before(at)
            };
            labels.push(new);
        }
        let walked = walk(&list, first);
        assert_eq!(walked.len(), labels.len());
        assert!(in_order(&list, &walked));
    }

    #[test]
    fn nested_ranges_answer_inside() {
        // A range [enter, exit] put inside another, and one put around
        // what is inside: the shape of spaces and a trial put between.
        let (mut list, outer_enter) = OrderList::new();
        let outer_exit = list.insert_after(outer_enter);
        let inner_enter = list.insert_before(outer_exit);
        let inner_exit = list.insert_after(inner_enter);
        let around_enter = list.insert_after(outer_enter);
        let around_exit = list.insert_before(outer_exit);
        let inside = |a: (Label, Label), b: (Label, Label)| {
            list.precedes(a.0, b.0) && list.precedes(b.1, a.1)
        };
        assert!(inside((outer_enter, outer_exit), (inner_enter, inner_exit)));
        assert!(inside(
            (around_enter, around_exit),
            (inner_enter, inner_exit)
        ));
        assert!(inside(
            (outer_enter, outer_exit),
            (around_enter, around_exit)
        ));
    }
}

/// A set of values, each under a label of an order list, kept in the order
/// of the labels: a treap (Seidel and Aragon, "Randomized search trees",
/// 1996) whose priorities are hashes of the labels, so the shape follows
/// the labels and not a run's chance. A label's place against another
/// never changes, so the tree stays ordered while the list is labelled
/// anew.
///
/// Time: O(log n) expected to insert, to remove, and to find the value
/// under the greatest label before another. Space: a node for each value.
pub struct LabelSet<V> {
    nodes: Table<SetNode<V>>,
    free: Vec<Id<SetNode<V>>>,
    root: Tree<V>,
}

/// A tree of a label set: its root, or none.
type Tree<V> = Option<Id<SetNode<V>>>;

pub struct SetNode<V> {
    label: Label,
    value: V,
    priority: u64,
    left: Tree<V>,
    right: Tree<V>,
}

impl<V: Copy> LabelSet<V> {
    #[must_use]
    pub fn new() -> Self {
        LabelSet {
            nodes: Table::new(),
            free: Vec::new(),
            root: None,
        }
    }

    fn priority(label: Label) -> u64 {
        let mut word = u64::from(label.word()).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        word ^= word >> 29;
        word.wrapping_mul(0xBF58_476D_1CE4_E5B9)
    }

    /// Whether a value is under `label`.
    #[must_use]
    pub fn contains(&self, order: &OrderList, label: Label) -> bool {
        let mut at = self.root;
        while let Some(node) = at {
            let held = self.nodes[node].label;
            if held == label {
                return true;
            }
            at = if order.precedes(label, held) {
                self.nodes[node].left
            } else {
                self.nodes[node].right
            };
        }
        false
    }

    /// `value` under `label`, where no value is under it yet.
    pub fn insert(&mut self, order: &OrderList, label: Label, value: V) {
        if self.contains(order, label) {
            return;
        }
        let node = SetNode {
            label,
            value,
            priority: Self::priority(label),
            left: None,
            right: None,
        };
        let new = match self.free.pop() {
            Some(id) => {
                self.nodes[id] = node;
                id
            }
            None => self.nodes.push(node),
        };
        let (left, right) = self.split(order, self.root, label);
        let joined = self.merge(left, Some(new));
        self.root = self.merge(joined, right);
    }

    /// The value under `label` taken out, where there is one.
    pub fn remove(&mut self, order: &OrderList, label: Label) {
        let (left, rest) = self.split(order, self.root, label);
        // `rest` begins with `label`'s node where it is there.
        let (found, right) = self.split_first(rest, label);
        if let Some(found) = found {
            self.free.push(found);
        }
        self.root = self.merge(left, right);
    }

    /// The value under the greatest label, and that label.
    #[must_use]
    pub fn last(&self) -> Option<(Label, V)> {
        let mut at = self.root?;
        while let Some(right) = self.nodes[at].right {
            at = right;
        }
        Some((self.nodes[at].label, self.nodes[at].value))
    }

    /// The value under the greatest label before `label`, and that label.
    #[must_use]
    pub fn before(&self, order: &OrderList, label: Label) -> Option<(Label, V)> {
        let mut at = self.root;
        let mut found = None;
        while let Some(node) = at {
            let held = self.nodes[node].label;
            if order.precedes(held, label) {
                found = Some((held, self.nodes[node].value));
                at = self.nodes[node].right;
            } else {
                at = self.nodes[node].left;
            }
        }
        found
    }

    /// The values in the order of their labels.
    #[must_use]
    pub fn values(&self) -> Vec<V> {
        let mut values = Vec::new();
        let mut pending = Vec::new();
        let mut at = self.root;
        loop {
            while let Some(node) = at {
                pending.push(node);
                at = self.nodes[node].left;
            }
            let Some(node) = pending.pop() else {
                return values;
            };
            values.push(self.nodes[node].value);
            at = self.nodes[node].right;
        }
    }

    /// The tree of `at` split into the labels before `label`, and the rest.
    fn split(&mut self, order: &OrderList, at: Tree<V>, label: Label) -> (Tree<V>, Tree<V>) {
        let Some(node) = at else {
            return (None, None);
        };
        if order.precedes(self.nodes[node].label, label) {
            let (left, right) = self.split(order, self.nodes[node].right, label);
            self.nodes[node].right = left;
            (Some(node), right)
        } else {
            let (left, right) = self.split(order, self.nodes[node].left, label);
            self.nodes[node].left = right;
            (left, Some(node))
        }
    }

    /// The tree of `at`, all at or after `label`, with `label`'s node taken
    /// off its least end where it is there.
    fn split_first(&mut self, at: Tree<V>, label: Label) -> (Tree<V>, Tree<V>) {
        let Some(node) = at else {
            return (None, None);
        };
        match self.nodes[node].left {
            Some(left) => {
                let (found, rest) = self.split_first(Some(left), label);
                self.nodes[node].left = rest;
                (found, Some(node))
            }
            None if self.nodes[node].label == label => (Some(node), self.nodes[node].right),
            None => (None, Some(node)),
        }
    }

    /// Two trees, every label of the first before every label of the
    /// second, joined.
    fn merge(&mut self, left: Tree<V>, right: Tree<V>) -> Tree<V> {
        match (left, right) {
            (None, tree) | (tree, None) => tree,
            (Some(left), Some(right)) => {
                if self.nodes[left].priority > self.nodes[right].priority {
                    let joined = self.merge(self.nodes[left].right, Some(right));
                    self.nodes[left].right = joined;
                    Some(left)
                } else {
                    let joined = self.merge(Some(left), self.nodes[right].left);
                    self.nodes[right].left = joined;
                    Some(right)
                }
            }
        }
    }
}

impl<V: Copy> Default for LabelSet<V> {
    fn default() -> Self {
        LabelSet::new()
    }
}

#[cfg(test)]
mod set_tests {
    use super::*;

    #[test]
    fn a_label_set_keeps_the_order_of_its_labels() {
        let (mut list, first) = OrderList::new();
        let mut labels = vec![first];
        for n in 0..2000u32 {
            let at = labels[(n as usize * 7919) % labels.len()];
            labels.push(if n % 3 == 0 {
                list.insert_before(at)
            } else {
                list.insert_after(at)
            });
        }
        let mut set = LabelSet::new();
        for (n, label) in labels.iter().enumerate() {
            if n % 2 == 0 {
                set.insert(&list, *label, n);
            }
        }
        for (n, label) in labels.iter().enumerate() {
            if n % 4 == 0 {
                set.remove(&list, *label);
            }
        }
        let kept: Vec<usize> = set.values();
        let mut expected: Vec<usize> = (0..labels.len())
            .filter(|n| n % 2 == 0 && n % 4 != 0)
            .collect();
        expected.sort_by(|a, b| {
            if list.precedes(labels[*a], labels[*b]) {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            }
        });
        assert_eq!(kept, expected);
        // Walking down from the last, by `before`, meets every value.
        let mut walked = Vec::new();
        let mut at = set.last();
        while let Some((label, value)) = at {
            walked.push(value);
            at = set.before(&list, label);
        }
        walked.reverse();
        assert_eq!(walked, expected);
        assert!(set.contains(&list, labels[2]));
        assert!(!set.contains(&list, labels[4]));
    }
}
