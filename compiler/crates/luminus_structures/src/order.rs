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
