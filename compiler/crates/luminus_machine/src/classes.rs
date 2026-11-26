//! Classes of values: a union-find whose roots keep what the reads of a
//! class need (`Summary`), so that no read walks a class.
//!
//! A `Summary` is what `Engine.v` reads of a class's members, as sets:
//! how many are no hole (`holds_more`), the least of them and the least
//! with a head (`canonical`), the two least heads with their numbers of
//! parts (`heads_in`, `the_head`: a class of two heads has none to read),
//! the least value that waits and the least hole (`meet`, `settled_in`).
//! Two summaries of disjoint classes merge into the summary of their
//! union, so a merge reads no member.
//!
//! The forest is union by size (Tarjan, "Efficiency of a good but not
//! linear set union algorithm", JACM 1975) with no path compression, so
//! that a read takes the store by `&` and a store is copied as it is.
//!
//! The members of each class are a ring through their entries, which a
//! union splices by swapping the next members of its two roots, so a class
//! is read in the steps of its size.
//!
//! Time: a find O(log n) of the class's size; a union O(1) after its two
//! finds, with one merge of summaries, a comparison of the order by
//! structure for each least value kept, and two writes of the rings; the
//! members of a class, its size. Space: one entry for each value a class
//! holds beyond itself, with the next member of its ring.

use std::cmp::Ordering;

use luminus_structures::Map;

use crate::language::{Language, Shape, least_of};

/// What the reads of a class need of its members.
pub(crate) struct Summary<L: Language> {
    /// How many members are no hole.
    pub(crate) values: u32,
    /// The least member that is no hole.
    pub(crate) least: Option<L::Value>,
    /// The least member that is a head over parts.
    pub(crate) least_headed: Option<L::Value>,
    /// The two least heads, each with its number of parts: a head at
    /// another number of parts is another head.
    pub(crate) heads: [Option<(L::Head, u32)>; 2],
    /// The least member that waits.
    pub(crate) least_waits: Option<L::Value>,
    /// The least member that is a hole.
    pub(crate) least_hole: Option<L::Value>,
}

impl<L: Language> Clone for Summary<L> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<L: Language> Copy for Summary<L> {}

impl<L: Language> PartialEq for Summary<L> {
    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
            && self.least == other.least
            && self.least_headed == other.least_headed
            && self.heads == other.heads
            && self.least_waits == other.least_waits
            && self.least_hole == other.least_hole
    }
}

impl<L: Language> std::fmt::Debug for Summary<L> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Summary")
            .field("values", &self.values)
            .field("least", &self.least)
            .field("heads", &self.heads)
            .finish_non_exhaustive()
    }
}

fn least<L: Language>(
    language: &L,
    one: Option<L::Value>,
    other: Option<L::Value>,
) -> Option<L::Value> {
    match (one, other) {
        (Some(a), Some(b)) => Some(least_of(language, a, b)),
        (a, None) => a,
        (None, b) => b,
    }
}

fn head_order<L: Language>(language: &L, one: (L::Head, u32), other: (L::Head, u32)) -> Ordering {
    language
        .compare_heads(one.0, other.0)
        .then(one.1.cmp(&other.1))
}

impl<L: Language> Summary<L> {
    /// The class of `value` alone.
    pub(crate) fn of(language: &L, value: L::Value, parts: &mut Vec<L::Value>) -> Summary<L> {
        parts.clear();
        let mut summary = Summary {
            values: 1,
            least: Some(value),
            least_headed: None,
            heads: [None, None],
            least_waits: None,
            least_hole: None,
        };
        match language.shape(value, parts) {
            Shape::Hole(_) => {
                summary.values = 0;
                summary.least = None;
                summary.least_hole = Some(value);
            }
            Shape::Head(head) | Shape::Leaf(head) => {
                summary.least_headed = Some(value);
                summary.heads[0] = Some((
                    language.head_key(head),
                    u32::try_from(parts.len()).expect("fewer than 2^32 parts"),
                ));
            }
            Shape::Other => {}
            Shape::Waits => summary.least_waits = Some(value),
        }
        summary
    }

    /// The summary of two disjoint classes made one.
    pub(crate) fn merge(language: &L, one: &Summary<L>, other: &Summary<L>) -> Summary<L> {
        let mut heads: [Option<(L::Head, u32)>; 2] = one.heads;
        for found in other.heads.into_iter().flatten() {
            if heads.contains(&Some(found)) {
                continue;
            }
            match heads {
                [None, _] => heads[0] = Some(found),
                [Some(first), None] => {
                    heads = if head_order(language, found, first) == Ordering::Less {
                        [Some(found), Some(first)]
                    } else {
                        [Some(first), Some(found)]
                    };
                }
                [Some(first), Some(second)] => {
                    if head_order(language, found, first) == Ordering::Less {
                        heads = [Some(found), Some(first)];
                    } else if head_order(language, found, second) == Ordering::Less {
                        heads[1] = Some(found);
                    }
                }
            }
        }
        Summary {
            values: one.values + other.values,
            least: least(language, one.least, other.least),
            least_headed: least(language, one.least_headed, other.least_headed),
            heads,
            least_waits: least(language, one.least_waits, other.least_waits),
            least_hole: least(language, one.least_hole, other.least_hole),
        }
    }

    /// The class's one head with its number of parts, where it has one
    /// (`the_head`).
    pub(crate) fn the_head(&self) -> Option<(L::Head, u32)> {
        match self.heads {
            [Some(head), None] => Some(head),
            _ => None,
        }
    }

    /// The canonical member of the class's values (`canonical`): the least
    /// of those of its head, where it has one head, else the least.
    pub(crate) fn canonical(&self) -> Option<L::Value> {
        match self.the_head() {
            Some(_) => self.least_headed,
            None => self.least,
        }
    }
}

/// A node of a forest: a link to another member, or a root with the size
/// of its class and what it keeps.
#[derive(Clone, Debug)]
enum Node<V, P> {
    Link(V),
    Root { size: u32, kept: P },
}

/// An entry of a forest: its node, and the next member of its class, the
/// members of a class a ring.
#[derive(Clone, Debug)]
struct Entry<V, P> {
    node: Node<V, P>,
    next: V,
}

/// A union-find over values, each root keeping `P`. A value with no entry
/// is a class of its own. The members of each class are a ring, which a
/// union splices in two writes: a class is read in the steps of its size.
#[derive(Clone, Debug)]
pub(crate) struct Forest<V, P> {
    nodes: Map<V, Entry<V, P>>,
}

impl<V: Copy + Eq + std::hash::Hash, P> Forest<V, P> {
    pub(crate) fn new() -> Self {
        Forest { nodes: Map::new() }
    }

    /// Whether `value` has an entry.
    pub(crate) fn holds(&self, value: V) -> bool {
        self.nodes.contains_key(&value)
    }

    /// The root of `value`'s class, where `value` has an entry.
    pub(crate) fn root(&self, value: V) -> Option<V> {
        let mut at = value;
        loop {
            match &self.nodes.get(&at)?.node {
                Node::Link(next) => at = *next,
                Node::Root { .. } => return Some(at),
            }
        }
    }

    /// What the root `root` keeps.
    pub(crate) fn kept(&self, root: V) -> &P {
        match self.nodes.get(&root).map(|entry| &entry.node) {
            Some(Node::Root { kept, .. }) => kept,
            _ => panic!("not a root of the forest"),
        }
    }

    pub(crate) fn kept_mut(&mut self, root: V) -> &mut P {
        match self.nodes.get_mut(&root).map(|entry| &mut entry.node) {
            Some(Node::Root { kept, .. }) => kept,
            _ => panic!("not a root of the forest"),
        }
    }

    /// `value`, which has no entry, as a root of its own class.
    pub(crate) fn add_root(&mut self, value: V, kept: P) {
        let earlier = self.nodes.insert(
            value,
            Entry {
                node: Node::Root { size: 1, kept },
                next: value,
            },
        );
        debug_assert!(earlier.is_none(), "a value of the forest added twice");
    }

    /// The classes of the two roots made one, keeping `kept`: the root
    /// of the larger stays root, and the two rings are spliced into one.
    /// Gives the root that stays.
    pub(crate) fn join(&mut self, one: V, other: V, kept: P) -> V {
        let size_of = |forest: &Self, root: V| match forest.nodes.get(&root).map(|e| &e.node) {
            Some(Node::Root { size, .. }) => *size,
            _ => panic!("not a root of the forest"),
        };
        let (one_size, other_size) = (size_of(self, one), size_of(self, other));
        let (stays, goes) = if other_size > one_size {
            (other, one)
        } else {
            (one, other)
        };
        let stays_next = self.nodes[&stays].next;
        let goes_next = self.nodes[&goes].next;
        self.nodes.insert(
            goes,
            Entry {
                node: Node::Link(stays),
                next: stays_next,
            },
        );
        self.nodes.insert(
            stays,
            Entry {
                node: Node::Root {
                    size: one_size + other_size,
                    kept,
                },
                next: goes_next,
            },
        );
        stays
    }

    /// Every value with an entry, with its root.
    pub(crate) fn members(&self) -> impl Iterator<Item = (V, V)> + '_ {
        self.nodes
            .keys()
            .map(|value| (*value, self.root(*value).expect("a key of the forest")))
    }

    /// The members of the class of `value`, which has an entry: its ring,
    /// from `value` round.
    pub(crate) fn class(&self, value: V) -> impl Iterator<Item = V> + '_ {
        let mut at = Some(value);
        std::iter::from_fn(move || {
            let here = at?;
            let next = self.nodes[&here].next;
            at = (next != value).then_some(next);
            Some(here)
        })
    }
}
