//! The structures every crate of the compiler uses.

#![feature(auto_traits, negative_impls)]

mod chains;
mod column;
mod content;
mod disk;
mod graph;
mod hash;
mod id;
mod identity;
pub mod integer;
mod intern;
mod interner;
mod lines;
mod map;
mod marks;
mod memo;
mod names;
pub mod natural;
mod numbering;
mod order;
mod persistent;
mod persistent_maps;
mod queue;
mod recorded;
mod sets;
mod shareable;
mod slots;
mod stack;

pub use chains::{Chains, Link, List};
pub use column::Column;
pub use content::{
    ContentOrder, Contents, InText, LocalStore, NamesLocalStore, NoStores, Store, Stores,
};
pub use disk::{ByteReader, ByteWriter, Damaged, OnDisk};
pub use graph::strongly_connected;
pub use hash::{WordBuildHasher, WordHasher, hash_words};
pub use id::{Id, Table};
pub use identity::{Identified, Identity};
pub use integer::{Integer, Rational};
pub use intern::InternTable;
pub use interner::Interner;
pub use lines::{LineColumn, Lines, find_byte};
/// The derive of `OnDisk` (`luminus_rule`, `on_disk.rs`).
pub use luminus_rule::OnDisk;
pub use map::{Bucket, Entry, Map, OccupiedEntry, Set, VacantEntry};
pub use marks::Marks;
pub use memo::Memo;
pub use names::{Name, Names};
pub use numbering::{Numbering, numbered};
pub use order::{Element, Label, LabelSet, OrderList, SetNode};
pub use persistent::PersistentMap;
pub use persistent_maps::{MapNode, MapRoot, PersistentMaps};
pub use queue::Queue;
pub use recorded::{MEASURE, append, measure_file, measured};
pub use sets::{InternedSet, InternedSets, TreapNode};
pub use shareable::{
    Arena, Array, Boxed, Dictionary, Filled, Handle, Interned, Kept, Shareable, Slot, Tally, Trie,
    TrieNode, Writer,
};
pub use slots::Slots;
pub use stack::{CROSSINGS, GrowingStack, Stacks, deeper, here, native_floor, thread_counts};
