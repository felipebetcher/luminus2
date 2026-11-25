//! The order by structure: two data compared by what they hold, never by
//! when they were made.
//!
//! Two values of a type compare by their variant, in the order the type
//! declares them, then field by field, in the order written. A number
//! compares as a number. A handle compares what it points to, read in the
//! store `Contents` names for its kind, and two handles that are one
//! handle are equal at once, with no walk. A set compares its items, each
//! sorted by this order. So the order reads content and leaves out no
//! field: it is what the types say, the same in every build and every
//! run. `#[derive(ContentOrder)]` (`luminus_rule`) writes it for a
//! structure, from a walk of every field.
//!
//! What a handle points to never changes: a node of a store is pushed
//! once and never written again. So the order of two data is fixed once
//! both are made, whatever is pushed after.
//!
//! A handle of a store that is one of many of its kind (a term or a site
//! of a block, where each block is a store of its own) is a number of
//! that store alone, so its kind does not say where its content is. A
//! structure that holds one holds beside it, in an earlier field, what
//! names the store (`NamesLocalStore`, the field marked `#[store]`): the
//! fields after that one compare inside the store it names
//! (`Contents::within`). They compare only where the two names were
//! equal, so one store serves both sides, and the order stays a function
//! of content.
//!
//! A hole of the engine compares by what its maker said of it, which the
//! engine alone knows: the engine hands its comparison in `Contents`
//! (`Contents::with_holes`). An order a rule reads where no hole can be
//! met is handed none; a set that may hold a hole, a rule reads in order
//! through the engine (`luminus_rules`, `in_order`).
//!
//! Time: the common prefix of the two data, stopping at the first
//! difference or at the first handle they share; a set, its items sorted,
//! O(n log n) comparisons. Space: none but the stack of the walk, as deep
//! as the data.

use std::any::{Any, TypeId};
use std::cmp::Ordering;

use crate::sets::{InternedSet, InternedSets};
use crate::shareable::{Arena, Handle, Interned};

/// The order by structure of a type: its variant, then its fields in
/// order, each by its own order by structure.
pub trait ContentOrder {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering;
}

/// Where the content of each kind of handle is: one line for each store
/// a datum reaches (`contents!`). A store is an `Arena`, an `Interned` or
/// an `InternedSets`.
pub trait Stores {
    /// The store whose handles are of `kind`, the `TypeId` of the handle
    /// type (`Handle<T>`, `InternedSet<T>`).
    fn store(&self, kind: TypeId) -> Option<&dyn Any>;

    /// The local store a world holds as a field of its own, by the
    /// `TypeId` of the type that names it there (`contents!`, `local:`):
    /// the block in work, the store of terms that grows.
    fn local(&self, name: TypeId) -> Option<&dyn LocalStore> {
        let _ = name;
        None
    }
}

/// A world that holds no store: what a datum made of numbers alone is
/// compared in.
pub struct NoStores;

impl Stores for NoStores {
    fn store(&self, _: TypeId) -> Option<&dyn Any> {
        None
    }
}

/// A store whose handles are numbers of that store alone: one of many of
/// its kind, as the terms and the sites of each block are. Its handles
/// compare inside it, where a datum names it (`NamesLocalStore`).
pub trait LocalStore {
    /// Two handles of `kind` of this store, given by their words, by what
    /// they hold.
    fn compare(&self, kind: TypeId, first: u64, second: u64, contents: &Contents<'_>) -> Ordering;
}

/// What names the local store the fields after it in a structure are
/// read in: the field `#[derive(ContentOrder)]` marks `#[store]`.
pub trait NamesLocalStore {
    /// The store, found through the stores of the world.
    fn store<'a>(&self, contents: &Contents<'a>) -> &'a dyn LocalStore;
}

/// What a comparison reads: the stores of a world, the local store a
/// field before named, and, where the engine compares, its order of
/// holes.
#[derive(Clone, Copy)]
pub struct Contents<'a> {
    stores: &'a dyn Stores,
    local: Option<&'a dyn LocalStore>,
    holes: Option<&'a dyn Fn(u32, u32) -> Ordering>,
}

impl<'a> Contents<'a> {
    /// The contents of `stores`, with no hole to compare.
    #[must_use]
    pub fn of(stores: &'a dyn Stores) -> Contents<'a> {
        Contents {
            stores,
            local: None,
            holes: None,
        }
    }

    /// The contents of `stores`, with the engine's order of two holes by
    /// what their makers said, given their words.
    #[must_use]
    pub fn with_holes(
        stores: &'a dyn Stores,
        holes: &'a dyn Fn(u32, u32) -> Ordering,
    ) -> Contents<'a> {
        Contents {
            stores,
            local: None,
            holes: Some(holes),
        }
    }

    /// Two holes, by the words the engine gave them.
    ///
    /// # Panics
    ///
    /// Where no order of holes was handed: the order is read outside the
    /// engine, of data that holds a hole.
    #[must_use]
    pub fn holes(&self, first: u32, second: u32) -> Ordering {
        let holes = self.holes.expect(
            "a hole met by an order read outside the engine: what holds a hole is compared by the engine",
        );
        holes(first, second)
    }

    /// The store a world names for handles of `kind`: where a datum that
    /// names a local store (`NamesLocalStore`) finds it.
    #[must_use]
    pub fn store(&self, kind: TypeId) -> Option<&'a dyn Any> {
        self.stores.store(kind)
    }

    /// The local store the world names by `N` (`Stores::local`).
    ///
    /// # Panics
    ///
    /// Where the world names none: add it to its `contents!`, `local:`.
    #[must_use]
    pub fn local<N: 'static>(&self) -> &'a dyn LocalStore {
        self.stores.local(TypeId::of::<N>()).unwrap_or_else(|| {
            panic!(
                "the world names no local store `{}`: add it to its `contents!`, `local:`",
                std::any::type_name::<N>()
            )
        })
    }

    /// These contents, with `store` the local store the fields after its
    /// name compare in.
    #[must_use]
    pub fn within(self, store: &'a dyn LocalStore) -> Contents<'a> {
        Contents {
            local: Some(store),
            ..self
        }
    }

    /// Two handles of `kind` of the local store in force, by their words.
    ///
    /// # Panics
    ///
    /// Where no field before named one: a structure holds such a handle
    /// with no `#[store]` field before it.
    #[must_use]
    pub fn in_local_store(&self, kind: TypeId, first: u64, second: u64) -> Ordering {
        let store = self.local.expect(
            "a handle of a local store compared where no field before it named the store: mark that field `#[store]`",
        );
        store.compare(kind, first, second, self)
    }

    /// What `handle` points to, in the store the world names for it.
    ///
    /// # Panics
    ///
    /// Where the world names no store of `T`, or one that is no arena.
    #[must_use]
    pub fn get<T: 'static>(&self, handle: Handle<T>) -> &'a T {
        let store = self
            .stores
            .store(TypeId::of::<Handle<T>>())
            .unwrap_or_else(|| {
                panic!(
                    "the world names no store of `{}`: add it to its `contents!`",
                    std::any::type_name::<T>()
                )
            });
        if let Some(arena) = store.downcast_ref::<Arena<T>>() {
            arena.get(handle)
        } else if let Some(interned) = store.downcast_ref::<Interned<T>>() {
            interned.values.get(handle)
        } else {
            panic!("the store of `{}` is no arena", std::any::type_name::<T>())
        }
    }
}

/// The kind of handle a store gives: what `contents!` keys it by.
pub trait Store: Any {
    fn handles(&self) -> TypeId;
}

impl<T: 'static> Store for Arena<T> {
    fn handles(&self) -> TypeId {
        TypeId::of::<Handle<T>>()
    }
}

impl<T: 'static> Store for Interned<T> {
    fn handles(&self) -> TypeId {
        TypeId::of::<Handle<T>>()
    }
}

impl<T: 'static> Store for InternedSets<T> {
    fn handles(&self) -> TypeId {
        TypeId::of::<InternedSet<T>>()
    }
}

/// The stores of a world, one line for each: `contents!(World<'_>:
/// values, terms.nodes)` reads each named field of the world, or a field
/// of a field, as a store. After `; local:` it names each local store the
/// world holds by a type of its own (`Contents::local`). After
/// `; within:` it names a world it holds, which answers for every store
/// and local store the line does not name: a world over another names
/// only its own.
#[macro_export]
macro_rules! contents {
    ($world:ty : $($($field:ident).+),* $(,)?
        $(; local: $($name:ty = $($local:ident).+),* $(,)?)?
        $(; within: $($inner:ident).+)?) => {
        impl $crate::Stores for $world {
            fn store(&self, kind: ::std::any::TypeId) -> ::std::option::Option<&dyn ::std::any::Any> {
                $(
                    if $crate::Store::handles(&self.$($field).+) == kind {
                        return ::std::option::Option::Some(&self.$($field).+);
                    }
                )*
                ::std::option::Option::None
                    $(.or_else(|| $crate::Stores::store(&self.$($inner).+, kind)))?
            }
            fn local(
                &self,
                name: ::std::any::TypeId,
            ) -> ::std::option::Option<&dyn $crate::LocalStore> {
                let _ = name;
                $($(
                    if name == ::std::any::TypeId::of::<$name>() {
                        return ::std::option::Option::Some(&self.$($local).+);
                    }
                )*)?
                ::std::option::Option::None
                    $(.or_else(|| $crate::Stores::local(&self.$($inner).+, name)))?
            }
        }
    };
}

impl<T: ContentOrder + 'static> ContentOrder for Handle<T> {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        contents
            .get(*self)
            .content_cmp(contents.get(*other), contents)
    }
}

/// A kind whose ids are places in the text: a table the reader of the
/// source fills in the order of the text, so an id's index is where the
/// thing stands. Its crate says so of its own kinds; an id of any other
/// table has no order by structure, since its index is a number of
/// creation.
pub trait InText {}

impl<T: InText> ContentOrder for crate::Id<T> {
    fn content_cmp(&self, other: &Self, _: &Contents<'_>) -> Ordering {
        self.index().cmp(&other.index())
    }
}

impl<T: ContentOrder + Eq + std::hash::Hash + 'static> ContentOrder for InternedSet<T> {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        let sets = contents
            .stores
            .store(TypeId::of::<InternedSet<T>>())
            .and_then(|store| store.downcast_ref::<InternedSets<T>>())
            .unwrap_or_else(|| {
                panic!(
                    "the world names no sets of `{}`: add them to its `contents!`",
                    std::any::type_name::<T>()
                )
            });
        let order = |first: &T, second: &T| first.content_cmp(second, contents);
        let (first, second) = (sets.items_by(*self, order), sets.items_by(*other, order));
        first
            .iter()
            .zip(&second)
            .map(|(one, another)| one.content_cmp(another, contents))
            .find(|ordering| ordering.is_ne())
            .unwrap_or_else(|| first.len().cmp(&second.len()))
    }
}

macro_rules! as_numbers {
    ($($number:ty),*) => {
        $(
            impl ContentOrder for $number {
                fn content_cmp(&self, other: &Self, _: &Contents<'_>) -> Ordering {
                    self.cmp(other)
                }
            }
        )*
    };
}

as_numbers!(
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    i8,
    i16,
    i32,
    i64,
    i128,
    isize,
    std::num::NonZeroU32,
    std::num::NonZeroU64,
    bool,
    char,
    ()
);

impl ContentOrder for str {
    fn content_cmp(&self, other: &Self, _: &Contents<'_>) -> Ordering {
        self.cmp(other)
    }
}

/// What holds nothing compares equal.
impl<T: ?Sized> ContentOrder for std::marker::PhantomData<T> {
    fn content_cmp(&self, _: &Self, _: &Contents<'_>) -> Ordering {
        Ordering::Equal
    }
}

impl<T: ContentOrder + ?Sized> ContentOrder for &T {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        (**self).content_cmp(*other, contents)
    }
}

impl<T: ContentOrder + ?Sized> ContentOrder for Box<T> {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        (**self).content_cmp(other, contents)
    }
}

impl<T: ContentOrder> ContentOrder for [T] {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        self.iter()
            .zip(other)
            .map(|(one, another)| one.content_cmp(another, contents))
            .find(|ordering| ordering.is_ne())
            .unwrap_or_else(|| self.len().cmp(&other.len()))
    }
}

impl<T: ContentOrder, const N: usize> ContentOrder for [T; N] {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        self.as_slice().content_cmp(other.as_slice(), contents)
    }
}

impl<T: ContentOrder> ContentOrder for Vec<T> {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        self.as_slice().content_cmp(other.as_slice(), contents)
    }
}

/// None first, as a type that declares `None` first.
impl<T: ContentOrder> ContentOrder for Option<T> {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        match (self, other) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(one), Some(another)) => one.content_cmp(another, contents),
        }
    }
}

macro_rules! tuples {
    ($(($($name:ident $index:tt),+)),*) => {
        $(
            impl<$($name: ContentOrder),+> ContentOrder for ($($name,)+) {
                fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
                    Ordering::Equal
                        $(.then_with(|| self.$index.content_cmp(&other.$index, contents)))+
                }
            }
        )*
    };
}

tuples!(
    (A 0),
    (A 0, B 1),
    (A 0, B 1, C 2),
    (A 0, B 1, C 2, D 3),
    (A 0, B 1, C 2, D 3, E 4),
    (A 0, B 1, C 2, D 3, E 4, F 5)
);

#[cfg(test)]
mod tests {
    use super::*;

    /// A node over a leaf, as a term's store holds it.
    type Node = (u32, Option<Handle<(u32, ())>>);

    struct World {
        nodes: Interned<Node>,
        leaves: Arena<(u32, ())>,
    }

    contents!(World: nodes, leaves);

    /// Two handles compare what they point to, whichever was pushed
    /// first.
    #[test]
    fn a_handle_compares_its_content() {
        let world = World {
            nodes: Interned::new(),
            leaves: Arena::new(),
        };
        let (late, early) = (world.leaves.push((9, ())), world.leaves.push((1, ())));
        let first = world.nodes.intern((4, Some(late)));
        let second = world.nodes.intern((4, Some(early)));
        let contents = Contents::of(&world);
        assert_eq!(first.content_cmp(&second, &contents), Ordering::Greater);
        assert_eq!(second.content_cmp(&first, &contents), Ordering::Less);
        assert_eq!(first.content_cmp(&first, &contents), Ordering::Equal);
    }

    /// A set compares its items sorted, never its shape.
    #[test]
    fn a_set_compares_its_items() {
        struct Sets {
            sets: InternedSets<u32>,
        }
        contents!(Sets: sets);
        let world = Sets {
            sets: InternedSets::new(),
        };
        let small = world.sets.of([3, 1]);
        let large = world.sets.of([1, 4]);
        let contents = Contents::of(&world);
        assert_eq!(small.content_cmp(&large, &contents), Ordering::Less);
        assert_eq!(
            world.sets.of([1]).content_cmp(&small, &contents),
            Ordering::Less
        );
    }
}
