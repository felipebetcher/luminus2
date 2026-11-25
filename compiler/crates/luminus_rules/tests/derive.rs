//! `#[derive(Datum)]` and `#[derive(Identity)]` on the shapes a language
//! writes: a datum's parts give it back, and the order by structure reads
//! the variant, then the fields, and a handle by what it points to.

use std::cmp::Ordering;

use luminus_rules::{Arena, ContentOrder, Contents, Datum, Identity, NoStores, contents};
use luminus_structures::Handle;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
enum Colour {
    Red,
    Green,
    Blue,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Wrapped(u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Pair {
    left: u32,
    right: Colour,
}

/// A datum is its parts: each variant and each field comes back.
#[test]
fn a_datum_is_its_parts() {
    for colour in [Colour::Red, Colour::Green, Colour::Blue] {
        assert_eq!(Colour::from_parts(colour.parts()), colour);
    }
    assert_ne!(Colour::Red.parts(), Colour::Blue.parts());
    assert_eq!(Wrapped::from_parts(Wrapped(7).parts()), Wrapped(7));
    let pair = Pair {
        left: 3,
        right: Colour::Green,
    };
    assert_eq!(Pair::from_parts(pair.parts()), pair);
    assert_ne!(
        pair.parts(),
        Pair {
            left: 3,
            right: Colour::Blue
        }
        .parts()
    );
}

#[derive(Clone, Copy, Debug, Identity)]
enum Tree {
    Leaf(u32),
    Branch(u32, u32),
}

/// An enum compares its variants in the order declared, then its fields
/// in the order written.
#[test]
fn an_enum_orders_by_variant_then_fields() {
    let contents = Contents::of(&NoStores);
    let order = |one: Tree, other: Tree| one.content_cmp(&other, &contents);
    assert_eq!(order(Tree::Leaf(9), Tree::Branch(0, 0)), Ordering::Less);
    assert_eq!(
        order(Tree::Branch(1, 5), Tree::Branch(2, 0)),
        Ordering::Less
    );
    assert_eq!(
        order(Tree::Branch(1, 3), Tree::Branch(1, 2)),
        Ordering::Greater
    );
    assert_eq!(order(Tree::Leaf(4), Tree::Leaf(4)), Ordering::Equal);
}

#[derive(Clone, Copy, Debug, Identity)]
struct Named(Handle<(u32, ())>);

struct Leaves {
    leaves: Arena<(u32, ())>,
}

contents!(Leaves: leaves);

/// A structure that holds a handle compares what the handle points to,
/// whichever was pushed first.
#[test]
fn a_handle_orders_by_its_content() {
    let world = Leaves {
        leaves: Arena::new(),
    };
    let late = Named(world.leaves.push((9, ())));
    let early = Named(world.leaves.push((1, ())));
    let contents = Contents::of(&world);
    assert_eq!(late.content_cmp(&early, &contents), Ordering::Greater);
    assert_eq!(early.content_cmp(&late, &contents), Ordering::Less);
    assert_eq!(late.content_cmp(&late, &contents), Ordering::Equal);
}
