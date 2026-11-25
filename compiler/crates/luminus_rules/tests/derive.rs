//! `#[derive(Datum)]`, `#[derive(Identity)]` and `#[derive(ContentOrder)]`
//! on the shapes a language writes: a datum's parts give it back, through
//! its word, and the order by structure reads the variant, then the
//! fields, and a handle by what it points to.

use std::cmp::Ordering;

use luminus_rules::{Arena, ContentOrder, Contents, Datum, Erased, Identity, NoStores, contents};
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

#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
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

#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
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

/// A unit structure is a datum of no parts.
#[test]
fn a_unit_structure_is_a_datum() {
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, luminus_rules::Datum)]
    struct Alone;
    let () = Alone.parts();
    assert_eq!(Alone::from_parts(()), Alone);
}

#[derive(Clone, Copy, Identity, Datum)]
struct Marked {
    leaf: Handle<(u32, ())>,
    flag: bool,
    small: u8,
}

/// A structure of three fields of different widths packs into one word
/// and comes back from it.
#[test]
fn three_fields_pack_into_a_word() {
    let world = Leaves {
        leaves: Arena::new(),
    };
    let marked = Marked {
        leaf: world.leaves.push((4, ())),
        flag: true,
        small: 200,
    };
    let back: Marked = Erased::of(marked).read().expect("a `Marked`");
    assert!(back.identical(&marked));
    let other = Marked {
        small: 199,
        ..marked
    };
    assert!(!Erased::of(other).identical(&Erased::of(marked)));
}

/// An enum of 300 variants.
#[rustfmt::skip]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
enum Many {
    Variant0, Variant1, Variant2, Variant3, Variant4, Variant5, Variant6, Variant7, Variant8, Variant9,
    Variant10, Variant11, Variant12, Variant13, Variant14, Variant15, Variant16, Variant17, Variant18, Variant19,
    Variant20, Variant21, Variant22, Variant23, Variant24, Variant25, Variant26, Variant27, Variant28, Variant29,
    Variant30, Variant31, Variant32, Variant33, Variant34, Variant35, Variant36, Variant37, Variant38, Variant39,
    Variant40, Variant41, Variant42, Variant43, Variant44, Variant45, Variant46, Variant47, Variant48, Variant49,
    Variant50, Variant51, Variant52, Variant53, Variant54, Variant55, Variant56, Variant57, Variant58, Variant59,
    Variant60, Variant61, Variant62, Variant63, Variant64, Variant65, Variant66, Variant67, Variant68, Variant69,
    Variant70, Variant71, Variant72, Variant73, Variant74, Variant75, Variant76, Variant77, Variant78, Variant79,
    Variant80, Variant81, Variant82, Variant83, Variant84, Variant85, Variant86, Variant87, Variant88, Variant89,
    Variant90, Variant91, Variant92, Variant93, Variant94, Variant95, Variant96, Variant97, Variant98, Variant99,
    Variant100, Variant101, Variant102, Variant103, Variant104, Variant105, Variant106, Variant107, Variant108, Variant109,
    Variant110, Variant111, Variant112, Variant113, Variant114, Variant115, Variant116, Variant117, Variant118, Variant119,
    Variant120, Variant121, Variant122, Variant123, Variant124, Variant125, Variant126, Variant127, Variant128, Variant129,
    Variant130, Variant131, Variant132, Variant133, Variant134, Variant135, Variant136, Variant137, Variant138, Variant139,
    Variant140, Variant141, Variant142, Variant143, Variant144, Variant145, Variant146, Variant147, Variant148, Variant149,
    Variant150, Variant151, Variant152, Variant153, Variant154, Variant155, Variant156, Variant157, Variant158, Variant159,
    Variant160, Variant161, Variant162, Variant163, Variant164, Variant165, Variant166, Variant167, Variant168, Variant169,
    Variant170, Variant171, Variant172, Variant173, Variant174, Variant175, Variant176, Variant177, Variant178, Variant179,
    Variant180, Variant181, Variant182, Variant183, Variant184, Variant185, Variant186, Variant187, Variant188, Variant189,
    Variant190, Variant191, Variant192, Variant193, Variant194, Variant195, Variant196, Variant197, Variant198, Variant199,
    Variant200, Variant201, Variant202, Variant203, Variant204, Variant205, Variant206, Variant207, Variant208, Variant209,
    Variant210, Variant211, Variant212, Variant213, Variant214, Variant215, Variant216, Variant217, Variant218, Variant219,
    Variant220, Variant221, Variant222, Variant223, Variant224, Variant225, Variant226, Variant227, Variant228, Variant229,
    Variant230, Variant231, Variant232, Variant233, Variant234, Variant235, Variant236, Variant237, Variant238, Variant239,
    Variant240, Variant241, Variant242, Variant243, Variant244, Variant245, Variant246, Variant247, Variant248, Variant249,
    Variant250, Variant251, Variant252, Variant253, Variant254, Variant255, Variant256, Variant257, Variant258, Variant259,
    Variant260, Variant261, Variant262, Variant263, Variant264, Variant265, Variant266, Variant267, Variant268, Variant269,
    Variant270, Variant271, Variant272, Variant273, Variant274, Variant275, Variant276, Variant277, Variant278, Variant279,
    Variant280, Variant281, Variant282, Variant283, Variant284, Variant285, Variant286, Variant287, Variant288, Variant289,
    Variant290, Variant291, Variant292, Variant293, Variant294, Variant295, Variant296, Variant297, Variant298, Variant299,
}

/// An enum's position is the smallest number that holds it: a `u8` up to
/// 256 variants, a `u16` up to 65,536.
#[test]
fn an_enum_is_its_position_in_the_smallest_number() {
    let _: u8 = Colour::Blue.parts();
    let last: u16 = Many::Variant299.parts();
    assert_eq!(last, 299);
    for many in [
        Many::Variant0,
        Many::Variant255,
        Many::Variant256,
        Many::Variant299,
    ] {
        assert_eq!(Erased::of(many).read::<Many>(), Some(many));
    }
}
