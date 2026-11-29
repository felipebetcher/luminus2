//! The types of the library whose constructors the rules read by
//! their place, where no shape tells them apart: the sign and the width
//! of an integer, the precision of a float, a `Bool`, the two
//! constructors of the `Integer` and those of a `Result`. Each is an enum
//! of one table, which numbers its constructors and names them; a rule
//! reads a constructor through it and never by a bare number.
//!
//! The role that declares each type checks that its constructors are
//! these names in this order (`luminus_checker_state`, `roles.rs`,
//! `constructor_names`): a library that reorders them, renames one or
//! adds one is refused where it declares them (LUS1015), and no answer
//! follows the order in which it lists them. `layout_node.rs` names the
//! constructors of `Layout` and of the kind of a scalar the same way.
//! A count of lanes is read otherwise, by the library's `count`
//! (`layout.rs`), and needs no name.
//!
//! `ListForm` is the `List` of the prelude, and `ContentForm` its
//! `Content`, whose constructors also differ by their shape: each role
//! checks the names here and the shape at these numbers (`luminus_rules`,
//! `known.rs`, `is_list`, `is_content`), and every rule that builds or
//! reads one names its constructor through it.
//!
//! Time: O(1) for each reading.

/// A type of constructors of no field read by their place: the enum,
/// the names in order, and its reading both ways.
macro_rules! enumeration {
    ($(#[$meta:meta])* $enum:ident { $($(#[$variant_meta:meta])* $number:literal $variant:ident),* $(,)? }) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum $enum {
            $($(#[$variant_meta])* $variant,)*
        }

        impl $enum {
            /// The names of the constructors, in the order the library
            /// declares them.
            pub const NAMES: &'static [&'static str] = &[$(stringify!($variant)),*];

            /// The constructor of a number; none past the last.
            #[must_use]
            #[inline]
            pub fn of_number(number: u32) -> Option<Self> {
                match number {
                    $($number => Some(Self::$variant),)*
                    _ => None,
                }
            }

            /// The number of the constructor.
            #[must_use]
            #[inline]
            pub fn number(self) -> u32 {
                match self {
                    $(Self::$variant => $number,)*
                }
            }
        }
    };
}

enumeration! {
    /// `Sign` of `fixed_integers.lus`.
    Sign {
        0 Unsigned,
        1 Signed,
    }
}

enumeration! {
    /// `Width` of `fixed_integers.lus`.
    Width {
        0 Bits8,
        1 Bits16,
        2 Bits32,
        3 Bits64,
    }
}

impl Width {
    /// The bits of an integer of the width.
    #[must_use]
    #[inline]
    pub fn bits(self) -> u32 {
        8 << self.number()
    }
}

enumeration! {
    /// `Precision` of `floats.lus`.
    Precision {
        0 Single,
        1 Double,
    }
}

impl Precision {
    /// The bytes of a float of the precision.
    #[must_use]
    #[inline]
    pub fn bytes(self) -> u64 {
        match self {
            Self::Single => 4,
            Self::Double => 8,
        }
    }
}

enumeration! {
    /// `Bool` of the prelude: the flag of a number in a layout, and what
    /// `whole` of a layout gives.
    Bool {
        0 Yes,
        1 No,
    }
}

impl Bool {
    /// The constructor of a truth.
    #[must_use]
    #[inline]
    pub fn of(holds: bool) -> Self {
        match holds {
            true => Self::Yes,
            false => Self::No,
        }
    }
}

enumeration! {
    /// The constructors of the `Integer` of the prelude: `.Negative(b)`
    /// is `-(b + 1)`, and `.NonNegative(a)` is `a`, as the equations of
    /// `signed_difference` state (`known.rs` checks them).
    IntegerForm {
        0 NonNegative,
        1 Negative,
    }
}

enumeration! {
    /// `Result` of the prelude, which `rep` of a value of several
    /// constructors is a chain of (`rep.rs`).
    ResultSide {
        0 Ok,
        1 Error,
    }
}

enumeration! {
    /// `List` of the prelude: the empty list, of no field, and an item
    /// prepended to a list (`known.rs`, `is_list`).
    ListForm {
        0 Nil,
        1 Prepend,
    }
}

enumeration! {
    /// `Content` of the prelude: a cell that holds nothing, of no field,
    /// and one that holds a value (`known.rs`, `is_content`).
    ContentForm {
        0 Uninitialized,
        1 Initialized,
    }
}

enumeration! {
    /// `Bound` of `invariant.lus`, the bound of a `Mask`: above every
    /// level, of no field, and below a level, of one (`known.rs`,
    /// `is_mask`).
    BoundForm {
        0 Top,
        1 At,
    }
}
