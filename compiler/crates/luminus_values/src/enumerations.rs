//! The types of the library whose constructors the rules read or build
//! by their place: the sign and the width of an integer, the precision
//! of a float, a `Bool`, the `Natural`, the `Integer`, a `List`, a
//! `Content`, an `Option`, a `Result`, a `Decision`, the bound of a mask,
//! the kind of an invariant, why a value of bytes is kept, the order of an
//! atomic instruction and the operation of an update in place. Each is an
//! enum of one table, which numbers its constructors and names them. A
//! constructor's number is a `ConstructorNumber`, which a literal cannot
//! match and which only this table makes from a number
//! (`luminus_tidy`, `raw_constructor_number`), so a
//! rule reads and builds a constructor of these types through it and
//! never by a bare number.
//!
//! The role that declares each type checks that its constructors are
//! these names in this order (`luminus_names`, `role_table.rs`, the row
//! of the role, read by `names_fit`): a library that reorders them, renames one or
//! adds one is refused where it declares them (LUS1015), and no answer
//! follows the order in which it lists them. Where their shapes differ
//! too, the shape at these numbers is checked by the rule of the role
//! (`luminus_rules`, `known.rs`: `is_natural`, `is_list`, `is_content`,
//! `is_mask`, `is_opened`), or by the type its text states at a number
//! (`luminus_names`, `role_table.rs`, `Kind`). `layout_node.rs` names the
//! constructors of `Layout` and of the kind of a scalar the same way. A
//! count of lanes is read otherwise, by the library's `count`
//! (`layout.rs`), and needs no name.
//!
//! Time: O(1) for each reading.
//!
//! tidy(raw_constructor_number): the table of the types of the library read by the place of their
//! constructors

use luminus_terms::ConstructorNumber;

/// A type whose constructors are read by their place: the enum, the
/// names in order, and its reading both ways.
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

            /// Every constructor, in the order the library declares them.
            pub const ALL: &'static [Self] = &[$(Self::$variant),*];

            /// The constructor of a number; none past the last.
            #[must_use]
            #[inline]
            pub fn of_number(number: ConstructorNumber) -> Option<Self> {
                match number.raw() {
                    $($number => Some(Self::$variant),)*
                    _ => None,
                }
            }

            /// The number of the constructor.
            #[must_use]
            #[inline]
            pub fn number(self) -> ConstructorNumber {
                ConstructorNumber::of_raw(match self {
                    $(Self::$variant => $number,)*
                })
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
        match self {
            Self::Bits8 => 8,
            Self::Bits16 => 16,
            Self::Bits32 => 32,
            Self::Bits64 => 64,
        }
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

enumeration! {
    /// `Natural` of the prelude: zero, of no field, and the successor of
    /// one, of one (`known.rs`, `is_natural`). A closed number is read as
    /// these (`numbers.rs`, `constructor_parts`).
    NaturalForm {
        0 Zero,
        1 Successor,
    }
}

enumeration! {
    /// `Option` of the prelude: none, of no field, and some value, of
    /// one, as the `kept` of a shell names a constructor (`luminus_rules_typing`,
    /// `access.rs`).
    OptionForm {
        0 None,
        1 Some,
    }
}

enumeration! {
    /// `Decision` of the prelude: the proof of a proposition, and its
    /// refutation, each of one field, which the search for a disjunction
    /// takes apart (`luminus_checker_propositions`, `disjunction.rs`).
    DecisionForm {
        0 Yes,
        1 No,
    }
}

enumeration! {
    /// `Kind` of `invariant.lus`, who opens an invariant: any thread
    /// around one atomic instruction, of no field; one thread, of one;
    /// any thread around one instruction over one of some sequential
    /// cells, of one (`luminus_rules_use_count`, `replay/region.rs`).
    InvariantKind {
        0 Atomic,
        1 Local,
        2 Sequential,
    }
}

enumeration! {
    /// `Kept` of `bytes.lus`, why a value read off bytes is kept: alone,
    /// and exact at a value (`luminus_checker_propositions`, `valid/`).
    KeptForm {
        0 Alone,
        1 Exact,
    }
}

enumeration! {
    /// `MemoryOrder` of `atomic.lus`: the orders of C11, a key of each
    /// atomic instruction.
    MemoryOrder {
        0 Relaxed,
        1 Acquire,
        2 Release,
        3 AcquireRelease,
        4 Sequential,
    }
}

enumeration! {
    /// `ReadModifyWrite` of `atomic.lus`: the operation of an update in
    /// place, a key of `read_modify_write`.
    UpdateOperation {
        0 Sum,
        1 WrappingSum,
        2 Difference,
        3 Or,
        4 And,
    }
}
