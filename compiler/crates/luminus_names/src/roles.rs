//! The roles the compiler reads (`language/library.md`, Roles): one closed
//! list, `Role`, as rustc's lang items and Agda's builtins are; each has
//! the name `#[role(name)]` writes, which is the name of the declaration
//! that plays it in the library. That name is read by the attribute alone:
//! no scope is searched by it, so a file that binds the name to something
//! else changes no role.
//!
//! The run's table (`Roles`) holds the module and the statement of the one
//! declaration of each role, made from the syntax when the run loads
//! (`declared`). The roles a module plays are in its `Names`.
//!
//! A role whose type no rule of the kernel reads whole has that type
//! written beside its variant as source text (`Expected`): its names are
//! roles and its own binders, and `_` stands where the compiler reads
//! nothing.
//!
//! Time: O(1) for a lookup; `declared` is O(the attributes of a file).

use luminus_structures::Map;
use luminus_syntax::{Expression, Statement, StatementForm};
use luminus_terms::{Instruction, Known, NumberOf, Operation, Target};

macro_rules! roles {
    (@expected) => {
        None
    };
    (@expected $type_:literal) => {
        Some(Expected {
            type_: $type_,
            constructors: &[],
        })
    };
    (@expected $type_:literal { $($number:literal : $constructor:literal),* $(,)? }) => {
        Some(Expected {
            type_: $type_,
            constructors: &[$(($number, $constructor)),*],
        })
    };
    ($($variant:ident = $name:literal
        $(: $type_:literal $({ $($number:literal : $constructor:literal),* $(,)? })?)?,)*) => {
        /// A role the compiler reads.
        #[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, luminus_structures::OnDisk)]
        pub enum Role {
            $($variant,)*
        }

        impl Role {
            /// Every role, in the order of the table.
            pub const ALL: &[Role] = &[$(Self::$variant,)*];

            /// How many roles there are: a table by role holds as many.
            pub const COUNT: usize = Self::ALL.len();

            /// The name `#[role(name)]` writes.
            #[must_use]
            pub fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)*
                }
            }

            /// The role a name of `#[role(name)]` is, where it is one.
            #[must_use]
            pub fn of_name(text: &str) -> Option<Self> {
                match text {
                    $($name => Some(Self::$variant),)*
                    _ => None,
                }
            }

            /// The type a declaration that plays the role has, where no
            /// rule of the kernel checks it (`fits_expected`).
            #[must_use]
            pub fn expected(self) -> Option<Expected> {
                match self {
                    $(Self::$variant => roles!(@expected $($type_ $({ $($number : $constructor),* })?)?),)*
                }
            }
        }
    };
}

roles! {
    // The names the rules know (`luminus_kernel`, `known.rs`).
    Unit = "Unit",
    Empty = "Empty",
    Equal = "Equal",
    Equivalent = "Equivalent",
    Quotient = "Quotient",
    Objective = "Objective",
    Splits = "Splits",
    Capturable = "Capturable",
    NoSize = "NoSize",
    Plain = "Plain",
    NoMask = "NoMask",
    Depth = "depth",
    Nodes = "nodes",
    Computes = "Computes",
    Gives = "Gives",
    Natural = "Natural",
    Integer = "Integer",
    List = "List",
    Sign = "Sign",
    Width = "Width",
    FixedInteger = "FixedInteger",
    Part = "Part",
    Rational = "Rational",
    NaturalSum = "natural_sum",
    TruncatedDifference = "truncated_difference",
    Half = "half",
    QuotientCount = "quotient_count",
    RemainderCount = "remainder_count",
    NaturalProduct = "natural_product",
    PowerOfTwo = "power_of_two",
    NaturalLessOrEqual = "NaturalLessOrEqual",
    SignedDifference = "signed_difference",
    NaturalOf = "natural",
    IntegerOf = "integer",
    NaturalTotalQuotient = "natural_total_quotient",
    NaturalTotalRemainder = "natural_total_remainder",
    IntegerTotalQuotient = "integer_total_quotient",
    IntegerTotalRemainder = "integer_total_remainder",
    FlooredQuotient = "floored_quotient",
    Modulo = "modulo",
    IntegerMinimum = "integer_minimum",
    IntegerMaximum = "integer_maximum",
    // The declared formers the backend's table lays out, or the rules of
    // a record in a cell read (`luminus_kernel`, `layout.rs`, `cells.rs`),
    // and `Frozen`, which the search for tokens thaws (`tokens/frozen.rs`).
    Frozen = "Frozen": "function (T: Type = _, at: Pointer(T), content: Content(T)) -> ghost Type",
    Thread = "Thread",
    Array = "Array",
    Shell = "Shell",
    NamedPiece = "Piece": "ghost Type" { 0: "function (T: tracked Type = _, token: ghost T) -> Piece" },
    Option = "Option": "ghost function (T: Type) -> Type" { 0: "function (T: Type) -> Option(T)" },
    // What `main` is (`language/library.md`, `main`).
    Effects = "Effects": "function (done: List(Event)) -> tracked Type",
    Event = "Event": "ghost Type",
    Exited = "Exited": "tracked Type",
    Result = "Result": "ghost function (T: Type, E: Type) -> Type",
    Access = "Access",
    // The token of an invariant that is open, and the instructions of the
    // target an atomic region admits (`luminus_kernel`, `replay/region.rs`).
    Opened = "Opened",
    Fence = "fence",
    Load = "load",
    Store = "store",
    CompareExchange = "compare_exchange",
    ReadModifyWrite = "read_modify_write",
    RiseLoad = "rise_load",
    RiseStore = "rise_store",
    SequentialLoad = "sequential_load",
    SequentialStore = "sequential_store",
    SequentialCompareExchange = "sequential_compare_exchange",
    SequentialReadModifyWrite = "sequential_read_modify_write",
    // The formers of the backend's table, which `layout` reads
    // (`language/compilation.md`, Layout), and `layout` itself.
    Pointer = "Pointer",
    Byte = "Byte",
    Unaligned = "Unaligned",
    Pack = "pack",
    Unpack = "unpack",
    Float = "Float",
    LayoutOf = "layout",
    // A read and a write of a cell (`language/memory.md`).
    Allocate = "allocate",
    Read = "read": "function (T: free Type = _, at: Pointer(T), content: Content(T) = _, part: Part = _, full: Full(content) = _, access: Access(at, content, part = part) = _) -> (got: T, same: .Initialized(got) == content, access: Access(at, content, part = part))",
    MoveOut = "move_out": "function (T: linear Type = _, at: Pointer(T), content: Content(T) = _, full: Full(content) = _, access: Access(at, content) = _) -> (got: T, same: .Initialized(got) == content, access: Access(at, .Uninitialized))",
    Write = "write": "function (T: linear Type = _, at: Pointer(T), access: Access(at, .Uninitialized) = _, value: T) -> (access: Access(at, value))",
    // The number of an address, and `==` and `!=` on two.
    AddressOf = "address": "function (T: Type = _, at: Pointer(T)) -> FixedInteger(.Unsigned, .Bits64)",
    DecideAddressEqual = "decide_address_equal": "function (T: Type, a: Pointer(T), b: Pointer(T)) -> Decision(address(at = a) == address(at = b))",
    DecideAddressNotEqual = "decide_address_not_equal": "function (T: Type, a: Pointer(T), b: Pointer(T)) -> Decision(address(at = a) != address(at = b))",
    // A view of a type into a number system, and the facts the checker
    // makes through one (`luminus_elaborator`, `views.rs`).
    View = "View": "ghost function (T: Type, N: Type) -> ghost Type",
    ViewEqual = "equal_have_equal_numbers": "function (T: Type = _, N: Type = _, view: View(T, N), a: T, b: T, same: a == b) -> view.number(a) == view.number(b)",
    ViewDiffer = "differing_have_differing_numbers": "function (T: Type = _, N: Type = _, view: View(T, N), a: T, b: T, differ: a != b) -> view.number(a) != view.number(b)",
    ViewNotDiffer = "not_differing_have_numbers_not_differing": "function (T: Type = _, N: Type = _, view: View(T, N), a: T, b: T, same: Not(a != b)) -> Not(view.number(a) != view.number(b))",
    ViewInRange = "number_in_range": "function (T: Type = _, N: Type = _, view: View(T, N), x: T) -> view.Range(view.number(x))",
    ViewInjective = "equal_numbers_give_equal_values": "function (T: Type = _, N: Type = _, view: View(T, N), a: T, b: T, same: view.number(a) == view.number(b)) -> a == b",
    // The lemmas a proof of decided equality is written with.
    Symmetry = "symmetry": "function (T: Type = _, a: T = _, b: T = _, equal: a == b) -> b == a",
    Transitivity = "transitivity": "function (T: Type = _, a: T = _, b: T = _, c: T = _, ab: a == b, bc: b == c) -> a == c",
    Congruence = "congruence": "function (A: Type = _, B: Type = _, f: ghost function (x: A) -> B, a: A = _, b: A = _, equal: a == b) -> f(a) == f(b)",
    // What the checker writes for a form of the language.
    Not = "Not": "function (P: Type) -> proposition Type",
    Decision = "Decision": "ghost function (P: ghost Type) -> free Type",
    // What a cell holds, and its full form (`language/memory.md`).
    Content = "Content",
    ArrayLength = "array_length",
    // The cell of a local with an address (`language/memory.md`).
    Frame = "Frame",
    FrameCell = "cell": "function (T: linear Type) -> (at: Pointer(T), access: Access(at, .Uninitialized), mark: Frame(at))",
    Held = "held",
    EndCell = "end_cell",
    Forget = "forget": "tracked function (T: free Type = _, at: Pointer(T), content: Content(T) = _, access: Access(at, content) = _) -> (access: Access(at, .Uninitialized))",
    SplitPart = "split_part": "tracked function (T: Type = _, at: Pointer(T), content: Content(T) = _, p: Part, q: Part, splits: Splits(T) = _, access: Access(at, content, part = p + q) = _) -> (left: Access(at, content, part = p), right: Access(at, content, part = q))",
    JoinPart = "join_part": "tracked function (T: Type = _, at: Pointer(T), content: Content(T) = _, p: Part = _, q: Part = _, left: Access(at, content, part = p), right: Access(at, content, part = q)) -> (access: Access(at, content, part = p + q))",
    Thaw = "thaw": "tracked function (T: Type, at: Pointer(T), content: Content(T), splits: Splits(T), frozen: Frozen(at, content)) -> (part: Part, access: Access(at, content, part = part))",
    Freeze = "freeze": "tracked function (T: Type = _, at: Pointer(T), content: Content(T) = _, part: Part = _, access: Access(at, content, part = part) = _) -> Frozen(at, content)",
    Text = "Text": "free Type",
    TextOf = "text_of": "ghost function (bytes: List(FixedInteger(.Unsigned, .Bits8))) -> Text",
    TextAddress = "text_address",
    TextFrozen = "text_frozen": "function (bytes: constant List(FixedInteger(.Unsigned, .Bits8))) -> Frozen(text_address(bytes), text_of(bytes))",
    ConstantAddress = "constant_address",
    ConstantFrozen = "constant_frozen": "function (T: Type = _, value: constant T) -> Frozen(constant_address(value), value)",
    ReadAt = "read_at": "function (T: free Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n) = _, part: Part = _, i: FixedInteger(.Unsigned, .Bits64), inside: i < n = _, full: Full(content_at(cells, i)) = _, access: Access(at, cells, part = part)) -> (got: T, same: .Initialized(got) == content_at(cells, i), access: Access(at, cells, part = part))",
    MoveOutAt = "move_out_at": "function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n) = _, i: FixedInteger(.Unsigned, .Bits64), inside: i < n, full: Full(content_at(cells, i)), access: Access(at, cells)) -> (got: T, same: .Initialized(got) == content_at(cells, i), access: Access(at, update(cells, i, .Uninitialized)))",
    WriteAt = "write_at": "function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n) = _, i: FixedInteger(.Unsigned, .Bits64), inside: i < n = _, empty: content_at(cells, i) == .Uninitialized = _, access: Access(at, cells) = _, value: T) -> (access: Access(at, update(cells, i, value)))",
    IndexOf = "index": "function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: FixedInteger(.Unsigned, .Bits64), inside: i < n = _) -> (cell: Pointer(T), same: Equal(cell, at_cell(at, i)))",
    AtCell = "at_cell": "ghost function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: Natural) -> Pointer(T)",
    AtOffset = "at_offset",
    Outer = "outer",
    Retype = "retype",
    Full = "Full": "ghost function (T: Type = _, content: Content(T)) -> ghost Type",
    Filled = "Filled": "function (T: Type = _, value: T) -> ghost Type",
    DecideNot = "decide_not": "function (P: ghost Type, decided: Decision(P), objective: Objective(P)) -> Decision(Not(P))",
    Accessible = "Accessible": "ghost function (T: Type = _, less: function (small: T, big: T) -> ghost Type, x: T) -> ghost Type",
    EveryNaturalIsAccessible = "every_natural_is_accessible": "function (n: Natural = _) -> Accessible(Less, n)",
    NaturalFirstPairsAreAccessible = "natural_first_pairs_are_accessible": "function (B: Type = _, less_b: function (small: B, big: B) -> ghost Type = _, all_b: function (b: B = _) -> Accessible(less_b, b), objective_b: Objective(B)) -> function (pair: (first: Natural, second: B) = _) -> Accessible(function (small, big) { Lexicographic(Less, less_b, small, big) }, pair)",
    Length = "length": "function (T: Type = _, items: List(T)) -> Natural",
    // The lists of the cells of an array (`language/proofs.md`,
    // Contents).
    Append = "append": "function (T: Type = _, left: List(T), right: List(T)) -> List(T)",
    Take = "take": "function (T: Type = _, count: Natural, items: List(T)) -> List(T)",
    Drop = "drop": "function (T: Type = _, count: Natural, items: List(T)) -> List(T)",
    Update = "update": "function (T: Type = _, c: List(Content(T)), i: Natural, value: Content(T)) -> List(Content(T))",
    Contents = "contents": "function (T: Type = _, items: List(T)) -> List(Content(T))",
    ContentAt = "content_at": "function (T: Type = _, c: List(Content(T)), i: Natural) -> Content(T)",
    // What `Full` and `Filled` are shown by (`language/proofs.md`, `Filled`).
    FilledCells = "FilledCells": "function (T: Type = _, cells: List(Content(T))) -> ghost Type",
    Solid = "Solid": "function (T: Type) -> ghost Type",
    ValueWithoutArrayIsFilled = "value_without_array_is_filled": "ghost function (T: Type = _, value: T, none: _) -> Filled(value)",
    PrependKeepsCellsFilled = "prepend_keeps_cells_filled": "function (T: Type = _, value: T, rest: List(Content(T)), here: Filled(value), others: FilledCells(rest)) -> FilledCells(.Prepend(.Initialized(value), rest))",
    Lexicographic = "Lexicographic": "ghost function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B)) -> ghost Type" { 0: "function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B), smaller: less_a(small.first, big.first)) -> Lexicographic(less_a, less_b, small, big)", 1: "function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B), same: small.first == big.first, smaller: less_b(small.second, big.second)) -> Lexicographic(less_a, less_b, small, big)" },
    Replicate = "replicate": "function (T: Type = _, count: Natural, item: T) -> List(T)",
    // The operations at each number (`luminus_elaborator`, `operators.rs`).
    NaturalDifference = "natural_difference": "function (a: Natural, b: Natural, fits: NaturalLessOrEqual(b, a)) -> Natural",
    NaturalQuotient = "natural_quotient": "function (a: Natural, b: Natural, nonzero: b != 0) -> Natural",
    NaturalRemainder = "natural_remainder": "function (a: Natural, b: Natural, nonzero: b != 0) -> Natural",
    NaturalLess = "NaturalLess": "function (m: Natural, n: Natural) -> proposition Type",
    IntegerSum = "integer_sum",
    IntegerNegation = "integer_negation",
    IntegerDifference = "integer_difference": "function (x: Integer, y: Integer) -> Integer",
    IntegerProduct = "integer_product",
    IntegerQuotient = "integer_quotient": "function (x: Integer, y: Integer, nonzero: y != 0) -> Integer",
    IntegerRemainder = "integer_remainder": "function (x: Integer, y: Integer, nonzero: y != 0) -> Integer",
    IntegerLess = "IntegerLess": "function (x: Integer, y: Integer) -> proposition Type",
    IntegerLessOrEqual = "IntegerLessOrEqual",
    Absurd = "absurd": "function (T: Type = _, e: Empty = _) -> T",
    Convert = "convert": "function (from_sign: constant Sign = _, from_width: constant Width = _, sign: constant Sign = _, width: constant Width = _, x: FixedInteger(from_sign, from_width), fits: _, under: _) -> (to: FixedInteger(sign, width), same: _)",
    FixedIntegerSum = "fixed_integer_sum": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), fits: _, under: _) -> (sum: FixedInteger(sign, width), same: _)",
    FixedIntegerDifference = "fixed_integer_difference": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), fits: _, under: _) -> (difference: FixedInteger(sign, width), same: _)",
    FixedIntegerProduct = "fixed_integer_product": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), fits: _, under: _) -> (product: FixedInteger(sign, width), same: _)",
    FixedIntegerQuotient = "fixed_integer_quotient": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), not_zero: _, divides: _) -> (quotient: FixedInteger(sign, width), same: _)",
    FixedIntegerRemainder = "fixed_integer_remainder": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), not_zero: _, divides: _) -> (remainder: FixedInteger(sign, width), same: _)",
    FixedIntegerMinimum = "fixed_integer_minimum": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (minimum: FixedInteger(sign, width), same: _)",
    FixedIntegerMaximum = "fixed_integer_maximum": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (maximum: FixedInteger(sign, width), same: _)",
    FixedIntegerLess = "FixedIntegerLess": "function (sign: Sign = _, width: Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> proposition Type",
    FixedIntegerLessOrEqual = "FixedIntegerLessOrEqual": "function (sign: Sign = _, width: Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> proposition Type",
    PartFraction = "part_fraction",
    PartQuotient = "part_quotient",
    PartInverse = "part_inverse",
    PartSum = "part_sum",
    PartProduct = "part_product",
    PartLess = "PartLess",
    PartLessOrEqual = "PartLessOrEqual",
    // What decided arithmetic reads of a part and of a rational
    // (`luminus_kernel`, `reading.rs`, fractions).
    PartTop = "part_top": "function (p: Part) -> Natural",
    PartBottom = "part_bottom": "function (p: Part) -> Natural",
    PartHalf = "part_half",
    PartRest = "part_rest",
    PartTopIsPositive = "part_top_is_positive",
    PartBottomIsPositive = "part_bottom_is_positive",
    PartFractionKeepsRatio = "part_fraction_keeps_ratio",
    PartsOfEqualCrossProductsAreEqual = "parts_of_equal_cross_products_are_equal",
    RationalTop = "rational_top": "function (x: Rational) -> Integer",
    RationalBottom = "rational_bottom": "function (x: Rational) -> Natural",
    RationalFraction = "rational_fraction",
    RationalSum = "rational_sum",
    RationalProduct = "rational_product",
    RationalNegation = "rational_negation",
    RationalDivided = "rational_divided",
    RationalInverse = "rational_inverse",
    RationalDifference = "rational_difference",
    RationalLess = "RationalLess",
    RationalLessOrEqual = "RationalLessOrEqual",
    RationalBottomIsPositive = "rational_bottom_is_positive",
    RationalFractionKeepsRatio = "rational_fraction_keeps_ratio",
    RationalsOfEqualCrossProductsAreEqual = "rationals_of_equal_cross_products_are_equal",
    // The decisions of the comparisons.
    DecideNaturalLess = "decide_natural_less": "ghost function (a: Natural, b: Natural) -> Decision(NaturalLess(a, b))",
    DecideNaturalLessOrEqual = "decide_natural_less_or_equal": "ghost function (a: Natural, b: Natural) -> Decision(NaturalLessOrEqual(a, b))",
    DecideNaturalEqual = "decide_natural_equal": "ghost function (a: Natural = _, b: Natural = _) -> Decision(a == b)",
    DecideIntegerLess = "decide_integer_less": "ghost function (a: Integer, b: Integer) -> Decision(IntegerLess(a, b))",
    DecideIntegerLessOrEqual = "decide_integer_less_or_equal": "ghost function (a: Integer, b: Integer) -> Decision(IntegerLessOrEqual(a, b))",
    DecideIntegerEqual = "decide_integer_equal": "ghost function (a: Integer = _, b: Integer = _) -> Decision(a == b)",
    DecideFixedIntegerLess = "decide_fixed_integer_less": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(FixedIntegerLess(a, b))",
    DecideFixedIntegerLessOrEqual = "decide_fixed_integer_less_or_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(FixedIntegerLessOrEqual(a, b))",
    DecideFixedIntegerEqual = "decide_fixed_integer_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(a == b)",
    DecideFixedIntegerNotEqual = "decide_fixed_integer_not_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(a != b)",
    DecidePartLess = "decide_part_less": "ghost function (a: Part, b: Part) -> Decision(PartLess(a, b))",
    DecidePartLessOrEqual = "decide_part_less_or_equal": "ghost function (a: Part, b: Part) -> Decision(PartLessOrEqual(a, b))",
    DecidePartEqual = "decide_part_equal": "ghost function (a: Part = _, b: Part = _) -> Decision(a == b)",
    // The floats of `floats.lus`: a literal, its bits, the operators, the
    // propositions and the decisions of a comparison.
    FromBits = "from_bits",
    FloatLiteral = "float_literal": "function (precision: constant _, single: FixedInteger(.Unsigned, .Bits32), double: FixedInteger(.Unsigned, .Bits64)) -> Float(precision)",
    // A value seen through its layout (the prelude, `rep`) and the words
    // of `bytes.lus` it gives.
    Rep = "rep",
    RepCells = "rep_cells",
    FixedIntegerBytes = "fixed_integer_bytes",
    AddressRep = "address_rep",
    // What the hole of `Valid` reads and writes (`luminus_elaborator`,
    // `valid.rs`).
    Valid = "Valid": "ghost function (T: Type, bytes: List(Content(Byte))) -> ghost Type",
    Kept = "Kept": "ghost function (T: Type, bytes: List(Content(Byte)), part: Part) -> ghost Type",
    BytesOfValidValue = "bytes_of_valid_value": "ghost function (T: Type = _, bytes: List(Content(Byte)) = _, valid: Valid(T, bytes), pads: _ = _) -> _ == bytes",
    ToBytes = "to_bytes": "function (T: Type = _, item: T) -> List(Content(Byte))",
    LengthOfBytesIsSize = "length_of_bytes_is_size": "function (T: Type = _, item: T) -> length(to_bytes(item)) == size_of(layout(T))",
    ToBytesReadsBack = "to_bytes_reads_back": "ghost function (T: Type = _, item: T, whole: whole(layout(T)) == .Yes) -> _",
    Bounded = "Bounded": "function (T: Type = _, value: T) -> ghost Type",
    HeldBounded = "held_bounded": "function (T: Type = _, value: T) -> Bounded(value)",
    Number = "number": "function (n: FixedInteger(.Unsigned, .Bits8)) -> Byte",
    Piece = "piece": "ghost function (T: Type = _, of: Pointer(T), k: Natural) -> Byte",
    AddressAs = "address_as": "ghost function (U: Type = _, T: Type, of: Pointer(U)) -> Pointer(T)",
    ReadCellsMakeValidArray = "read_cells_make_valid_array": "ghost function (T: linear Type = _, n: Natural = _, bytes: List(Content(Byte)) = _, cells: List(Content(T)), long: length(cells) == n, keeps: whole(layout(Array(T, n))) == .Yes, bytes_long: length(bytes) == size_of(layout(Array(T, n))), filled: FilledCells(cells), bounded: _, read: _) -> Valid(Array(T, n), bytes)",
    FromNumbers = "from_numbers": "ghost function (sign: Sign, width: Width = _, values: List(FixedInteger(.Unsigned, .Bits8))) -> FixedInteger(sign, width)",
    Numbers = "numbers": "function (values: List(FixedInteger(.Unsigned, .Bits8))) -> List(Byte)",
    Whole = "whole": "function (layout: _) -> _",
    NumbersAtReadAsInteger = "numbers_at_read_as_integer": "function (sign: Sign, width: Width, values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural, inside: _) -> _ == _",
    NumberAt = "number_at": "ghost function (values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural) -> Byte",
    NumberAtReadsAsByte = "number_at_reads_as_byte": "function (values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural, inside: at < length(numbers(values))) -> take(1, drop(at, contents(numbers(values)))) == contents(.Prepend(number_at(values, at), .Nil))",
    NumbersReadAsInteger = "numbers_read_as_integer": "function (sign: Sign, width: Width, values: List(FixedInteger(.Unsigned, .Bits8)), long: _) -> contents(numbers(values)) == contents(fixed_integer_bytes(from_numbers(sign, width = width, values)))",
    PiecesOfRetypedAddressAreSame = "pieces_of_retyped_address_are_same": "function (U: Type = _, T: Type, of: Pointer(U)) -> contents(_) == contents(_)",
    RetypedSmallerAddressKeepsBound = "retyped_smaller_address_keeps_bound": "ghost function (U: Type = _, T: Type, of: Pointer(U), bound: _, fits: size_of(layout(T)) <= size_of(layout(U))) -> _",
    RetypedAddressIsBounded = "retyped_address_is_bounded": "ghost function (U: Type = _, T: Type, of: Pointer(U), low: _, high: _) -> _",
    SizeOf = "size_of": "function (layout: _) -> Natural",
    BitsOf = "bits_of",
    FloatSum = "float_sum": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> (sum: Float(precision), same: _)",
    FloatDifference = "float_difference": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> (difference: Float(precision), same: _)",
    FloatProduct = "float_product": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> (product: Float(precision), same: _)",
    FloatQuotient = "float_quotient": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> (quotient: Float(precision), same: _)",
    Before = "Before": "function (precision: _ = _, a: Float(precision), b: Float(precision)) -> ghost Type",
    BeforeOrSame = "BeforeOrSame": "function (precision: _ = _, a: Float(precision), b: Float(precision)) -> ghost Type",
    Same = "Same": "function (precision: _ = _, a: Float(precision), b: Float(precision)) -> ghost Type",
    DecideBefore = "decide_before": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> Decision(a < b)",
    DecideBeforeOrSame = "decide_before_or_same": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> Decision(a <= b)",
    DecideSame = "decide_same": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> Decision(a == b)",
    DecideNotSame = "decide_not_same": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> Decision(a != b)",
    // The traits of the table of instances (`language/tokens.md`).
    Order = "Order": "ghost function (T: Type) -> ghost Type",
    DecidableOrder = "DecidableOrder": "ghost function (T: free Type) -> free Type",
    DecidableEquality = "DecidableEquality": "ghost function (T: free Type) -> free Type",
    Addition = "Addition": "ghost function (T: Type) -> Type",
    Subtraction = "Subtraction": "ghost function (T: Type) -> Type",
    Multiplication = "Multiplication": "ghost function (T: Type) -> Type",
    Division = "Division": "ghost function (T: Type) -> Type",
    Remainder = "Remainder": "ghost function (T: Type) -> Type",
    // The instances the table gives.
    // The function of each operation, which reads an instance of its
    // trait.
    Less = "Less": "function (T: Type = _, order: constant Order(T) = _, a: T, b: T) -> proposition Type",
    LessOrEqual = "LessOrEqual": "function (T: Type = _, order: constant Order(T) = _, a: T, b: T) -> proposition Type",
    Minimum = "minimum": "function (T: free Type = _, decidable_order: constant DecidableOrder(T) = _, a: T, b: T) -> T",
    Maximum = "maximum": "function (T: free Type = _, decidable_order: constant DecidableOrder(T) = _, a: T, b: T) -> T",
    SumOf = "sum": "function (T: Type, addition: constant Addition(T), a: T, b: T, owes: addition.Owes(a, b)) -> T",
    DifferenceOf = "difference": "function (T: Type, subtraction: constant Subtraction(T), a: T, b: T, owes: subtraction.Owes(a, b)) -> T",
    ProductOf = "product": "function (T: Type, multiplication: constant Multiplication(T), a: T, b: T, owes: multiplication.Owes(a, b)) -> T",
    QuotientOf = "quotient": "function (T: Type, division: constant Division(T), a: T, b: T, owes: division.Owes(a, b)) -> T",
    RemainderOf = "remainder": "function (T: Type, remainder: constant Remainder(T), a: T, b: T, owes: remainder.Owes(a, b)) -> T",
}

/// The declarations of the roles of a run: the one declaration of each,
/// by the module of roles it is in and its statement. Whoever orders the
/// run makes it before any file is checked, from the syntax of the
/// modules of roles, and gives it the first declaration of each role in
/// the order of the modules, then of the statements.
#[derive(Clone, Default, Debug)]
pub struct Roles {
    /// The file and the name of each module of roles, by its number
    /// among them.
    modules: Vec<(u32, String)>,
    declared: Map<Role, (u32, u32)>,
}

impl Roles {
    /// The table of the modules of roles, each the file of the run it is,
    /// its name and the roles its statements declare, in the order the
    /// first declaration of a role is taken in.
    #[must_use]
    pub fn new(modules: impl IntoIterator<Item = (u32, String, Vec<(Role, u32)>)>) -> Self {
        let mut roles = Self::default();
        for (file, name, declared) in modules {
            let number = roles.modules.len() as u32;
            roles.modules.push((file, name));
            for (role, statement) in declared {
                roles.declared.entry(role).or_insert((number, statement));
            }
        }
        roles
    }

    /// The module of roles, by its number, and the statement that
    /// declare a role.
    pub fn declaration(&self, role: Role) -> Option<(u32, u32)> {
        self.declared.get(&role).copied()
    }

    /// How many modules of roles the run has.
    pub fn count(&self) -> u32 {
        self.modules.len() as u32
    }

    /// The file of a module of roles, by its number among them.
    pub fn file(&self, module: u32) -> u32 {
        self.modules[module as usize].0
    }

    /// The name of a module of roles, by its number among them.
    pub fn name(&self, module: u32) -> &str {
        &self.modules[module as usize].1
    }
}

/// The roles the statements of a file declare, each with its statement:
/// a top-level `#[role(name)]` whose name is a role. Read from the
/// syntax alone, so the run knows its modules of roles before it checks
/// one. O(the attributes).
#[must_use]
pub fn declared(statements: &[Statement<'_>]) -> Vec<(Role, u32)> {
    let mut roles = Vec::new();
    for (index, statement) in statements.iter().enumerate() {
        let attributes = match statement.statement(statement.root()) {
            StatementForm::Definition { attributes, .. }
            | StatementForm::External { attributes, .. } => attributes,
            _ => None,
        };
        for node in attributes.into_iter().flatten() {
            let attribute = statement.attribute(node);
            if statement.token_text(attribute.name) != "role" {
                continue;
            }
            let mut arguments = attribute.arguments;
            let (Some(argument), None) = (arguments.next(), arguments.next()) else {
                continue;
            };
            let entry = statement.entry(argument);
            if let (None, Expression::Name(name)) = (entry.name, statement.expression(entry.value))
                && let Some(role) = Role::of_name(statement.token_text(name))
            {
                roles.push((role, index as u32));
            }
        }
    }
    roles
}

/// The type a declaration that plays a role has where no rule of the
/// kernel checks it, as source text: its names are roles and binders of
/// the text, and `_` stands where the compiler reads nothing, which the
/// declaration fills. A `type` writes the type of its former, and the
/// type of each constructor the compiler reads, by its number.
#[derive(Clone, Copy, Debug)]
pub struct Expected {
    pub type_: &'static str,
    pub constructors: &'static [(u32, &'static str)],
}

impl Role {
    /// The role of the former of a judgment read off a type; none for
    /// `Depth`, which is no goal.
    #[must_use]
    pub fn of_judgment(judgment: luminus_terms::Judgment) -> Option<Self> {
        use luminus_terms::Judgment;
        Some(match judgment {
            Judgment::Objective => Self::Objective,
            Judgment::Splits => Self::Splits,
            Judgment::Capturable => Self::Capturable,
            Judgment::NoSize => Self::NoSize,
            Judgment::Plain => Self::Plain,
            Judgment::NoMask => Self::NoMask,
            Judgment::Depth => return None,
        })
    }
}

impl Role {
    /// Whether the role is the function of the prelude that is an
    /// operation over any instance of its trait (`language/tokens.md`, A
    /// function of a trait), which a call of it whose entries are its two
    /// operands is read as.
    #[must_use]
    pub fn of_an_operation(self) -> bool {
        matches!(
            self,
            Self::SumOf
                | Self::DifferenceOf
                | Self::ProductOf
                | Self::QuotientOf
                | Self::RemainderOf
                | Self::Less
                | Self::LessOrEqual
                | Self::Minimum
                | Self::Maximum
        )
    }
}

impl Role {
    /// What the rules know of a member that plays the role, where a rule
    /// of the kernel reads it (`luminus_kernel`, `known.rs`); none for a
    /// role only the elaborator reads. The roles it names beside itself
    /// are found by `companion`, which answers none where the run has it
    /// not. Whoever elaborates a block states it on the member.
    pub fn known(self, mut companion: impl FnMut(Role) -> Option<Target>) -> Option<Known> {
        let name = self;
        // An operation of the system `of`.
        let operation =
            |operation, of: Option<Target>| of.map(|of| Known::Operation { operation, of });
        match name {
            Role::Unit => Some(Known::Unit),
            Role::Empty => Some(Known::Empty),
            Role::Equivalent => Some(Known::Equivalent),
            Role::Objective => Some(Known::Judged(luminus_terms::Judgment::Objective)),
            Role::Splits => Some(Known::Judged(luminus_terms::Judgment::Splits)),
            Role::Capturable => Some(Known::Judged(luminus_terms::Judgment::Capturable)),
            Role::NoSize => Some(Known::Judged(luminus_terms::Judgment::NoSize)),
            Role::Plain => Some(Known::Judged(luminus_terms::Judgment::Plain)),
            Role::NoMask => Some(Known::Judged(luminus_terms::Judgment::NoMask)),
            Role::View => Some(Known::View),
            Role::Depth => companion(Role::Natural).map(|natural| Known::Depth { natural }),
            Role::Nodes => companion(Role::Natural).map(|natural| Known::Nodes { natural }),
            Role::Array => {
                companion(Role::List)
                    .zip(companion(Role::Content))
                    .map(|(list, content)| Known::Former {
                        table: Some(luminus_terms::Table::Array),
                        memory: None,
                        cells: Some([list, content]),
                    })
            }
            Role::Thread
            | Role::Shell
            | Role::Access
            | Role::Pointer
            | Role::Byte
            | Role::Unaligned
            | Role::Float => Some(laid_out_former(name)),
            Role::LayoutOf => Some(Known::Layout),
            Role::Rep => companion(Role::LayoutOf).map(|layout| Known::Rep { layout }),
            Role::RepCells | Role::FixedIntegerBytes | Role::AddressRep => {
                let word = match name {
                    Role::RepCells => luminus_terms::RepWord::Cells,
                    Role::FixedIntegerBytes => luminus_terms::RepWord::Integer,
                    _ => luminus_terms::RepWord::Address,
                };
                companion(Role::Rep).map(|rep| Known::RepWord { word, rep })
            }
            Role::Allocate => Some(Known::Allocates),
            Role::Opened => Some(Known::Opened),
            Role::Fence
            | Role::Load
            | Role::Store
            | Role::CompareExchange
            | Role::ReadModifyWrite
            | Role::RiseLoad
            | Role::RiseStore => Some(Known::Instruction(Instruction::Atomic)),
            Role::SequentialLoad
            | Role::SequentialStore
            | Role::SequentialCompareExchange
            | Role::SequentialReadModifyWrite => {
                Some(Known::Instruction(Instruction::Sequential { at: 0 }))
            }
            Role::FixedIntegerSum
            | Role::FixedIntegerDifference
            | Role::FixedIntegerProduct
            | Role::FixedIntegerQuotient
            | Role::FixedIntegerRemainder
            | Role::DecideFixedIntegerLess
            | Role::DecideFixedIntegerLessOrEqual
            | Role::DecideFixedIntegerEqual
            | Role::DecideFixedIntegerNotEqual
            | Role::FloatSum
            | Role::FloatDifference
            | Role::FloatProduct
            | Role::FloatQuotient
            | Role::AddressOf
            | Role::DecideAddressEqual
            | Role::DecideAddressNotEqual => Some(Known::Instruction(Instruction::Value)),
            Role::TextAddress | Role::ConstantAddress => Some(Known::StaticAddress),
            Role::AtOffset | Role::Retype => Some(Known::AddressAtOffset),
            Role::Outer => Some(Known::Outer),
            Role::Pack | Role::Unpack => {
                companion(Role::Unaligned).map(|unaligned| Known::Packing {
                    packs: name == Role::Pack,
                    unaligned,
                })
            }
            Role::BitsOf => companion(Role::Natural).map(|of| Known::NumberOf {
                number: NumberOf::Bits,
                of,
            }),
            Role::FromBits => companion(Role::BitsOf).map(|bits_of| Known::FromBits { bits_of }),
            Role::Natural => Some(Known::Natural),
            Role::List => Some(Known::List),
            Role::Content => Some(Known::Content),
            Role::ArrayLength => Some(Known::ArrayLength),
            Role::Frame => Some(Known::Frame),
            Role::EndCell => Some(Known::EndCell),
            Role::Held => Some(Known::Held),
            Role::Sign => Some(Known::Sign),
            Role::Width => Some(Known::Width),
            Role::Part => Some(Known::Part),
            Role::Rational => Some(Known::Rational),
            // A fraction type: its member `fraction`, then what names it.
            Role::PartFraction | Role::RationalFraction => {
                let signed = name == Role::RationalFraction;
                let (of, top, bottom) = if signed {
                    (Role::Rational, Role::RationalTop, Role::RationalBottom)
                } else {
                    (Role::Part, Role::PartTop, Role::PartBottom)
                };
                companion(of)
                    .zip(companion(top))
                    .zip(companion(bottom))
                    .map(|((of, top), bottom)| Known::Fraction {
                        of,
                        top,
                        bottom,
                        signed,
                    })
            }
            Role::PartTopIsPositive => companion(Role::PartFraction).map(|of| Known::FractionLaw {
                law: luminus_terms::FractionLaw::TopPositive,
                of,
            }),
            Role::PartBottomIsPositive | Role::RationalBottomIsPositive => {
                companion(fraction_of(name)).map(|of| Known::FractionLaw {
                    law: luminus_terms::FractionLaw::BottomPositive,
                    of,
                })
            }
            Role::PartFractionKeepsRatio | Role::RationalFractionKeepsRatio => {
                companion(fraction_of(name)).map(|of| Known::FractionLaw {
                    law: luminus_terms::FractionLaw::KeepsRatio {
                        above: name == Role::PartFractionKeepsRatio,
                    },
                    of,
                })
            }
            Role::PartsOfEqualCrossProductsAreEqual
            | Role::RationalsOfEqualCrossProductsAreEqual => {
                companion(fraction_of(name)).map(|of| Known::FractionLaw {
                    law: luminus_terms::FractionLaw::OneSpelling,
                    of,
                })
            }
            Role::PartSum | Role::RationalSum => {
                operation(Operation::Sum, companion(fraction_of(name)))
            }
            Role::PartHalf => operation(Operation::Half, companion(fraction_of(name))),
            Role::PartRest => operation(Operation::Difference, companion(fraction_of(name))),
            Role::PartQuotient | Role::RationalDivided => {
                operation(Operation::Quotient, companion(fraction_of(name)))
            }
            Role::PartInverse | Role::RationalInverse => {
                operation(Operation::Inverse, companion(fraction_of(name)))
            }
            Role::RationalNegation => operation(Operation::Negation, companion(fraction_of(name))),
            Role::RationalDifference => {
                operation(Operation::Difference, companion(fraction_of(name)))
            }
            Role::PartProduct | Role::RationalProduct => {
                let sum = if name == Role::PartProduct {
                    Role::PartSum
                } else {
                    Role::RationalSum
                };
                let of = companion(fraction_of(name));
                let sum = companion(sum);
                sum.and_then(|sum| operation(Operation::Product { sum }, of))
            }
            Role::PartLess | Role::RationalLess => {
                operation(Operation::Less, companion(fraction_of(name)))
            }
            Role::PartLessOrEqual | Role::RationalLessOrEqual | Role::IntegerLessOrEqual => {
                let of = if name == Role::IntegerLessOrEqual {
                    companion(Role::Integer)
                } else {
                    companion(fraction_of(name))
                };
                let (unit, empty) = (companion(Role::Unit), companion(Role::Empty));
                unit.zip(empty)
                    .and_then(|(unit, empty)| operation(Operation::LessOrEqual { unit, empty }, of))
            }
            Role::NaturalSum => operation(Operation::Sum, companion(Role::Natural)),
            Role::TruncatedDifference => operation(Operation::Difference, companion(Role::Natural)),
            Role::Half => operation(Operation::Half, companion(Role::Natural)),
            Role::QuotientCount => operation(Operation::QuotientCount, companion(Role::Natural)),
            Role::RemainderCount => operation(Operation::RemainderCount, companion(Role::Natural)),
            Role::Equal => companion(Role::Unit)
                .zip(companion(Role::Empty))
                .map(|(unit, empty)| Known::Equal { unit, empty }),
            Role::Quotient => {
                companion(Role::Equivalent).map(|equivalent| Known::Quotient { equivalent })
            }
            Role::Computes => companion(Role::Equal).map(|equal| Known::Computes { equal }),
            Role::Gives => Some(Known::Gives),
            Role::Integer => companion(Role::Natural).map(|natural| Known::Integer { natural }),
            Role::FixedInteger => companion(Role::Sign)
                .zip(companion(Role::Width))
                .map(|(sign, width)| Known::FixedInteger { sign, width }),
            Role::NaturalProduct | Role::PowerOfTwo | Role::IntegerProduct => {
                let (of, sum) = if name == Role::IntegerProduct {
                    (Role::Integer, Role::IntegerSum)
                } else {
                    (Role::Natural, Role::NaturalSum)
                };
                let (of, sum) = (companion(of), companion(sum));
                sum.and_then(|sum| {
                    let made = if name == Role::PowerOfTwo {
                        Operation::PowerOfTwo { sum }
                    } else {
                        Operation::Product { sum }
                    };
                    operation(made, of)
                })
            }
            Role::NaturalLessOrEqual => {
                let (of, unit, empty) = (
                    companion(Role::Natural),
                    companion(Role::Unit),
                    companion(Role::Empty),
                );
                unit.zip(empty)
                    .and_then(|(unit, empty)| operation(Operation::LessOrEqual { unit, empty }, of))
            }
            Role::SignedDifference => {
                let (of, integer) = (companion(Role::Natural), companion(Role::Integer));
                integer.and_then(|integer| operation(Operation::SignedDifference { integer }, of))
            }
            Role::NaturalOf | Role::IntegerOf => {
                let (of, fixed) = if name == Role::NaturalOf {
                    (companion(Role::Natural), companion(Role::FixedInteger))
                } else {
                    (companion(Role::Integer), companion(Role::FixedInteger))
                };
                of.zip(fixed).map(|(of, fixed)| Known::NumberOf {
                    number: if name == Role::NaturalOf {
                        NumberOf::Natural { fixed }
                    } else {
                        NumberOf::Integer { fixed }
                    },
                    of,
                })
            }
            Role::IntegerNegation => operation(Operation::Negation, companion(Role::Integer)),
            Role::IntegerSum => operation(Operation::Sum, companion(Role::Integer)),
            Role::NaturalTotalQuotient => operation(Operation::Quotient, companion(Role::Natural)),
            Role::NaturalTotalRemainder => {
                operation(Operation::Remainder, companion(Role::Natural))
            }
            Role::IntegerTotalQuotient => operation(Operation::Quotient, companion(Role::Integer)),
            Role::IntegerTotalRemainder => {
                operation(Operation::Remainder, companion(Role::Integer))
            }
            Role::FlooredQuotient => {
                operation(Operation::FlooredQuotient, companion(Role::Integer))
            }
            Role::Modulo => operation(Operation::Modulo, companion(Role::Integer)),
            Role::IntegerMinimum => operation(Operation::Minimum, companion(Role::Integer)),
            Role::IntegerMaximum => operation(Operation::Maximum, companion(Role::Integer)),
            // Names the compiler reads, that no rule of the kernel knows.
            Role::ViewEqual
            | Role::ViewDiffer
            | Role::ViewNotDiffer
            | Role::ViewInRange
            | Role::ViewInjective
            | Role::Symmetry
            | Role::Transitivity
            | Role::Congruence
            | Role::Not
            | Role::Decision
            | Role::DecideNot
            | Role::NaturalFirstPairsAreAccessible
            | Role::Lexicographic
            | Role::PartTop
            | Role::PartBottom
            | Role::RationalTop
            | Role::RationalBottom
            | Role::DecidePartLess
            | Role::DecidePartLessOrEqual
            | Role::DecidePartEqual
            | Role::Accessible
            | Role::EveryNaturalIsAccessible
            | Role::Length
            | Role::Append
            | Role::Take
            | Role::Drop
            | Role::Update
            | Role::Contents
            | Role::ContentAt
            | Role::FrameCell
            | Role::Forget
            | Role::SplitPart
            | Role::JoinPart
            | Role::Thaw
            | Role::Freeze
            | Role::Kept
            | Role::BytesOfValidValue
            | Role::Text
            | Role::TextOf
            | Role::TextFrozen
            | Role::ConstantFrozen
            | Role::ReadAt
            | Role::MoveOutAt
            | Role::WriteAt
            | Role::IndexOf
            | Role::AtCell
            | Role::FilledCells
            | Role::Solid
            | Role::PrependKeepsCellsFilled
            | Role::ValueWithoutArrayIsFilled
            | Role::Replicate
            | Role::Convert
            | Role::Absurd
            | Role::FloatLiteral
            | Role::Valid
            | Role::ToBytes
            | Role::LengthOfBytesIsSize
            | Role::ToBytesReadsBack
            | Role::Bounded
            | Role::HeldBounded
            | Role::Number
            | Role::Piece
            | Role::AddressAs
            | Role::ReadCellsMakeValidArray
            | Role::FromNumbers
            | Role::Numbers
            | Role::Whole
            | Role::NumbersAtReadAsInteger
            | Role::NumberAt
            | Role::NumberAtReadsAsByte
            | Role::NumbersReadAsInteger
            | Role::PiecesOfRetypedAddressAreSame
            | Role::RetypedSmallerAddressKeepsBound
            | Role::RetypedAddressIsBounded
            | Role::SizeOf
            | Role::NaturalDifference
            | Role::NaturalQuotient
            | Role::NaturalRemainder
            | Role::NaturalLess
            | Role::IntegerDifference
            | Role::IntegerQuotient
            | Role::IntegerRemainder
            | Role::IntegerLess
            | Role::FixedIntegerMinimum
            | Role::FixedIntegerMaximum
            | Role::FixedIntegerLess
            | Role::FixedIntegerLessOrEqual
            | Role::DecideNaturalLess
            | Role::DecideNaturalLessOrEqual
            | Role::DecideNaturalEqual
            | Role::DecideIntegerLess
            | Role::DecideIntegerLessOrEqual
            | Role::DecideIntegerEqual
            | Role::Full
            | Role::Filled
            | Role::Read
            | Role::MoveOut
            | Role::Write
            | Role::Before
            | Role::BeforeOrSame
            | Role::Same
            | Role::DecideBefore
            | Role::DecideBeforeOrSame
            | Role::DecideSame
            | Role::DecideNotSame
            | Role::Order
            | Role::DecidableOrder
            | Role::DecidableEquality
            | Role::Addition
            | Role::Subtraction
            | Role::Multiplication
            | Role::Division
            | Role::Remainder
            | Role::Less
            | Role::LessOrEqual
            | Role::Minimum
            | Role::Maximum
            | Role::SumOf
            | Role::DifferenceOf
            | Role::ProductOf
            | Role::QuotientOf
            | Role::RemainderOf
            | Role::NamedPiece
            | Role::Frozen
            | Role::Option
            | Role::Effects
            | Role::Event
            | Role::Exited
            | Role::Result => None,
        }
    }
}

/// How the backend's table lays out a declared former of the library,
/// and what it is to the rules of a record in a cell
/// (`language/compilation.md`, Layout; `language/memory.md`).
fn laid_out_former(name: Role) -> Known {
    use luminus_terms::Table;
    let table = match name {
        Role::Byte => Some(Table::Byte),
        Role::Pointer | Role::Thread => Some(Table::Address),
        Role::Array => Some(Table::Array),
        Role::Unaligned => Some(Table::Unaligned),
        Role::Float => Some(Table::Float),
        _ => None,
    };
    let memory = match name {
        Role::Pointer => Some(luminus_terms::MemoryFormer::Pointer),
        Role::Access => Some(luminus_terms::MemoryFormer::Access),
        Role::Shell => Some(luminus_terms::MemoryFormer::Shell),
        _ => None,
    };
    Known::Former {
        table,
        memory,
        cells: None,
    }
}

/// The member `fraction` of the fraction type a name of it is of.
fn fraction_of(name: Role) -> Role {
    match name {
        Role::RationalBottomIsPositive
        | Role::RationalFractionKeepsRatio
        | Role::RationalsOfEqualCrossProductsAreEqual
        | Role::RationalSum
        | Role::RationalProduct
        | Role::RationalNegation
        | Role::RationalDifference
        | Role::RationalDivided
        | Role::RationalInverse
        | Role::RationalLess
        | Role::RationalLessOrEqual => Role::RationalFraction,
        _ => Role::PartFraction,
    }
}
