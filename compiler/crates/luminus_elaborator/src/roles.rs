//! The roles the compiler reads (`language/library.md`, Roles), and the
//! one lookup of each.
//!
//! A form of the language that stands for a definition of the library
//! reads it through a role. The roles are one closed list, `Role`, as
//! rustc's lang items and Agda's builtins are; each has the name
//! `#[role(name)]` writes, which is the name of the declaration that plays
//! it in the library. That name is read by the attribute alone: no scope is
//! searched by it, so a file that binds the name to something else changes
//! no role.
//!
//! Who plays each role is found three ways, each held once:
//! - the run's table (`Roles`, in `Program`), the module and the statement
//!   of the one declaration of each role, made from the syntax when the
//!   run loads (`declared`): a second declaration is LUS1007 where it is
//!   read (`attributes.rs`), and plays nothing;
//! - the roles a module plays, by its block and member, in its `Names`,
//!   added as each of its blocks is admitted (`Elaborated::roles`);
//! - the roles the block in work plays, in the `Elaboration`.
//!
//! `Elaboration::role` reads them: the file's own, then those of the
//! module the table names, where that module is below the file (`Below`).
//! A module of roles sees the roles of what it reaches; every other file
//! waits on every module of roles, so sees each role.
//!
//! A role the elaborator writes into terms has the type it is read at,
//! written beside its variant as source text: its names are roles and its
//! own binders, and `_` stands where the compiler reads nothing. A
//! declaration that plays it is checked against it where it is declared
//! (`fits_expected`), so a declaration of the wrong shape is refused at
//! its attribute and not at a use. A role whose kernel `Known` reads all
//! of it has no text; one whose rule reads less, as an instruction is read
//! by its kind, has both, and each is checked.
//!
//! Time: O(1) for a lookup. `declared` is O(the attributes of a file).
//! The texts are parsed once in a process, and `fits_expected` costs the
//! walk of the text and one conversion.

use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Asked, Conversion, Environment, Typed, Value, Wrong};
use luminus_syntax::{Expression, Node, Statement, StatementForm, SyntaxTree};
use luminus_terms::{Block, Member, Read, Stating, Term, Unknown};

use crate::elaboration::{Ck, Elab, Elaboration, Stop, attempt, give_up, node as at_node};
use crate::expression::{own, role_mention};
use crate::names::Stands;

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
        #[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
        pub enum Role {
            $($variant,)*
        }

        impl Role {
            /// Every role, in the order of the table.
            pub const ALL: &[Role] = &[$(Self::$variant,)*];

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
    Depth = "depth",
    Nodes = "nodes",
    Computes = "Computes",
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
    // The declared formers a judgment reads otherwise than by their
    // class (`luminus_kernel`, `judgment.rs`; `language/proofs.md`,
    // `Splits`, `Objective`).
    At = "At",
    Stake = "Stake",
    Own = "Own",
    Allocation = "Allocation",
    Cell = "Cell",
    SequentialCell = "SequentialCell",
    Prophecy = "Prophecy",
    Frozen = "Frozen",
    In = "In",
    Acquires = "Acquires",
    Releases = "Releases",
    Thread = "Thread",
    Array = "Array",
    Seen = "Seen",
    Shell = "Shell",
    NamedPiece = "Piece": "ghost Type" { 0: "function (T: tracked Type = _, token: ghost T) -> Piece" },
    Option = "Option": "ghost function (T: Type) -> Type" { 0: "function (T: Type) -> Option(T)" },
    // What `main` is (`language/library.md`, `main`).
    Effects = "Effects": "function (done: List(Event)) -> tracked Type",
    Event = "Event": "ghost Type",
    Exited = "Exited": "tracked Type",
    Result = "Result": "ghost function (T: Type, E: Type) -> Type",
    Access = "Access",
    Mask = "Mask",
    Trade = "Trade",
    Invariant = "Invariant",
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
    // The facts the checker states of the number of a fixed integer.
    UnsignedValueIsBelowPowerOfTwo = "unsigned_value_is_below_power_of_two": "ghost function (width: Width = _, x: FixedInteger(.Unsigned, width)) -> natural(x) < power_of_two(_)",
    IntegerRangeLow = "integer_range_low": "ghost function (sign: Sign = _, width: Width = _, x: FixedInteger(sign, width)) -> _ <= integer(x)",
    IntegerRangeHigh = "integer_range_high": "ghost function (sign: Sign = _, width: Width = _, x: FixedInteger(sign, width)) -> integer(x) < _",
    IntegerNatural = "integer_natural": "function (width: Width = _, x: FixedInteger(.Unsigned, width)) -> integer(x) == .NonNegative(x)",
    // The facts the checker makes of two values of a fixed integer type.
    DifferingUnsigned = "differing_unsigned_have_differing_naturals": "function (width: Width = _, a: FixedInteger(.Unsigned, width), b: FixedInteger(.Unsigned, width), differ: a != b) -> natural(a) != natural(b)",
    DifferingValues = "differing_values_have_differing_integers": "function (sign: Sign = _, width: Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), differ: a != b) -> integer(a) != integer(b)",
    NotDifferingUnsigned = "not_differing_unsigned_are_equal_naturals": "function (width: Width = _, a: FixedInteger(.Unsigned, width), b: FixedInteger(.Unsigned, width), same: Not(a != b)) -> natural(a) == natural(b)",
    NotDifferingValues = "not_differing_values_are_equal_integers": "function (sign: Sign = _, width: Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), same: Not(a != b)) -> integer(a) == integer(b)",
    EqualUnsigned = "equal_unsigned_have_equal_naturals": "function (width: Width = _, a: FixedInteger(.Unsigned, width), b: FixedInteger(.Unsigned, width), same: a == b) -> natural(a) == natural(b)",
    EqualValues = "equal_values_have_equal_integers": "function (sign: Sign = _, width: Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), same: a == b) -> integer(a) == integer(b)",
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
    // The lists of the cells of an array, and the steps of their
    // lengths (`language/proofs.md`, Contents).
    Append = "append": "function (T: Type = _, left: List(T), right: List(T)) -> List(T)",
    Take = "take": "function (T: Type = _, count: Natural, items: List(T)) -> List(T)",
    Drop = "drop": "function (T: Type = _, count: Natural, items: List(T)) -> List(T)",
    Update = "update": "function (T: Type = _, c: List(Content(T)), i: Natural, value: Content(T)) -> List(Content(T))",
    Contents = "contents": "function (T: Type = _, items: List(T)) -> List(Content(T))",
    ContentAt = "content_at": "function (T: Type = _, c: List(Content(T)), i: Natural) -> Content(T)",
    LengthOfAppend = "length_of_append_is_sum_of_lengths": "function (T: Type = _, left: List(T), right: List(T)) -> length(append(left, right)) == length(left) + length(right)",
    LengthOfReplicate = "length_of_replicate_is_count": "function (T: Type = _, count: Natural = _, item: T) -> length(replicate(count, item)) == count",
    LengthOfTake = "length_of_take_is_minimum": "function (T: Type = _, items: List(T), count: Natural) -> length(take(count, items)) == truncated_difference(length(items), truncated_difference(length(items), count))",
    LengthOfDrop = "length_of_drop_is_difference": "function (T: Type = _, items: List(T), count: Natural) -> length(drop(count, items)) == truncated_difference(length(items), count)",
    UpdateKeepsLength = "update_keeps_length": "function (T: Type = _, c: List(Content(T)), i: Natural, value: Content(T)) -> length(update(c, i, value)) == length(c)",
    ContentsKeepLength = "contents_keep_length": "function (T: Type = _, items: List(T)) -> length(contents(items)) == length(items)",
    // What `Full` and `Filled` are shown by (`language/proofs.md`, `Filled`).
    FilledCells = "FilledCells": "function (T: Type = _, cells: List(Content(T))) -> ghost Type",
    Solid = "Solid": "function (T: Type) -> ghost Type",
    ContentOfFilledCellsIsFull = "content_of_filled_cells_is_full": "function (T: Type = _, cells: List(Content(T)), at: Natural, all: FilledCells(cells), inside: at < length(cells)) -> Full(content_at(cells, at))",
    PrependKeepsCellsFilled = "prepend_keeps_cells_filled": "function (T: Type = _, value: T, rest: List(Content(T)), here: Filled(value), others: FilledCells(rest)) -> FilledCells(.Prepend(.Initialized(value), rest))",
    AppendKeepsCellsFilled = "append_keeps_cells_filled": "function (T: Type = _, left: List(Content(T)), right: List(Content(T)), first: FilledCells(left), second: FilledCells(right)) -> FilledCells(append(left, right))",
    ReplicateOfFilledIsFilled = "replicate_of_filled_is_filled": "function (T: Type = _, count: Natural, value: T, here: Filled(value)) -> FilledCells(replicate(count, .Initialized(value)))",
    ContentsOfSolidTypeAreFilled = "contents_of_solid_type_are_filled": "function (T: Type = _, items: List(T), every: Solid(T)) -> FilledCells(contents(items))",
    TakeKeepsCellsFilled = "take_keeps_cells_filled": "function (T: Type = _, count: Natural, cells: List(Content(T)), all: FilledCells(cells)) -> FilledCells(take(count, cells))",
    DropKeepsCellsFilled = "drop_keeps_cells_filled": "function (T: Type = _, count: Natural, cells: List(Content(T)), all: FilledCells(cells)) -> FilledCells(drop(count, cells))",
    UpdateWithFilledKeepsCellsFilled = "update_with_filled_keeps_cells_filled": "function (T: Type = _, cells: List(Content(T)), at: Natural, value: T, all: FilledCells(cells), here: Filled(value)) -> FilledCells(update(cells, at, .Initialized(value)))",
    // The steps of a content (`language/proofs.md`, Contents).
    UpdateWritesItsIndex = "update_writes_its_index": "function (T: Type = _, c: List(Content(T)), i: Natural, value: Content(T) = _, in_range: i < length(c)) -> content_at(update(c, i, value), i) == value",
    UpdateKeepsOtherIndices = "update_keeps_other_indices": "function (T: Type = _, c: List(Content(T)), i: Natural, j: Natural, value: Content(T), other: i != j) -> content_at(update(c, i, value), j) == content_at(c, j)",
    AppendKeepsLeftContents = "append_keeps_left_contents": "function (T: Type = _, left: List(Content(T)), right: List(Content(T)), i: Natural, in_left: i < length(left)) -> content_at(append(left, right), i) == content_at(left, i)",
    AppendShiftsRightContents = "append_shifts_right_contents": "function (T: Type = _, left: List(Content(T)), right: List(Content(T)), i: Natural, past: length(left) <= i) -> content_at(append(left, right), i) == content_at(right, truncated_difference(i, length(left)))",
    EveryContentOfReplicateIsValue = "every_content_of_replicate_is_value": "function (T: Type = _, n: Natural, value: Content(T) = _, i: Natural, in_range: i < n) -> content_at(replicate(n, value), i) == value",
    TakeKeepsContentsBelowCount = "take_keeps_contents_below_count": "function (T: Type = _, c: List(Content(T)), n: Natural, i: Natural, in_range: i < n) -> content_at(take(n, c), i) == content_at(c, i)",
    DropShiftsContentsByCount = "drop_shifts_contents_by_count": "function (T: Type = _, c: List(Content(T)), n: Natural, i: Natural) -> content_at(drop(n, c), i) == content_at(c, n + i)",
    ContentsHoldInitializedElements = "contents_hold_initialized_elements": "function (T: Type = _, items: List(T), i: Natural, in_bounds: i < length(items)) -> content_at(contents(items), i) == .Initialized(_)",
    Lexicographic = "Lexicographic": "ghost function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B)) -> ghost Type" { 0: "function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B), smaller: less_a(small.first, big.first)) -> Lexicographic(less_a, less_b, small, big)", 1: "function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B), same: small.first == big.first, smaller: less_b(small.second, big.second)) -> Lexicographic(less_a, less_b, small, big)" },
    Replicate = "replicate": "function (T: Type = _, count: Natural, item: T) -> List(T)",
    // The operations at each number (`operators.rs`).
    NaturalDifference = "natural_difference": "function (a: Natural, b: Natural, fits: b <= a) -> Natural",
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
    DecideNaturalLess = "decide_natural_less": "ghost function (a: Natural, b: Natural) -> Decision(a < b)",
    DecideNaturalLessOrEqual = "decide_natural_less_or_equal": "ghost function (a: Natural, b: Natural) -> Decision(a <= b)",
    DecideNaturalEqual = "decide_natural_equal": "ghost function (a: Natural = _, b: Natural = _) -> Decision(a == b)",
    DecideIntegerLess = "decide_integer_less": "ghost function (a: Integer, b: Integer) -> Decision(a < b)",
    DecideIntegerLessOrEqual = "decide_integer_less_or_equal": "ghost function (a: Integer, b: Integer) -> Decision(a <= b)",
    DecideIntegerEqual = "decide_integer_equal": "ghost function (a: Integer = _, b: Integer = _) -> Decision(a == b)",
    DecideFixedIntegerLess = "decide_fixed_integer_less": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(a < b)",
    DecideFixedIntegerLessOrEqual = "decide_fixed_integer_less_or_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(a <= b)",
    DecideFixedIntegerEqual = "decide_fixed_integer_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(a == b)",
    DecideFixedIntegerNotEqual = "decide_fixed_integer_not_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(a != b)",
    DecidePartLess = "decide_part_less": "ghost function (a: Part, b: Part) -> Decision(a < b)",
    DecidePartLessOrEqual = "decide_part_less_or_equal": "ghost function (a: Part, b: Part) -> Decision(a <= b)",
    DecidePartEqual = "decide_part_equal": "ghost function (a: Part = _, b: Part = _) -> Decision(a == b)",
    // The floats of `floats.lus`: a literal, its bits, the operators, the
    // propositions and the decisions of a comparison.
    FromBits = "from_bits",
    // A value seen through its layout (the prelude, `rep`) and the words
    // of `bytes.lus` it gives.
    Rep = "rep",
    RepCells = "rep_cells",
    FixedIntegerBytes = "fixed_integer_bytes",
    AddressRep = "address_rep",
    // What the hole of `Valid` reads and writes (`valid.rs`).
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
    ReadCellsMakeValidArray = "read_cells_make_valid_array": "ghost function (T: free Type = _, n: Natural = _, bytes: List(Content(Byte)) = _, cells: List(Content(T)), long: length(cells) == n, keeps: whole(layout(Array(T, n))) == .Yes, bytes_long: length(bytes) == size_of(layout(Array(T, n))), filled: FilledCells(cells), bounded: _, read: _) -> Valid(Array(T, n), bytes)",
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
    OrderOfNatural = "order_of_natural": "Order(Natural)",
    OrderOfInteger = "order_of_integer": "Order(Integer)",
    AdditionOfNatural = "addition_of_natural": "Addition(Natural)",
    SubtractionOfNatural = "subtraction_of_natural": "Subtraction(Natural)",
    MultiplicationOfNatural = "multiplication_of_natural": "Multiplication(Natural)",
    DivisionOfNatural = "division_of_natural": "Division(Natural)",
    RemainderOfNatural = "remainder_of_natural": "Remainder(Natural)",
    AdditionOfInteger = "addition_of_integer": "Addition(Integer)",
    SubtractionOfInteger = "subtraction_of_integer": "Subtraction(Integer)",
    MultiplicationOfInteger = "multiplication_of_integer": "Multiplication(Integer)",
    DivisionOfInteger = "division_of_integer": "Division(Integer)",
    RemainderOfInteger = "remainder_of_integer": "Remainder(Integer)",
    OrderOfFixedInteger = "order_of_fixed_integer": "function (sign: constant Sign = _, width: constant Width = _) -> Order(FixedInteger(sign, width))",
    DecidableOrderOfFixedInteger = "decidable_order_of_fixed_integer": "function (sign: constant Sign, width: constant Width) -> DecidableOrder(FixedInteger(sign, width))",
    DecidableEqualityOfFixedInteger = "decidable_equality_of_fixed_integer": "function (sign: constant Sign, width: constant Width) -> DecidableEquality(FixedInteger(sign, width))",
    AdditionOfFixedInteger = "addition_of_fixed_integer": "function (sign: constant Sign, width: constant Width) -> Addition(FixedInteger(sign, width))",
    SubtractionOfFixedInteger = "subtraction_of_fixed_integer": "function (sign: constant Sign, width: constant Width) -> Subtraction(FixedInteger(sign, width))",
    MultiplicationOfFixedInteger = "multiplication_of_fixed_integer": "function (sign: constant Sign, width: constant Width) -> Multiplication(FixedInteger(sign, width))",
    DivisionOfFixedInteger = "division_of_fixed_integer": "function (sign: constant Sign, width: constant Width) -> Division(FixedInteger(sign, width))",
    RemainderOfFixedInteger = "remainder_of_fixed_integer": "function (sign: constant Sign, width: constant Width) -> Remainder(FixedInteger(sign, width))",
    OrderOfPart = "order_of_part": "Order(Part)",
    AdditionOfPart = "addition_of_part": "Addition(Part)",
    MultiplicationOfPart = "multiplication_of_part": "Multiplication(Part)",
    DivisionOfPart = "division_of_part": "Division(Part)",
    AdditionOfRational = "addition_of_rational": "Addition(Rational)",
    SubtractionOfRational = "subtraction_of_rational": "Subtraction(Rational)",
    MultiplicationOfRational = "multiplication_of_rational": "Multiplication(Rational)",
    DivisionOfRational = "division_of_rational": "Division(Rational)",
    AdditionOfFloat = "addition_of_float": "function (precision: constant _) -> Addition(Float(precision))",
    SubtractionOfFloat = "subtraction_of_float": "function (precision: constant _) -> Subtraction(Float(precision))",
    MultiplicationOfFloat = "multiplication_of_float": "function (precision: constant _) -> Multiplication(Float(precision))",
    DivisionOfFloat = "division_of_float": "function (precision: constant _) -> Division(Float(precision))",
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
    declared: HashMap<Role, (u32, u32)>,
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
    pub(crate) fn declaration(&self, role: Role) -> Option<(u32, u32)> {
        self.declared.get(&role).copied()
    }

    /// How many modules of roles the run has.
    pub(crate) fn count(&self) -> u32 {
        self.modules.len() as u32
    }

    /// The file of a module of roles, by its number among them.
    pub(crate) fn file(&self, module: u32) -> u32 {
        self.modules[module as usize].0
    }

    /// The name of a module of roles, by its number among them.
    pub(crate) fn name(&self, module: u32) -> &str {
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

/// The role whose expected type the walk reads, and the member that
/// plays it, which its own name in the text stands for.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Reading {
    role: Role,
    member: Member,
    /// A role the text reads that the run does not play.
    missing: Option<Role>,
}

/// Every expected type, parsed once in a process: an `external` for each
/// part, by its role and its constructor.
struct Texts {
    tree: SyntaxTree,
    statements: HashMap<(Role, Option<u32>), usize>,
}

fn texts() -> &'static Texts {
    static TEXTS: OnceLock<Texts> = OnceLock::new();
    TEXTS.get_or_init(|| {
        let mut source = String::new();
        let mut statements = HashMap::new();
        for &role in Role::ALL {
            let Some(expected) = role.expected() else {
                continue;
            };
            let constructors = expected
                .constructors
                .iter()
                .map(|&(number, text)| (Some(number), text));
            for (part, text) in std::iter::once((None, expected.type_)).chain(constructors) {
                statements.insert((role, part), statements.len());
                source.push_str("external expected: ");
                source.push_str(text);
                source.push_str(";\n");
            }
        }
        let tree = luminus_syntax::parse(source).expect("the expected types are short");
        assert!(
            tree.errors().is_empty(),
            "an expected type of a role does not parse: {:?}",
            tree.errors()
        );
        Texts { tree, statements }
    })
}

/// The statement of a part of an expected type, and the node of its type.
fn text(role: Role, part: Option<u32>) -> (Statement<'static>, Node) {
    let texts = texts();
    let index = texts.statements[&(role, part)];
    let statement = texts
        .tree
        .statements()
        .nth(index)
        .expect("each part is a statement");
    let StatementForm::External { declared_type, .. } = statement.statement(statement.root())
    else {
        unreachable!("each part is an `external`");
    };
    (statement, declared_type)
}

/// Checks a member that plays a role against the role's expected type
/// (Agda's `BUILTIN`, `Agda.TypeChecking.Rules.Builtin`, checked against
/// the type its table writes): the walk reads the text by role, the
/// kernel converts it with the declared type, which fills its holes,
/// and the binders of both agree in name, in mark and in whether a call
/// writes them, which is how a call places its entries (`expression.rs`,
/// `call_written`). A `type` is checked so at its former and at each
/// constructor the text lists, a constructor binder by binder. What does not fit is LUS1015 at the
/// attribute, and a role the text reads that the run does not play is
/// LUS1004 there. Nothing the walk did stays.
///
/// Time: the walk of the text and one conversion, O(the nodes of the two
/// types), for each part.
pub(crate) fn fits_expected(
    check: &mut Ck<'_>,
    role: Role,
    member: Member,
    attribute: Node,
) -> Elab<()> {
    let Some(expected) = role.expected() else {
        return Ok(());
    };
    let mut parts = vec![(None, expected.type_, member)];
    for &(number, text) in expected.constructors {
        let constructor = check
            .run()
            .constructors(None, member)
            .and_then(|constructors| constructors.get(number as usize))
            .map(|constructor| constructor.member);
        let Some(constructor) = constructor else {
            return Err(differs(check, role, attribute, text));
        };
        parts.push((Some(number), text, constructor));
    }
    for (part, written, of) in parts {
        let (fits, missing) = part_fits(check, (role, member), part, of)?;
        if let Some(missing) = missing {
            return Err(not_played(check, role, missing, attribute));
        }
        if !fits {
            return Err(differs(check, role, attribute, written));
        }
    }
    Ok(())
}

/// LUS1004 at the attribute of a role: it reads `missing` beside it,
/// which the run does not play where it is declared.
pub(crate) fn not_played(check: &mut Ck<'_>, role: Role, missing: Role, attribute: Node) -> Stop {
    check.run_mut().error(
        Code::UnknownName,
        at_node(attribute),
        Message::new(
            "the role `{role}` reads the role `{missing}` beside it, which no declaration of this run plays",
        )
        .with("role", Named::Text(role.name().to_owned()))
        .with("missing", Named::Text(missing.name().to_owned())),
    )
}

/// LUS1015: the declaration is not of the type its role is read at.
fn differs(check: &mut Ck<'_>, role: Role, attribute: Node, expected: &str) -> Stop {
    check.run_mut().error(
        Code::AttributeDoesNotFit,
        at_node(attribute),
        Message::new("the role `{role}` is read at `{expected}`, and this declaration is not")
            .with("role", Named::Text(role.name().to_owned()))
            .with("expected", Named::Text(expected.to_owned())),
    )
}

/// Whether the member `of` has the type of a part of the expected type
/// of a role, and a role the text reads that the run does not play.
fn part_fits(
    check: &mut Ck<'_>,
    (role, member): (Role, Member),
    part: Option<u32>,
    of: Member,
) -> Elab<(bool, Option<Role>)> {
    let declared = check
        .run()
        .writer
        .declaration(of)
        .ok_or(Wrong::Malformed)?
        .type_();
    let (statement, node) = text(role, part);
    let tried = attempt(check);
    let run = check.run_mut();
    let statement = std::mem::replace(&mut run.statement, statement);
    let of_statement = std::mem::take(&mut run.of_statement);
    let context = std::mem::take(&mut run.context);
    run.reading_role = Some(Reading {
        role,
        member,
        missing: None,
    });
    let first = run.unknowns.len();
    let fits = compared(check, node, declared, first, part.is_some());
    let run = check.run_mut();
    let missing = run.reading_role.take().and_then(|reading| reading.missing);
    run.statement = statement;
    run.of_statement = of_statement;
    run.context = context;
    give_up(check, tried);
    Ok((matches!(fits, Ok(true)), missing))
}

/// Whether the type a text writes at `node` is the declared type, holes
/// filled, with binders that a call reads alike. A constructor is
/// compared binder by binder and by its result (`by_binders`).
fn compared(
    check: &mut Ck<'_>,
    node: Node,
    declared: Term,
    first: usize,
    constructor: bool,
) -> Elab<bool> {
    let typed = check.declared_type(|check| {
        let typed = crate::expression::type_form(check, node)?;
        let sort = typed.type_();
        Ok::<_, Stop>((typed, sort))
    })?;
    let expected = check.value(&typed)?;
    let declared = check.evaluate(declared, Environment::EMPTY)?;
    let compare = |check: &mut Ck<'_>| -> Elab<Conversion<Unknown>> {
        if constructor {
            by_binders(check, expected, declared)
        } else {
            Ok(check.convert_at_last(expected, declared)?)
        }
    };
    let answer = compare(check)?;
    if matches!(answer, Conversion::Different) {
        return Ok(false);
    }
    // What waited on a hole the comparison filled is taken up, and the
    // two are compared again where the answer waited.
    crate::unify::finish(check, first)?;
    if !matches!(answer, Conversion::Equal) && !matches!(compare(check)?, Conversion::Equal) {
        return Ok(false);
    }
    signatures_agree(check, expected, declared)
}

/// Two function types compared binder by binder, under one variable for
/// each, and then by their results, their kinds aside: the type of a
/// constructor has the kind its rule gives, which no `type` writes.
fn by_binders(
    check: &mut Ck<'_>,
    expected: Value<Unknown>,
    declared: Value<Unknown>,
) -> Elab<Conversion<Unknown>> {
    let (Value::FunctionType(_), Value::FunctionType(_)) =
        (check.weak_head(expected)?, check.weak_head(declared)?)
    else {
        return Ok(check.convert_at_last(expected, declared)?);
    };
    let mut expected = check.telescope(expected)?;
    let mut declared = check.telescope(declared)?;
    if expected.count() != declared.count() {
        return Ok(Conversion::Different);
    }
    let mut answer = Conversion::Equal;
    for _ in 0..expected.count() {
        let (one, other) = (check.parameter(&expected)?, check.parameter(&declared)?);
        match check.convert_at_last(one, other)? {
            Conversion::Different => return Ok(Conversion::Different),
            Conversion::Equal => {}
            waits => answer = waits,
        }
        let variable = check.bind(&mut declared)?;
        check.give(&mut expected, variable)?;
    }
    let (one, other) = (check.result(&expected)?, check.result(&declared)?);
    Ok(match check.convert_at_last(one, other)? {
        Conversion::Equal => answer,
        other => other,
    })
}

/// Whether two function types have binders of one name and one mark
/// each, written or left out alike; true of two types that are no
/// function types.
fn signatures_agree(
    check: &mut Ck<'_>,
    expected: Value<Unknown>,
    declared: Value<Unknown>,
) -> Elab<bool> {
    let (Value::FunctionType(_), Value::FunctionType(_)) =
        (check.weak_head(expected)?, check.weak_head(declared)?)
    else {
        return Ok(true);
    };
    let expected = check.telescope(expected)?;
    let declared = check.telescope(declared)?;
    let (expected, declared) = (check.signature(&expected)?, check.signature(&declared)?);
    Ok(expected.len() == declared.len()
        && expected.iter().zip(&declared).all(|(expected, declared)| {
            let written = |sign: &luminus_kernel::Sign| sign.asked == Asked::Written;
            (expected.name.is_none() || expected.name == declared.name)
                && expected.mark == declared.mark
                && written(expected) == written(declared)
        }))
}

/// A name of the expected type of a role where no binder of the text
/// binds it: the member that plays the role it names, which is the member
/// checked for the role read.
pub(crate) fn mention_in_text(check: &mut Ck<'_>, written: &str) -> Elab<Typed<Unknown>> {
    let reading = check.run().reading_role.expect("a text of a role is read");
    let role = Role::of_name(written);
    debug_assert!(
        role.is_some(),
        "the expected type of `{}` names `{written}`, which is no role",
        reading.role.name()
    );
    let role = role.ok_or(Wrong::Malformed)?;
    if role == reading.role {
        return own(check, reading.member);
    }
    match role_mention(check, role)? {
        Some(mention) => Ok(mention),
        None => {
            if let Some(reading) = &mut check.run_mut().reading_role {
                reading.missing.get_or_insert(role);
            }
            Err(Wrong::Malformed.into())
        }
    }
}

impl<'s> Elaboration<'s> {
    /// The block and the member that play a role where the walk stands:
    /// of an earlier block of the file, or of the module of roles that
    /// declares it where that module is below the file. None where the
    /// run has no declaration of it that the file sees, or where the
    /// declaration did not stand.
    pub(crate) fn role(&mut self, role: Role) -> Option<(&'s Arc<Block>, Member)> {
        let names: &'s crate::names::Names = self.names;
        if let Some((block, member)) = names.roles.get(&role) {
            return Some((block, *member));
        }
        let program: &'s crate::names::Program = self.program;
        let (module, _) = program.roles.declaration(role)?;
        if !names.header.below.reaches_roles_of(module) {
            return None;
        }
        if !self.roles_read.contains(&role) {
            self.roles_read.push(role);
        }
        match program.module(program.roles.file(module))? {
            Stands::Module(module) => module
                .names
                .roles
                .get(&role)
                .map(|(block, member)| (block, *member)),
            _ => None,
        }
    }

    /// The role a member plays that a rule asks for by the member it
    /// names (`Known::stating`, `Run::stated`): of the file's own blocks,
    /// or of a module of roles below the file. O(the modules of roles).
    pub(crate) fn stating_role(
        &self,
        stating: Stating,
        named: Option<(&Arc<Block>, Member)>,
    ) -> Option<Role> {
        let key = (
            stating,
            named.map(|(block, member)| (Arc::as_ptr(block) as usize, member)),
        );
        if let Some(role) = self.names.stated.get(&key) {
            return Some(*role);
        }
        let program: &crate::names::Program = self.program;
        (0..program.roles.count()).find_map(|module| {
            if !self.names.header.below.reaches_roles_of(module) {
                return None;
            }
            match program.module(program.roles.file(module))? {
                Stands::Module(found) => found.names.stated.get(&key).copied(),
                _ => None,
            }
        })
    }

    /// The member of the block in work that plays a role, where a
    /// statement before the one in work declared it and it stood.
    pub(crate) fn role_in_work(&self, role: Role) -> Option<Member> {
        self.roles_in_work
            .iter()
            .find(|(played, _)| *played == role)
            .map(|(_, member)| *member)
    }
}
