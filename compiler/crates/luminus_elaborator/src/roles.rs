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
//! An expected type is written in the prelude's names and elaborated
//! where the attribute stands: a `_` stands for a whole type (`-> _`),
//! not for a part inside a field's result, and `size(T)` is written
//! `size_of(layout(T))`. `Layout` is the type and `LayoutOf` the function
//! `layout`.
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

use std::sync::{Arc, OnceLock};

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Asked, Conversion, Environment, Typed, Value, Wrong};
use luminus_syntax::{BinderForm, Expression, Node, Statement, StatementForm, SyntaxTree};
use luminus_terms::{Block, Member, Read, Term};

use crate::elaboration::{Elab, Elaboration, Elaborator, Stop, node as at_node};
use crate::expression::{own, role_mention};
use luminus_structures::Map;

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
    // A judgment read off a type holds for good and is no data: its proof is
    // a proposition, so a lambda captures it and two holes of it convert
    // (`language/proofs.md`). `Plain` is a function type, objective as one.
    Objective = "Objective": "function (P: Type) -> proposition Type",
    Splits = "Splits": "function (T: Type) -> proposition Type",
    Capturable = "Capturable": "function (P: Type) -> proposition Type",
    NoSize = "NoSize": "function (T: Type) -> proposition Type",
    Plain = "Plain",
    NoMask = "NoMask": "function (S: Type) -> proposition Type",
    OneValue = "OneValue": "function (T: Type) -> proposition Type",
    Depth = "depth",
    Nodes = "nodes",
    Computes = "Computes",
    Gives = "Gives",
    Natural = "Natural",
    Integer = "Integer",
    Bool = "Bool",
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
    // The traits of the moves of a token (`language/tokens.md`, The
    // moves), whose instances the search writes its moves through.
    Fractional = "Fractional": "ghost function (Token: function (part: Part) -> tracked Type) -> free Type" { 0: "function (Token: function (part: Part) -> tracked Type, split: tracked function (p: Part, q: Part, whole: Token(part_sum(p, q))) -> (left: Token(p), right: Token(q)), join: tracked function (p: Part, q: Part, left: Token(p), right: Token(q)) -> (whole: Token(part_sum(p, q)))) -> Fractional(Token)" },
    Freezable = "Freezable": "ghost function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type, Fact: function (T: Type, at: Pointer(T), content: Content(T)) -> ghost Type) -> free Type" { 0: "function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type, Fact: function (T: Type, at: Pointer(T), content: Content(T)) -> ghost Type, freeze: tracked function (T: Type = _, at: Pointer(T), content: ghost Content(T) = _, part: Part = _, token: Token(T, at, content, part) = _) -> Fact(T, at, content), thaw: tracked function (T: Type, at: Pointer(T), content: ghost Content(T), splits: Splits(T) = _, fact: Fact(T, at, content)) -> (part: Part, token: Token(T, at, content, part))) -> Freezable(Token, Fact)" },
    Divisible = "Divisible": "ghost function (Token: function (T: Type, at: Pointer(T), part: Part) -> tracked Type) -> ghost Type" { 0: "function (Token: function (T: Type, at: Pointer(T), part: Part) -> tracked Type) -> Divisible(Token)" },
    Shelled = "Shelled": "ghost function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type) -> ghost Type" { 0: "function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type) -> Shelled(Token)" },
    Forgettable = "Forgettable": "ghost function (Token: function (T: free Type, at: Pointer(T), content: Content(T)) -> tracked Type) -> free Type" { 0: "function (Token: function (T: free Type, at: Pointer(T), content: Content(T)) -> tracked Type, forget: tracked function (T: free Type, at: Pointer(T), content: ghost Content(T), token: Token(T, at, content)) -> (token: Token(T, at, .Uninitialized))) -> Forgettable(Token)" },
    Sliceable = "Sliceable": "ghost function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type) -> free Type" { 0: "function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type, cut: tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), cells: ghost Array(T, n), part: Part, k: Natural, within: k <= n = _, access: Token(Array(T, n), at, cells, part)) -> (left: Token(Array(T, k), at_offset(at, 0, count = k), take(k, cells), part), right: Token(Array(T, truncated_difference(n, k)), at_offset(at, k, count = truncated_difference(n, k)), drop(k, cells), part)), mend: tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), cells: ghost Array(T, n), part: Part, k: Natural, within: k <= n = _, left: Token(Array(T, k), at_offset(at, 0, count = k), take(k, cells), part), right: Token(Array(T, truncated_difference(n, k)), at_offset(at, k, count = truncated_difference(n, k)), drop(k, cells), part)) -> (access: Token(Array(T, n), at, cells, part)), as_cell: tracked function (T: linear Type, at: Pointer(Array(T, 1)), cells: ghost Array(T, 1), part: Part, access: Token(Array(T, 1), at, cells, part)) -> (cell: Token(T, at_cell(at, 0), content_at(cells, 0), part)), as_array: tracked function (T: linear Type, at: Pointer(Array(T, 1)), cells: ghost Array(T, 1), part: Part, cell: Token(T, at_cell(at, 0), content_at(cells, 0), part)) -> (access: Token(Array(T, 1), at, cells, part)), spread: tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), access: Token(Array(T, n), at, .Uninitialized, 1)) -> (access: Token(Array(T, n), at, [.Uninitialized; n], 1)), gather: tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), access: Token(Array(T, n), at, [.Uninitialized; n], 1)) -> (access: Token(Array(T, n), at, .Uninitialized, 1))) -> Sliceable(Token)" },
    Reinterpretable = "Reinterpretable": "ghost function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type) -> free Type" { 0: "function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type, as_bytes: tracked function (T: Type = _, at: Pointer(T), content: Content(T) = _, access: Token(T, at, content, 1) = _) -> _, as_full_bytes: tracked function (T: Type = _, at: Pointer(T), item: ghost T = _, part: Part, filled: Filled(item) = _, access: Token(T, at, .Initialized(item), part)) -> _, as_value: tracked function (T: Type, raw: Pointer(Array(Byte, size_of(layout(T)))), bytes: ghost Array(Byte, size_of(layout(T))) = _, part: Part = _, valid: Valid(T, bytes) = _, kept: Kept(T, bytes, part) = _, aligned: _ = _, access: Token(Array(Byte, size_of(layout(T))), raw, bytes, part)) -> _, as_uninitialized: tracked function (T: Type = _, raw: Pointer(Array(Byte, size_of(layout(T)))), whole: whole(layout(T)) == .Yes = _, aligned: _ = _, access: Token(Array(Byte, size_of(layout(T))), raw, [.Uninitialized; size_of(layout(T))], 1) = _) -> _) -> Reinterpretable(Token)" },
    EqualContentsGiveEqualArrays = "equal_contents_give_equal_arrays": "function (T: linear Type = _, n: Natural = _, a: ghost Array(T, n) = _, b: ghost Array(T, n) = _, same: Equal(T = List(Content(T)), a, b)) -> a == b",
    // The token of an invariant that is open, and the instructions of the
    // target an atomic region admits (`luminus_kernel`, `replay/region.rs`).
    Opened = "Opened",
    // The waits (`language/concurrency.md`, Waits): what a thread owes, a
    // wait it may spend, the signals a loop waits on, and the call that
    // spends a wait at a turn (`luminus_kernel`, `termination.rs`,
    // `Descent`), whose binder at 2 is the `Waits` it spends one of.
    Obligations = "Obligations": "function (thread: _, owed: _) -> tracked Type",
    Observed = "Observed": "function (thread: _, signal: _) -> tracked Type",
    Waits = "Waits": "ghost function (signals: _) -> ghost Type",
    Wait = "wait",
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
    Float = "Float": "function (precision: Precision) -> free Type",
    Precision = "Precision",
    LayoutOf = "layout": "function (T: Type) -> Layout",
    Layout = "Layout": "ghost Type" { 0: "function (kind: Scalar, size: Natural, align: Natural) -> Layout" },
    Scalar = "Scalar": "ghost Type" { 0: "function (signed: Bool) -> Scalar" },
    // A read and a write of a cell (`language/memory.md`).
    Allocate = "allocate",
    Read = "read": "function (T: free Type = _, at: Pointer(T), content: Content(T) = _, part: Part = _, full: Full(content) = _, access: Access(at, content, part = part) = _) -> (got: T, same: .Initialized(got) == content, access: Access(at, content, part = part))",
    MoveOut = "move_out": "function (T: linear Type = _, at: Pointer(T), content: Content(T) = _, full: Full(content) = _, access: Access(at, content) = _) -> (got: T, same: .Initialized(got) == content, access: Access(at, .Uninitialized))",
    Write = "write": "function (T: linear Type = _, at: Pointer(T), access: Access(at, .Uninitialized) = _, value: T) -> (access: Access(at, value))",
    // The number of an address, and `==` and `!=` on two.
    AddressOf = "address": "function (T: Type = _, at: Pointer(T)) -> FixedInteger(.Unsigned, .Bits64)",
    DecideAddressEqual = "decide_address_equal": "function (T: Type, a: Pointer(T), b: Pointer(T)) -> Decision(address(at = a) == address(at = b))",
    DecideAddressNotEqual = "decide_address_not_equal": "function (T: Type, a: Pointer(T), b: Pointer(T)) -> Decision(address(at = a) != address(at = b))",
    // What the checker knows of the tokens it holds (`token_facts.rs`),
    // each a look at the tokens it takes (`luminus_kernel`, `looks.rs`).
    TokenBounded = "bounded": "tracked function (T: Type, at: Pointer(T), content: ghost Content(T), part: Part, sized: _, access: Access(at, content, part = part)) -> (access, fact: _)",
    TokensApart = "apart": "tracked function (T: Type = _, a: Pointer(T), b: Pointer(T), x: ghost Content(T) = _, y: ghost Content(T) = _, p: Part = _, q: Part = _, above: _ = _, sized: _ = _, left: Access(a, x, part = p), right: Access(b, y, part = q)) -> (left, right, fact: Not(Equal(a, b)))",
    TokensAgree = "agree": "tracked function (T: Type = _, at: Pointer(T), x: ghost Content(T) = _, y: ghost Content(T) = _, p: Part = _, q: Part = _, sized: _ = _, left: Access(at, x, part = p), right: Access(at, y, part = q)) -> (left, right, fact: Equal(x, y))",
    BelowFrozen = "below_frozen": "tracked function (T: Type, at: Pointer(T), x: Content(T), y: Content(T), part: Part, sized: _, access: Access(at, x, part = part), frozen: Frozen(at, y)) -> (access, fact: _, same: Equal(x, y))",
    Placed = "placed": "tracked function (T: Type = _, at: Pointer(T), content: ghost Content(T) = _, part: Part = _, access: Access(at, content, part = part) = _) -> (access, aligned: _, not_null: _, inside: _)",
    // A view of a type into a number system, and the facts the checker
    // makes through one (`views.rs`).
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
    // The operations at each number (`operators.rs`).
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
    // The vectors of `simd.lus`: the former and the count of its lanes,
    // which `layout` reads, the lanes a vector is known by, and what a
    // vector literal is written with.
    Vector = "Vector",
    LaneCount = "count": "function (lanes: _) -> Natural",
    Lane = "lane",
    Splat = "splat": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _, x: FixedInteger(sign, width)) -> (v: Vector(sign, width, lanes), same: _)",
    Insert = "insert": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes), i: FixedInteger(.Unsigned, .Bits64), x: FixedInteger(sign, width), inside: _ = _) -> (result: Vector(sign, width, lanes), at: lane(result, _) == _, others: ghost function (j: Natural, below: j < count(lanes), other: _) -> lane(result, j) == lane(v, j))",
    // A value seen through its layout (the prelude, `rep`) and the words
    // of `bytes.lus` it gives.
    Rep = "rep",
    RepCells = "rep_cells",
    FixedIntegerBytes = "fixed_integer_bytes",
    AddressRep = "address_rep",
    // What the hole of `Valid` reads and writes (`valid.rs`).
    Valid = "Valid": "ghost function (T: Type, bytes: List(Content(Byte))) -> ghost Type",
    Kept = "Kept": "ghost function (T: Type, bytes: List(Content(Byte)), part: Part) -> ghost Type",
    ToBytes = "to_bytes": "function (T: Type = _, item: T) -> List(Content(Byte))",
    CellsAsArray = "cells_as_array": "ghost function (T: linear Type = _, n: Natural = _, cells: List(Content(T)), long: length(cells) == n) -> Array(T, n)",
    Bounded = "Bounded": "function (T: Type = _, value: T) -> ghost Type",
    HeldBounded = "held_bounded": "function (T: Type = _, value: T) -> Bounded(value)",
    BytesOf = "bytes_of": "function (T: Type = _, at: Pointer(T)) -> Pointer(Array(Byte, size_of(layout(T))))",
    Number = "number": "function (n: FixedInteger(.Unsigned, .Bits8)) -> Byte",
    Piece = "piece": "ghost function (T: Type = _, of: Pointer(T), k: Natural) -> Byte",
    AddressAs = "address_as": "ghost function (U: Type = _, T: Type, of: Pointer(U)) -> Pointer(T)",
    FromNumbers = "from_numbers": "ghost function (sign: Sign, width: Width = _, values: List(FixedInteger(.Unsigned, .Bits8))) -> FixedInteger(sign, width)",
    Numbers = "numbers": "function (values: List(FixedInteger(.Unsigned, .Bits8))) -> List(Byte)",
    NumbersAtReadAsInteger = "numbers_at_read_as_integer": "function (sign: Sign, width: Width, values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural, inside: _) -> take(_, _) == contents(_)",
    NumberAt = "number_at": "ghost function (values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural) -> Byte",
    NumberAtReadsAsByte = "number_at_reads_as_byte": "function (values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural, inside: at < length(numbers(values))) -> take(1, drop(at, contents(numbers(values)))) == contents(.Prepend(number_at(values, at), .Nil))",
    Whole = "whole": "function (layout: Layout) -> Bool",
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
    // The monoid a log grows by (`language/syntax.md`, Where paths meet),
    // read by the places of the fields of its record.
    Monoid = "Monoid": "ghost function (T: Type) -> ghost Type" { 0: "function (T: Type, unit: T, join: ghost function (left: T, right: T) -> T, unit_left: function (item: T) -> Equal(join(left = unit, right = item), item), unit_right: function (item: T) -> Equal(join(left = item, right = unit), item), associative: function (a: T, b: T, c: T) -> Equal(join(left = join(left = a, right = b), right = c), join(left = a, right = join(left = b, right = c)))) -> Monoid(T)" },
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
    #[must_use]
    pub fn declaration(&self, role: Role) -> Option<(u32, u32)> {
        self.declared.get(&role).copied()
    }

    /// The file of a module of roles, by its number among them.
    #[must_use]
    pub fn file(&self, module: u32) -> u32 {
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
    statements: Map<(Role, Option<u32>), usize>,
}

fn texts() -> &'static Texts {
    static TEXTS: OnceLock<Texts> = OnceLock::new();
    TEXTS.get_or_init(|| {
        let mut source = String::new();
        let mut statements = Map::default();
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

/// The names of the binders of a role's expected type, in the order its
/// text writes them: what a call the elaborator writes names, read at
/// their places (`expression.rs`, `call_written`). None for a role with
/// no text, or one whose type is no function type.
pub(crate) fn binder_names(role: Role) -> Option<Vec<Option<&'static str>>> {
    role.expected()?;
    let (statement, node) = text(role, None);
    let Expression::Function { binders, .. } = statement.expression(node) else {
        return None;
    };
    Some(
        binders
            .map(|binder| match statement.binder(binder) {
                BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
                    Some(statement.token_text(name))
                }
                BinderForm::Variadic | BinderForm::Error => None,
            })
            .collect(),
    )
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
/// and the binders of both agree in mark and in whether a call writes
/// them, which is how a call places its entries. Their names are not
/// compared: a call the elaborator writes names the binders of the text,
/// read at the place they have in it (`binder_names`, `expression.rs`,
/// `call_written`), so a declaration names its binders as it likes. A
/// `type` is checked so at its former and at each
/// constructor the text lists, a constructor binder by binder. What does not fit is LUS1015 at the
/// attribute, and a role the text reads that the run does not play is
/// LUS1004 there. A text that does not elaborate otherwise, as one whose
/// holes leave the kind of its function open, is a fault of this table,
/// LUS9003, so it fails every program that loads the library, never
/// passing for a declaration that does not fit. The constructors of a
/// type the kernel reads by their place are its names in its order
/// (`names_fit`). Nothing the walk did stays.
///
/// Time: the walk of the text and one conversion, O(the nodes of the two
/// types), for each part.
pub(crate) fn fits_expected(
    check: &mut Elaborator<'_>,
    role: Role,
    member: Member,
    attribute: Node,
) -> Elab<()> {
    names_fit(check, role, member, attribute)?;
    let Some(expected) = role.expected() else {
        return Ok(());
    };
    let mut parts = vec![(None, expected.type_, member)];
    for &(number, text) in expected.constructors {
        let constructor = check
            .elaboration
            .constructors(None, member)
            .and_then(|constructors| constructors.get(number as usize))
            .map(|constructor| constructor.member);
        let Some(constructor) = constructor else {
            return Err(differs(check, role, attribute, text));
        };
        parts.push((Some(number), text, constructor));
    }
    for (part, written, of) in parts {
        let (fits, missing) = part_fits(check, (role, member, attribute), part, of)?;
        if let Some(missing) = missing {
            return Err(not_played(check, role, missing, attribute));
        }
        if !fits {
            return Err(differs(check, role, attribute, written));
        }
    }
    Ok(())
}

/// The constructors of the type that plays a role, by name in the order
/// the kernel reads them by their place, where no shape tells two of them
/// apart (`luminus_kernel`, `enumerations.rs`, `layout_node.rs`): the one
/// table of each, so a library that reorders, renames or adds one is
/// refused at its attribute and no answer follows its order. None for a
/// role whose constructors no rule reads by their place.
fn constructor_names(role: Role) -> Option<&'static [&'static str]> {
    use luminus_kernel::enumerations;
    Some(match role {
        Role::Sign => enumerations::Sign::NAMES,
        Role::Width => enumerations::Width::NAMES,
        Role::Precision => enumerations::Precision::NAMES,
        Role::Bool => enumerations::Bool::NAMES,
        Role::Integer => enumerations::IntegerForm::NAMES,
        Role::Result => enumerations::ResultSide::NAMES,
        Role::Layout => luminus_kernel::LayoutNode::<Value>::NAMES,
        Role::Scalar => luminus_kernel::ScalarKind::<Value>::NAMES,
        _ => return None,
    })
}

/// Whether a role's constructors are read by their place.
pub(crate) fn reads_constructors(role: Role) -> bool {
    constructor_names(role).is_some()
}

/// LUS1015 where the constructors of the type that plays a role are not
/// those the kernel reads it by, in its order (`constructor_names`).
fn names_fit(check: &mut Elaborator<'_>, role: Role, member: Member, attribute: Node) -> Elab<()> {
    let Some(names) = constructor_names(role) else {
        return Ok(());
    };
    let declared = check
        .elaboration
        .constructors(None, member)
        .map(|constructors| {
            constructors
                .iter()
                .map(|constructor| constructor.name.clone())
                .collect::<Vec<_>>()
        });
    let fits = declared.is_some_and(|declared| {
        declared.len() == names.len()
            && declared
                .iter()
                .zip(names)
                .all(|(declared, name)| declared.as_deref() == Some(*name))
    });
    if fits {
        return Ok(());
    }
    Err(check.elaboration.error_found_by(
        Code::AttributeDoesNotFit,
        "library.md#roles",
        at_node(attribute),
        Message::new(
            "the role `{role}` reads its constructors by their place: they are `{names}`, in this order",
        )
        .with("role", Named::Text(role.name().to_owned()))
        .with("names", Named::Text(names.join("`, `"))),
    ))
}

/// LUS1004 at the attribute of a role: it reads `missing` beside it,
/// which the run does not play where it is declared.
pub(crate) fn not_played(
    check: &mut Elaborator<'_>,
    role: Role,
    missing: Role,
    attribute: Node,
) -> Stop {
    check.elaboration.error_found_by(
        Code::UnknownName,
        "library.md#roles",
        at_node(attribute),
        Message::new(
            "the role `{role}` reads the role `{missing}` beside it, which no declaration of this run plays",
        )
        .with("role", Named::Text(role.name().to_owned()))
        .with("missing", Named::Text(missing.name().to_owned())),
    )
}

/// LUS1015: the declaration is not of the type its role is read at.
fn differs(check: &mut Elaborator<'_>, role: Role, attribute: Node, expected: &str) -> Stop {
    check.elaboration.error_found_by(
        Code::AttributeDoesNotFit,
        "library.md#roles",
        at_node(attribute),
        Message::new("the role `{role}` is read at `{expected}`, and this declaration is not")
            .with("role", Named::Text(role.name().to_owned()))
            .with("expected", Named::Text(expected.to_owned())),
    )
}

/// Whether the member `of` has the type of a part of the expected type
/// of a role, and a role the text reads that the run does not play.
fn part_fits(
    check: &mut Elaborator<'_>,
    (role, member, attribute): (Role, Member, Node),
    part: Option<u32>,
    of: Member,
) -> Elab<(bool, Option<Role>)> {
    let declared = check
        .writer()
        .declaration(of)
        .ok_or(Wrong::Malformed)?
        .type_();
    let (statement, node) = text(role, part);
    // What the comparison does is never kept: it only reads whether the
    // two fit.
    let tried = crate::elaboration::attempt(check, |check| {
        let forming = check.forming(None);
        let run = &mut check.elaboration;
        let statement = std::mem::replace(&mut run.statement, statement);
        let of_statement = std::mem::take(&mut run.of_statement);
        let context = std::mem::take(&mut run.context);
        run.reading_role = Some(Reading {
            role,
            member,
            missing: None,
        });
        let first = crate::elaboration::unknowns(check).len();
        let fits = compared(check, node, declared, first, part.is_some());
        let run = &mut check.elaboration;
        let missing = run.reading_role.take().and_then(|reading| reading.missing);
        // A text that does not elaborate, but for a role it reads that
        // the run does not play, is a fault of the table, whatever the
        // declaration is: none.
        let fits = match fits {
            Ok(Fit::TextUnread) if missing.is_none() => None,
            fits => Some(matches!(fits, Ok(Fit::Fits))),
        };
        run.statement = statement;
        run.of_statement = of_statement;
        run.context = context;
        check.forming(forming);
        Ok(crate::elaboration::Tried::<(), _>::GivenUp((fits, missing)))
    })?;
    let (fits, missing) = match tried {
        crate::elaboration::Tried::GivenUp(left) => left,
        crate::elaboration::Tried::Kept(()) => (Some(false), None),
    };
    let Some(fits) = fits else {
        let text = role.expected().map_or("", |expected| expected.type_);
        return Err(check.elaboration.error(
            Code::CompilerFault,
            at_node(attribute),
            Message::new("the expected type of the role `{role}` does not elaborate: `{text}`")
                .with("role", Named::Text(role.name().to_owned()))
                .with("text", Named::Text(text.to_owned())),
        ));
    };
    Ok((fits, missing))
}

/// How the type a text writes compares with a declared type.
enum Fit {
    Fits,
    Differs,
    /// The text itself does not elaborate.
    TextUnread,
}

/// Whether the type a text writes at `node` is the declared type, holes
/// filled, with binders that a call reads alike, or whether the text
/// does not elaborate at all. A constructor is compared binder by binder
/// and by its result (`by_binders`).
fn compared(
    check: &mut Elaborator<'_>,
    node: Node,
    declared: Term,
    first: usize,
    constructor: bool,
) -> Elab<Fit> {
    let Ok(typed) = crate::definition::declared_driven(check, |check| {
        crate::expression::type_form(check, node)
    }) else {
        return Ok(Fit::TextUnread);
    };
    let expected = check.value(&typed)?;
    let declared = check.evaluate(declared, Environment::EMPTY)?;
    let compare = |check: &mut Elaborator<'_>| -> Elab<Conversion> {
        if constructor {
            by_binders(check, expected, declared)
        } else {
            Ok(crate::unify::converted_at_last(check, expected, declared)?)
        }
    };
    let answer = compare(check)?;
    if answer.differs() {
        return Ok(Fit::Differs);
    }
    // What waited on a hole the comparison filled is taken up, and the
    // two are compared again where the answer waited.
    crate::unify::finish(check, first)?;
    if !matches!(answer, Conversion::Equal) && !matches!(compare(check)?, Conversion::Equal) {
        return Ok(Fit::Differs);
    }
    Ok(match signatures_agree(check, expected, declared)? {
        true => Fit::Fits,
        false => Fit::Differs,
    })
}

/// Two function types compared binder by binder, under one variable for
/// each, and then by their results, their kinds aside: the type of a
/// constructor has the kind its rule gives, which no `type` writes.
fn by_binders(check: &mut Elaborator<'_>, expected: Value, declared: Value) -> Elab<Conversion> {
    let (Value::FunctionType(_), Value::FunctionType(_)) =
        (check.weak_head(expected)?, check.weak_head(declared)?)
    else {
        return Ok(crate::unify::converted_at_last(check, expected, declared)?);
    };
    let start = check.reading_starts();
    let (expected_type, declared_type) = (expected, declared);
    let mut expected = check.telescope(expected)?;
    let mut declared = check.telescope(declared)?;
    if expected.count() != declared.count() {
        return Ok(check.different_since(start, expected_type, declared_type));
    }
    let mut answer = Conversion::Equal;
    for _ in 0..expected.count() {
        let (one, other) = (check.parameter(&expected)?, check.parameter(&declared)?);
        match crate::unify::converted_at_last(check, one, other)? {
            different @ Conversion::Apart(_) => return Ok(different),
            Conversion::Equal => {}
            waits => answer = check.and(answer, waits),
        }
        let variable = check.bind(&mut declared)?;
        crate::unify::give_fitted(check, &mut expected, variable)?;
    }
    let (one, other) = (check.result(&expected)?, check.result(&declared)?);
    let next = crate::unify::converted_at_last(check, one, other)?;
    Ok(check.and(answer, next))
}

/// Whether two function types have binders of one mark each, written or
/// left out alike; true of two types that are no function types.
fn signatures_agree(check: &mut Elaborator<'_>, expected: Value, declared: Value) -> Elab<bool> {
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
            expected.mark == declared.mark && written(expected) == written(declared)
        }))
}

/// A name of the expected type of a role where no binder of the text
/// binds it: the member that plays the role it names, which is the member
/// checked for the role read.
pub(crate) fn mention_in_text(check: &mut Elaborator<'_>, written: &str) -> Elab<Typed> {
    let reading = check
        .elaboration
        .reading_role
        .expect("a text of a role is read");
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
            if let Some(reading) = &mut check.elaboration.reading_role {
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
        crate::outside::Asking::ask(&self.asked, crate::outside::Asked::Role(role));
        self.role_rested_on(role)
    }

    /// The role as `role` finds it, with no question noted: for a row a
    /// rule asked, which is the read (`rows_told`).
    fn role_rested_on(&mut self, role: Role) -> Option<(&'s Arc<Block>, Member)> {
        let names: &'s crate::names::Names = self.names;
        let program: &'s crate::names::Program = self.program;
        // A role of a module of roles below is one the block rests on.
        let below = program
            .roles
            .declaration(role)
            .is_some_and(|(module, _)| names.header.below.reaches_roles_of(module));
        if !names.roles.contains_key(&role) && below && !self.roles_read.contains(&role) {
            self.roles_read.push(role);
        }
        crate::outside::role(names, program, role)
    }

    /// The members of the file, of the module of each block of another
    /// file and of the modules of roles below by the row a rule asks them
    /// by, as the check is given them.
    pub(crate) fn rows_in_force(&self) -> luminus_kernel::RowsInForce<'s> {
        let names: &'s crate::names::Names = self.names;
        names.rows_in_force(self.program)
    }

    /// The member of the block in work that plays a role, where a
    /// statement before the one in work declared it and it stood.
    pub(crate) fn role_in_work(&self, role: Role) -> Option<Member> {
        self.roles_in_work
            .iter()
            .find(|(played, _)| *played == role)
            .map(|(_, member)| *member)
    }

    /// The role a member plays, of the block in work where `block` is
    /// none: from the roles of its module. O(1) expected, and the roles
    /// of the block in work for one of it.
    pub(crate) fn played_by(&self, block: Option<&Arc<Block>>, member: Member) -> Option<Role> {
        let Some(block) = block else {
            return self
                .roles_in_work
                .iter()
                .find(|(_, its)| *its == member)
                .map(|(role, _)| *role);
        };
        self.names.role_of(block, member).or_else(|| {
            self.program
                .home(Arc::as_ptr(block) as usize)
                .and_then(|module| module.names.role_of(block, member))
        })
    }
}

impl Role {
    /// The role of the trait whose instance at a former is the instance of
    /// a judgment there: the judgment's former, and `Fractional` for
    /// `Splits` (`language/proofs.md`, `Splits`).
    #[must_use]
    pub fn instancing(judgment: luminus_terms::Judgment) -> Option<Self> {
        match judgment {
            luminus_terms::Judgment::Splits => Some(Self::Fractional),
            judgment => Self::of_judgment(judgment),
        }
    }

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
            Judgment::OneValue => Self::OneValue,
            Judgment::Depth => return None,
        })
    }
}

/// What the rows the rules asked rest on, read where the walk is between
/// two of its rules (`Check::take_rows_asked`): each role a row read of a
/// module of roles below the file is read, and an instance of a judgment
/// none answers may be one whose declaration failed, which what asked
/// then rests on, as at the stage of the table. O(the rows asked), each
/// a lookup in the modules of roles.
pub(crate) fn rows_told(check: &mut Elaborator<'_>) {
    use luminus_kernel::StatedRow;
    use luminus_terms::Stating;
    for row in check.take_rows_asked() {
        let run = &mut check.elaboration;
        // The row is what the block read: the record of the block holds
        // it, the role and the slot below only say what it rests on.
        let block_at = |symbol: luminus_kernel::Symbol| {
            run.block_at(symbol.block())
                .map(|block| (Arc::clone(block), symbol.member()))
        };
        let asked = match row {
            StatedRow::Stating(stating, None) => Some(crate::outside::Row::Stating(stating, None)),
            StatedRow::Stating(stating, Some(named)) => {
                block_at(named).map(|named| crate::outside::Row::Stating(stating, Some(named)))
            }
            StatedRow::Content => Some(crate::outside::Row::Content),
            StatedRow::List => Some(crate::outside::Row::List),
        };
        if let Some(asked) = asked {
            crate::outside::Asking::ask(&run.asked, crate::outside::Asked::Row(asked));
        }
        let role = match row {
            StatedRow::Stating(Stating::Instance(judgment), Some(former)) => {
                let Some(role) = Role::instancing(judgment) else {
                    continue;
                };
                let Some((trait_block, trait_member)) = run.role_rested_on(role) else {
                    continue;
                };
                let slot = (
                    (Arc::as_ptr(trait_block) as usize, trait_member),
                    (former.block(), former.member()),
                );
                if let crate::operators::InTable::RestsOn(name, failure) =
                    run.instance_unasked(slot)
                {
                    crate::resolve::untyped(run, name, failure);
                }
                continue;
            }
            StatedRow::Stating(Stating::View, Some(_)) => Role::View,
            StatedRow::Content => Role::Content,
            StatedRow::List => Role::List,
            StatedRow::Stating(..) => {
                let Some((block, member)) = run.rows_in_force().member(row) else {
                    continue;
                };
                let Some(role) = run.played_by(Some(block), member) else {
                    continue;
                };
                role
            }
        };
        run.role_rested_on(role);
    }
}

/// Whether the weak head of a type is the former that plays `role`.
pub(crate) fn type_plays(check: &mut Elaborator<'_>, type_: Value, role: Role) -> Elab<bool> {
    Ok(
        match crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)? {
            Some((mentioned, _)) => mentioned
                .block
                .is_some_and(|block| crate::operators::plays(check, block, mentioned.member, role)),
            None => false,
        },
    )
}

/// The arguments of a value that is a call of the member that plays one
/// of `roles`, read where `stands` says (`shapes.rs`): through its
/// bindings, as every reader that steps a value is
/// (`Check::read_through`), where a call of a declared member is rigid
/// and a call of a definition waits, and both are read. A reader of a
/// former's role through a definition that names it gives the weak head.
/// None for any other value. The one reader of whether a value is a call
/// of a role's member (`luminus_cli/tests/structure.rs`, `DECIDERS`).
/// O(the bindings on the way and the roles).
pub(crate) fn library_call(
    check: &mut Elaborator<'_>,
    stands: crate::shapes::Stands,
    value: Value,
    roles: &[Role],
) -> Elab<Option<Vec<Value>>> {
    let read = |check: &mut Elaborator<'_>| {
        let through = check.read_through(value)?;
        played_call(check, through, roles)
    };
    match stands {
        crate::shapes::Stands::AsItStands => read(check),
        crate::shapes::Stands::WhereTheStepStands => crate::heads::where_it_stands(check, read),
    }
}

/// The arguments of `value`, read through, where it is a call of the
/// member that plays one of `roles`, rigid or waiting.
fn played_call(
    check: &mut Elaborator<'_>,
    value: Value,
    roles: &[Role],
) -> Elab<Option<Vec<Value>>> {
    let (block, member, arguments) = match (value, check.shape(value)?.0) {
        (_, luminus_kernel::Shape::Rigid(mentioned, Some(arguments))) => {
            (mentioned.block, mentioned.member, arguments)
        }
        (Value::Neutral(neutral), _) => match crate::equality::called(check, neutral) {
            Some(call) => call,
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Some(block) = block else {
        return Ok(None);
    };
    if !roles
        .iter()
        .any(|&role| crate::operators::plays(check, block, member, role))
    {
        return Ok(None);
    }
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    Ok(Some(values))
}
