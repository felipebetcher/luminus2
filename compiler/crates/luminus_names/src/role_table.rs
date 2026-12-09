//! The roles the compiler reads (`language/library.md`, Roles), what it
//! reads of each, and the run's table of the declaration that plays each.
//!
//! A form of the language that stands for a definition of the library
//! reads it through a role. The roles are one closed list, `Role`, as
//! rustc's lang items and Agda's builtins are; each has the name
//! `#[role(name)]` writes, which is the name of the declaration that plays
//! it in the library. That name is read by the attribute alone: no scope is
//! searched by it, so a file that binds the name to something else changes
//! no role.
//!
//! A row of `roles!` is a role and every fact the compiler reads of it,
//! and the macro writes a method of `Role` for each kind of fact, as
//! rustc's `language_item_table!` holds the name and the target of a lang
//! item in one row, and as Cranelift's meta crate and LLVM's TableGen
//! generate each question about an instruction from its one definition.
//! So a role is added by one row, and no reader names the roles it
//! answers none for. A row is `Variant = "name"`, then, where the role has
//! them, in this order:
//! - `: "type" { number: "type" }`: the type a declaration that plays it
//!   has, and that of each constructor the compiler reads, as source text
//!   whose names are roles and binders of the text and whose `_` stands
//!   where the compiler reads nothing (`Expected`), which the checker
//!   checks (`luminus_checker_state`, `roles.rs`): a hole the comparison
//!   with the declared type fills, in a result that is no tuple too,
//!   where a program's `_` would be a field with nowhere to go (LUS2002);
//! - `known(name = Role, ... => Known)`: what the rules know the member
//!   that plays it as (`luminus_rules`, `known.rs`), each other role it
//!   names bound by a name, which the checker states where the role is
//!   declared (`luminus_checker`, `roles.rs`, `state_role`);
//! - `constructors(table)` or `constructors(one)`: how the rules read the
//!   constructors of its type (`ConstructorsRead`);
//! - `operator("/")`: the operator a call of it is written as in a
//!   message, where no instance says one;
//! - `row(Row::Puts)`: the instruction of the backend's table a declared
//!   function that plays it is (`luminus_copies`, `Row`), checked by its
//!   type where it is declared.
//!
//! A row that leaves one out has none of it. A rule may read less than a
//! call is written by, as an instruction is read by its kind alone, so a
//! row may have both a known name and a type. A row with neither a known
//! name, a type nor constructors would be checked by nothing where its
//! role is declared, and does not compile.
//!
//! The run's table (`Roles`, in `Program`) holds the module and the
//! statement of the one declaration of each role, made from the syntax
//! when the run loads (`declared`): a second declaration is LUS1007 where
//! it is read (`luminus_checker_state`, `attributes.rs`), and plays nothing.
//!
//! Time: O(1) for a lookup by role, and O(the roles) for one by what a
//! role is known as (`answering`, `of_judgment`). `declared` is O(the
//! attributes of a file), and `Roles::new` O(the roles declared), keeping
//! the row each answers alone.
//!
//! tidy(raw_constructor_number): the role table, which states the type of a constructor at its
//! number

use luminus_abstract_syntax::Statement;
use luminus_copies::Row;
use luminus_rules::enumerations;
use luminus_rules::terms::{
    FractionLaw, Instruction, Judgment, Known, ListFunction, Memory, NumberOf, Operation, RepWord,
    Table, Target,
};
use luminus_rules::{LayoutNode, ScalarKind, Value};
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
            constructors: const {
                &[$((luminus_rules::terms::ConstructorNumber::of_raw($number), $constructor)),*]
            },
        })
    };
    (@known $companion:ident) => {
        None
    };
    (@known $companion:ident $($named:ident = $role:ident),+ => $known:expr) => {{
        $(let $named = $companion(Role::$role);)+
        $(let $named = $named?;)+
        Some($known)
    }};
    (@known $companion:ident $known:expr) => {
        Some($known)
    };
    (@bound) => {
        &[]
    };
    (@bound $($named:ident = $role:ident),+ => $known:expr) => {
        &[$(Role::$role),+]
    };
    (@bound $known:expr) => {
        &[]
    };
    (@constructors) => {
        None
    };
    (@constructors one) => {
        Some(ConstructorsRead::One)
    };
    (@constructors $names:expr) => {
        Some(ConstructorsRead::Named($names))
    };
    (@operator) => {
        None
    };
    (@operator $operator:literal) => {
        Some($operator)
    };
    (@row) => {
        None
    };
    (@row $row:expr) => {
        Some($row)
    };
    (@written) => {
        false
    };
    (@written $($any:tt)+) => {
        true
    };
    ($($variant:ident = $name:literal
        $(: $type_:literal $({ $($number:literal : $constructor:literal),* $(,)? })?)?
        $(known($($known:tt)*))?
        $(constructors($($constructors:tt)*))?
        $(operator($operator:literal))?
        $(row($row:expr))?,)*) => {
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
            /// rule checks it (`fits_expected`).
            #[must_use]
            pub fn expected(self) -> Option<Expected> {
                match self {
                    $(Self::$variant => roles!(@expected $($type_ $({ $($number : $constructor),* })?)?),)*
                }
            }

            /// What the rules know the member that plays the role as
            /// (`luminus_rules`, `known.rs`), where a rule reads it. The
            /// roles its row names beside it are asked of `companion`, each
            /// once, in the order the row names them and all before the
            /// answer, so whoever asks hears of the first the run does not
            /// play; the answer is none where one is not played.
            pub fn known(
                self,
                mut companion: impl FnMut(Role) -> Option<Target>,
            ) -> Option<Known> {
                match self {
                    $(Self::$variant => roles!(@known companion $($($known)*)?),)*
                }
            }

            /// The roles its known name binds beside it, in the order its
            /// row names them.
            fn bound(self) -> &'static [Role] {
                match self {
                    $(Self::$variant => roles!(@bound $($($known)*)?),)*
                }
            }

            /// How the rules read the constructors of the type that plays
            /// the role, where they read them by their place.
            #[must_use]
            pub fn constructors_read(self) -> Option<ConstructorsRead> {
                match self {
                    $(Self::$variant => roles!(@constructors $($($constructors)*)?),)*
                }
            }

            /// The instruction of the backend's table a declared function
            /// that plays the role is.
            pub(crate) fn row(self) -> Option<Row> {
                match self {
                    $(Self::$variant => roles!(@row $($row)?),)*
                }
            }

            /// The operator its row writes a call of the role as.
            fn operator_written(self) -> Option<&'static str> {
                match self {
                    $(Self::$variant => roles!(@operator $($operator)?),)*
                }
            }
        }

        // Every role is checked where it is declared by a reader it has:
        // the rule that knows it, the type it is read at, or the names of
        // its constructors.
        const _: () = {
            $(assert!(
                roles!(@written $($($known)*)?)
                    || roles!(@written $($type_)?)
                    || roles!(@written $($($constructors)*)?),
                concat!(
                    "the role `", $name, "` has neither a rule that reads it, ",
                    "an expected type nor constructors read by place"
                ),
            );)*
        };
    };
}

// tidy(decides known_quotient): the row of the role a declaration states, written into its block
roles! {
    // The names the rules know (`luminus_rules`, `known.rs`).
    Unit = "Unit" known(Known::Unit),
    Empty = "Empty" known(Known::Empty),
    Equal = "Equal" known(unit = Unit, empty = Empty => Known::Equal { unit, empty }),
    Equivalent = "Equivalent" known(Known::Equivalent),
    Quotient = "Quotient" known(equivalent = Equivalent => Known::Quotient { equivalent }),
    // A judgment read off a type holds for good and is no data: its proof is
    // a proposition, so a lambda captures it and two holes of it convert
    // (`language/proofs.md`). `Plain` is a function type, objective as one.
    Objective = "Objective": "function (P: Type) -> proposition Type"
        known(Known::Judged(Judgment::Objective)),
    Splits = "Splits": "function (T: Type) -> proposition Type"
        known(Known::Judged(Judgment::Splits)),
    Capturable = "Capturable": "function (P: Type) -> proposition Type"
        known(Known::Judged(Judgment::Capturable)),
    NoSize = "NoSize": "function (T: Type) -> proposition Type"
        known(Known::Judged(Judgment::NoSize)),
    Plain = "Plain" known(Known::Judged(Judgment::Plain)),
    NoMask = "NoMask": "function (S: Type) -> proposition Type"
        known(Known::Judged(Judgment::NoMask)),
    OneValue = "OneValue": "function (T: Type) -> proposition Type"
        known(Known::Judged(Judgment::OneValue)),
    Depth = "depth" known(natural = Natural => Known::Depth { natural }),
    Nodes = "nodes" known(natural = Natural => Known::Nodes { natural }),
    Computes = "Computes" known(equal = Equal => Known::Computes { equal }),
    Gives = "Gives" known(Known::Gives),
    Natural = "Natural" known(Known::Natural) constructors(enumerations::NaturalForm::NAMES),
    Integer = "Integer"
        known(natural = Natural => Known::Integer { natural })
        constructors(enumerations::IntegerForm::NAMES),
    Bool = "Bool" constructors(enumerations::Bool::NAMES),
    List = "List" known(Known::List) constructors(enumerations::ListForm::NAMES),
    StaticCell = "static" known(Known::StaticCell),
    Obligations = "Obligations" known(list = List => Known::Obligations { list }),
    // What the body of `main` is entered under and may leave at its exits
    // (`luminus_rules`, `main_type.rs`): the `Mask` of the first thread at
    // `.Top`, what it owes, and the `Device` of each declared address.
    ThreadId = "ThreadId": "ghost Type",
    FirstThread = "first": "ThreadId",
    Bound = "Bound": "ghost Type" constructors(enumerations::BoundForm::NAMES),
    // Who opens an invariant, which the count reads by the place of its
    // constructors (`luminus_values`, `enumerations.rs`), and the token of
    // one open, of that kind.
    InvariantKind = "Kind": "ghost Type" { 1: "function (thread: ThreadId) -> Kind", 2: "function (cells: List(Pointer(FixedInteger(.Unsigned, .Bits64)))) -> Kind" }
        constructors(enumerations::InvariantKind::NAMES),
    Mask = "Mask" known(first = FirstThread, bound = Bound => Known::Mask { first, bound }),
    Signal = "Signal": "ghost Type",
    Device = "Device" known(Known::Device),
    Sign = "Sign" known(Known::Sign) constructors(enumerations::Sign::NAMES),
    Width = "Width" known(Known::Width) constructors(enumerations::Width::NAMES),
    FixedInteger = "FixedInteger"
        known(sign = Sign, width = Width => Known::FixedInteger { sign, width }),
    Part = "Part" known(Known::Part),
    Rational = "Rational" known(Known::Rational),
    NaturalSum = "natural_sum"
        known(of = Natural => Known::Operation { operation: Operation::Sum, of }),
    TruncatedDifference = "truncated_difference"
        known(of = Natural => Known::Operation { operation: Operation::Difference, of }),
    Half = "half" known(of = Natural => Known::Operation { operation: Operation::Half, of }),
    QuotientCount = "quotient_count"
        known(of = Natural => Known::Operation { operation: Operation::QuotientCount, of }),
    RemainderCount = "remainder_count"
        known(of = Natural => Known::Operation { operation: Operation::RemainderCount, of }),
    NaturalProduct = "natural_product"
        known(of = Natural, sum = NaturalSum => Known::Operation { operation: Operation::Product { sum }, of }),
    PowerOfTwo = "power_of_two"
        known(of = Natural, sum = NaturalSum => Known::Operation { operation: Operation::PowerOfTwo { sum }, of }),
    NaturalLessOrEqual = "NaturalLessOrEqual"
        known(of = Natural, unit = Unit, empty = Empty => Known::Operation { operation: Operation::LessOrEqual { unit, empty }, of }),
    SignedDifference = "signed_difference"
        known(of = Natural, integer = Integer => Known::Operation { operation: Operation::SignedDifference { integer }, of }),
    NaturalOf = "natural"
        known(of = Natural, fixed = FixedInteger => Known::NumberOf { number: NumberOf::Natural { fixed }, of }),
    IntegerOf = "integer"
        known(of = Integer, fixed = FixedInteger => Known::NumberOf { number: NumberOf::Integer { fixed }, of }),
    NaturalTotalQuotient = "natural_total_quotient"
        known(of = Natural => Known::Operation { operation: Operation::Quotient, of }),
    NaturalTotalRemainder = "natural_total_remainder"
        known(of = Natural => Known::Operation { operation: Operation::Remainder, of }),
    IntegerTotalQuotient = "integer_total_quotient"
        known(of = Integer => Known::Operation { operation: Operation::Quotient, of }),
    IntegerTotalRemainder = "integer_total_remainder"
        known(of = Integer => Known::Operation { operation: Operation::Remainder, of }),
    FlooredQuotient = "floored_quotient"
        known(of = Integer => Known::Operation { operation: Operation::FlooredQuotient, of }),
    Modulo = "modulo" known(of = Integer => Known::Operation { operation: Operation::Modulo, of }),
    IntegerMinimum = "integer_minimum"
        known(of = Integer => Known::Operation { operation: Operation::Minimum, of }),
    IntegerMaximum = "integer_maximum"
        known(of = Integer => Known::Operation { operation: Operation::Maximum, of }),
    // The declared formers the backend's table lays out, or the rules of
    // a record in a cell read (`luminus_rules_layout`, `layout.rs`; `cells.rs`),
    // and `Frozen`, which the search for tokens thaws (`luminus_checker_tokens`, `frozen.rs`).
    Frozen = "Frozen": "function (T: Type = _, at: Pointer(T), content: Content(T)) -> ghost Type",
    Thread = "Thread"
        known(Known::Former { table: Some(Table::Address), memory: None, cells: None }),
    // `spawn` and `join` of `threads.lus`, which the backend lowers over
    // `pthread_create` and `pthread_join` (`lower/threads.rs`).
    Spawn = "spawn": "function (S: Type = _, R: _ = _, state: S, plain: _ = _, done: _ = _, effects: _ = _, level: _, parent: _ = _, given: _ = .Nil, kept: _ = _, obligations: _ = _, run: _) -> _"
        row(Row::Spawn),
    Join = "join": "function (R: Type = _, thread: _, done: _ = _, effects: _ = _, me: _ = _, owed: _ = _, obligations: _ = _, below: _ = _) -> _"
        row(Row::Join),
    // `read` and `write` of `device.lus`, a volatile load and a volatile
    // store (`lower/memory.rs`).
    DeviceRead = "device_read": "function (T: free Type = _, at: _, part: _ = _, device: _ = _, plain: _ = _) -> _"
        row(Row::DeviceRead),
    DeviceWrite = "device_write": "function (T: free Type = _, at: _, part: _ = _, device: _ = _, value: _) -> _"
        row(Row::DeviceWrite),
    Array = "Array"
        known(list = List, content = Content => Known::Former { table: Some(Table::Array), memory: None, cells: Some([list, content]) }),
    Shell = "Shell" known(Known::Former { table: None, memory: Some(Memory::Shell), cells: None }),
    NamedPiece = "Piece": "ghost Type" { 0: "function (T: tracked Type = _, token: ghost T) -> Piece" }
        constructors(one),
    Option = "Option": "ghost function (T: Type) -> Type" { 0: "function (T: Type) -> Option(T)" }
        constructors(enumerations::OptionForm::NAMES),
    // What `main` is (`language/library.md`, `main`).
    Effects = "Effects": "function (done: List(Event)) -> tracked Type" known(Known::Effects),
    Event = "Event": "ghost Type" known(Known::Event),
    Exited = "Exited": "tracked Type" known(Known::Exited),
    // The declared functions of `main`'s effects that are instructions of
    // the backend's table and call the C functions of their names
    // (`language/compilation.md`, Declared functions).
    Puts = "puts": "function (done: List(Event) = _, effects: Effects(done) = _, text: Pointer(Text), bytes: ghost Text = _, part: Part = _, read: Access(text, bytes, part = part) = _) -> _"
        row(Row::Puts),
    Exit = "exit": "function (done: List(Event) = _, effects: Effects(done) = _, status: FixedInteger(.Unsigned, .Bits64)) -> Exited"
        row(Row::Exit),
    Result = "Result": "ghost function (T: Type, E: Type) -> Type"
        known(Known::Result)
        constructors(enumerations::ResultSide::NAMES),
    Access = "Access"
        known(Known::Former { table: None, memory: Some(Memory::Access), cells: None }),
    // The traits of the moves of a token (`language/tokens.md`, The
    // moves), whose instances the search writes its moves through.
    Fractional = "Fractional": "ghost function (Token: function (part: Part) -> tracked Type) -> free Type" { 0: "function (Token: function (part: Part) -> tracked Type, split: tracked function (p: Part, q: Part, whole: Token(part_sum(p, q))) -> (left: Token(p), right: Token(q)), join: tracked function (p: Part, q: Part, left: Token(p), right: Token(q)) -> (whole: Token(part_sum(p, q)))) -> Fractional(Token)" }
        known(Known::Fractional),
    Freezable = "Freezable": "ghost function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type, Fact: function (T: Type, at: Pointer(T), content: Content(T)) -> ghost Type) -> free Type" { 0: "function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type, Fact: function (T: Type, at: Pointer(T), content: Content(T)) -> ghost Type, freeze: tracked function (T: Type = _, at: Pointer(T), content: ghost Content(T) = _, part: Part = _, token: Token(T, at, content, part) = _) -> Fact(T, at, content), thaw: tracked function (T: Type, at: Pointer(T), content: ghost Content(T), splits: Splits(T) = _, fact: Fact(T, at, content)) -> (part: Part, token: Token(T, at, content, part))) -> Freezable(Token, Fact)" },
    Divisible = "Divisible": "ghost function (Token: function (T: Type, at: Pointer(T), part: Part) -> tracked Type) -> ghost Type" { 0: "function (Token: function (T: Type, at: Pointer(T), part: Part) -> tracked Type) -> Divisible(Token)" }
        known(Known::Divisible),
    Shelled = "Shelled": "ghost function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type) -> ghost Type" { 0: "function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type) -> Shelled(Token)" }
        known(Known::Shelled),
    Forgettable = "Forgettable": "ghost function (Token: function (T: free Type, at: Pointer(T), content: Content(T)) -> tracked Type) -> free Type" { 0: "function (Token: function (T: free Type, at: Pointer(T), content: Content(T)) -> tracked Type, forget: tracked function (T: free Type, at: Pointer(T), content: ghost Content(T), token: Token(T, at, content)) -> (token: Token(T, at, .Uninitialized))) -> Forgettable(Token)" },
    Sliceable = "Sliceable": "ghost function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type) -> free Type" { 0: "function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type, cut: tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), cells: ghost Array(T, n), part: Part, k: Natural, within: k <= n = _, access: Token(Array(T, n), at, cells, part)) -> (left: Token(Array(T, k), at_offset(at, 0, count = k), take(k, cells), part), right: Token(Array(T, truncated_difference(n, k)), at_offset(at, k, count = truncated_difference(n, k)), drop(k, cells), part)), mend: tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), cells: ghost Array(T, n), part: Part, k: Natural, within: k <= n = _, left: Token(Array(T, k), at_offset(at, 0, count = k), take(k, cells), part), right: Token(Array(T, truncated_difference(n, k)), at_offset(at, k, count = truncated_difference(n, k)), drop(k, cells), part)) -> (access: Token(Array(T, n), at, cells, part)), as_cell: tracked function (T: linear Type, at: Pointer(Array(T, 1)), cells: ghost Array(T, 1), part: Part, access: Token(Array(T, 1), at, cells, part)) -> (cell: Token(T, at_cell(at, 0), content_at(cells, 0), part)), as_array: tracked function (T: linear Type, at: Pointer(Array(T, 1)), cells: ghost Array(T, 1), part: Part, cell: Token(T, at_cell(at, 0), content_at(cells, 0), part)) -> (access: Token(Array(T, 1), at, cells, part)), spread: tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), access: Token(Array(T, n), at, .Uninitialized, 1)) -> (access: Token(Array(T, n), at, [.Uninitialized; n], 1)), gather: tracked function (T: linear Type, n: Natural, at: Pointer(Array(T, n)), access: Token(Array(T, n), at, [.Uninitialized; n], 1)) -> (access: Token(Array(T, n), at, .Uninitialized, 1))) -> Sliceable(Token)" },
    Reinterpretable = "Reinterpretable": "ghost function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type) -> free Type" { 0: "function (Token: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type, as_bytes: tracked function (T: Type = _, at: Pointer(T), content: Content(T) = _, access: Token(T, at, content, 1) = _) -> _, as_full_bytes: tracked function (T: Type = _, at: Pointer(T), item: ghost T = _, part: Part, filled: Filled(item) = _, access: Token(T, at, .Initialized(item), part)) -> _, as_value: tracked function (T: Type, raw: Pointer(Array(Byte, size_of(layout(T)))), bytes: ghost Array(Byte, size_of(layout(T))) = _, part: Part = _, valid: Valid(T, bytes) = _, kept: Kept(T, bytes, part) = _, aligned: _ = _, access: Token(Array(Byte, size_of(layout(T))), raw, bytes, part)) -> _, as_uninitialized: tracked function (T: Type = _, raw: Pointer(Array(Byte, size_of(layout(T)))), whole: whole(layout(T)) == .Yes = _, aligned: _ = _, access: Token(Array(Byte, size_of(layout(T))), raw, [.Uninitialized; size_of(layout(T))], 1) = _) -> _) -> Reinterpretable(Token)" },
    EqualContentsGiveEqualArrays = "equal_contents_give_equal_arrays": "function (T: linear Type = _, n: Natural = _, a: ghost Array(T, n) = _, b: ghost Array(T, n) = _, same: Equal(T = List(Content(T)), a, b)) -> a == b",
    // The token of an invariant that is open, the instructions of the
    // target an atomic region admits, and the resolution of a prophecy it
    // admits (`luminus_rules_use_count`, `replay/region.rs`).
    Opened = "Opened": "function (name: _, kind: Kind, thread: ThreadId, bound: Bound) -> tracked Type"
        known(Known::Opened),
    MemoryOrder = "MemoryOrder" constructors(enumerations::MemoryOrder::NAMES),
    UpdateOperation = "ReadModifyWrite" constructors(enumerations::UpdateOperation::NAMES),
    Fence = "fence" known(Known::Instruction(Instruction::Atomic)) row(Row::Fence),
    Load = "load" known(Known::Instruction(Instruction::Atomic)) row(Row::AtomicLoad),
    Store = "store" known(Known::Instruction(Instruction::Atomic)) row(Row::AtomicStore),
    CompareExchange = "compare_exchange" known(Known::Instruction(Instruction::Atomic))
        row(Row::AtomicCompareExchange),
    ReadModifyWrite = "read_modify_write" known(Known::Instruction(Instruction::Atomic))
        row(Row::AtomicUpdate),
    RiseLoad = "rise_load" known(Known::Instruction(Instruction::Atomic)),
    RiseStore = "rise_store" known(Known::Instruction(Instruction::Atomic)),
    SequentialLoad = "sequential_load" known(Known::Instruction(Instruction::Sequential { at: 0 }))
        row(Row::SequentialLoad),
    SequentialStore = "sequential_store"
        known(Known::Instruction(Instruction::Sequential { at: 0 }))
        row(Row::SequentialStore),
    SequentialCompareExchange = "sequential_compare_exchange"
        known(Known::Instruction(Instruction::Sequential { at: 0 }))
        row(Row::SequentialCompareExchange),
    SequentialReadModifyWrite = "sequential_read_modify_write"
        known(Known::Instruction(Instruction::Sequential { at: 0 }))
        row(Row::SequentialUpdate),
    Resolve = "resolve" known(Known::Instruction(Instruction::Resolution))
        row(Row::Resolve),
    // A turn that waits (`language/concurrency.md`, A turn that waits): the
    // signals a loop names, the observation a region admits after its
    // instruction, its token, and the wait the checker gives where a call
    // of a loop waits (`luminus_rules`, `join.rs`).
    WaitsOn = "WaitsOn": "function (signals: List(Signal)) -> proposition Type",
    Observe = "observe" known(Known::Instruction(Instruction::Observation)),
    Observed = "Observed": "function (signal: Signal) -> tracked Type",
    Waited = "waited" known(obligations = Obligations => Known::Waited { obligations }),
    // A server loop (`language/values.md`, How it ends, 4): the events that
    // are progress, the progress of a turn, a hole the checker decides, and
    // the `Effects` the checker gives where a call of a loop progressed
    // (`luminus_rules`, `join.rs`).
    Observable = "Observable": "function (event: Event) -> proposition Type",
    Progress = "Progress": "function (did: List(Event)) -> proposition Type",
    Progressed = "progressed": "tracked function (done: List(Event), did: List(Event), now: List(Event) = _, grown: now == append(did, done) = _, effects: Effects(now) = _, progress: Progress(did) = _) -> Effects(now)"
        known(Known::Progressed),
    // The formers of the backend's table, which `layout` reads
    // (`language/compilation.md`, Layout), and `layout` itself.
    Pointer = "Pointer"
        known(Known::Former { table: Some(Table::Address), memory: Some(Memory::Pointer), cells: None }),
    Byte = "Byte" known(Known::Former { table: Some(Table::Byte), memory: None, cells: None }),
    Unaligned = "Unaligned"
        known(Known::Former { table: Some(Table::Unaligned), memory: None, cells: None }),
    Pack = "pack" known(unaligned = Unaligned => Known::Packing { packs: true, unaligned })
        row(Row::SameBits),
    Unpack = "unpack" known(unaligned = Unaligned => Known::Packing { packs: false, unaligned })
        row(Row::SameBits),
    Float = "Float": "function (precision: Precision) -> free Type"
        known(Known::Former { table: Some(Table::Float), memory: None, cells: None }),
    Precision = "Precision" constructors(enumerations::Precision::NAMES),
    LayoutOf = "layout": "function (T: Type) -> Layout" known(Known::Layout),
    Layout = "Layout": "ghost Type" { 0: "function (kind: Scalar, size: Natural, align: Natural) -> Layout" }
        constructors(LayoutNode::<Value>::NAMES),
    Scalar = "Scalar": "ghost Type" { 0: "function (signed: Bool) -> Scalar" }
        constructors(ScalarKind::<Value>::NAMES),
    // A read and a write of a cell (`language/memory.md`).
    Allocate = "allocate" known(Known::Allocates) row(Row::Allocate),
    // The heap of C (`language/compilation.md`, Declared functions):
    // `malloc`, `realloc`, `free` and `memmove`.
    AllocateArray = "allocate_array": "function (T: linear Type, instance: _ = _, state: _ = _, count: FixedInteger(.Unsigned, .Bits64), fits: _ = _) -> (state: _, made: _)"
        row(Row::AllocateArray),
    ResizeArray = "resize_array": "function (T: linear Type = _, n: Natural = _, instance: _ = _, state: _ = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n), count: FixedInteger(.Unsigned, .Bits64), spare: _, access: _ = _, allocation: _ = _, fits: _ = _) -> (state: _, made: _)"
        row(Row::ResizeArray),
    Deallocate = "deallocate": "function (T: linear Type = _, instance: _ = _, state: _ = _, at: Pointer(T), access: _ = _, allocation: _ = _) -> (state)"
        row(Row::Deallocate),
    DeallocateArray = "deallocate_array": "function (T: linear Type = _, n: Natural = _, instance: _ = _, state: _ = _, at: Pointer(Array(T, n)), access: _ = _, allocation: _ = _) -> (state)"
        row(Row::DeallocateArray),
    DeallocateLibc = "deallocate_libc": "function (T: linear Type = _, at: Pointer(T), access: _ = _, allocation: _ = _)"
        row(Row::DeallocateLibc),
    MoveArray = "move_array": "function (T: linear Type = _, n: Natural = _, count: FixedInteger(.Unsigned, .Bits64), same: _ = _, cells: ghost Array(T, n) = _, source: Pointer(Array(T, n)), target: Pointer(Array(T, n)), from: _ = _, to: _ = _) -> (from: _, to: _)"
        row(Row::MoveArray),
    CopyBytes = "copy_bytes": "function (n: Natural = _, count: FixedInteger(.Unsigned, .Bits64), same: _ = _, cells: ghost Array(Byte, n) = _, old: ghost Array(Byte, n) = _, part: _ = _, source: Pointer(Array(Byte, n)), target: Pointer(Array(Byte, n)), from: _ = _, to: _ = _) -> (from: _, to: _)"
        row(Row::CopyBytes),
    FreezeBytes = "freeze_bytes": "function (n: Natural = _, count: FixedInteger(.Unsigned, .Bits64), same: _ = _, cells: ghost Array(Byte, n) = _, at: Pointer(Array(Byte, n)), access: _ = _) -> (values: _, undefined: ghost function (i: Natural) -> FixedInteger(.Unsigned, .Bits8), same: _, long: _, access: _)"
        row(Row::FreezeBytes),
    Read = "read": "function (T: free Type = _, at: Pointer(T), content: Content(T) = _, part: Part = _, full: Full(content) = _, access: Access(at, content, part = part) = _) -> (got: T, same: .Initialized(got) == content, access: Access(at, content, part = part))"
        row(Row::Read),
    MoveOut = "move_out": "function (T: linear Type = _, at: Pointer(T), content: Content(T) = _, full: Full(content) = _, access: Access(at, content) = _) -> (got: T, same: .Initialized(got) == content, access: Access(at, .Uninitialized))"
        row(Row::MoveOut),
    Write = "write": "function (T: linear Type = _, at: Pointer(T), access: Access(at, .Uninitialized) = _, value: T) -> (access: Access(at, value))"
        row(Row::Write),
    // The number of an address, and `==` and `!=` on two.
    AddressOf = "address": "function (T: Type = _, at: Pointer(T)) -> FixedInteger(.Unsigned, .Bits64)"
        row(Row::NumberOfAddress),
    Expose = "expose": "function (T: Type = _, at: Pointer(T), content: _ = _, part: _ = _, sized: _ = _, access: _ = _) -> (number: FixedInteger(.Unsigned, .Bits64), same: _, exposed: _, access: _)"
        row(Row::Expose),
    FromExposed = "from_exposed": "function (T: Type = _, a: FixedInteger(.Unsigned, .Bits64), at: ghost Pointer(T), content: _ = _, part: _ = _, exposed: _ = _, same: _ = _, access: _ = _) -> (back: Pointer(T), is: _, access: _)"
        row(Row::FromExposed),
    DecideAddressEqual = "decide_address_equal": "function (T: Type, a: Pointer(T), b: Pointer(T)) -> Decision(address(at = a) == address(at = b))"
        row(Row::DecideAddressEqual),
    DecideAddressNotEqual = "decide_address_not_equal": "function (T: Type, a: Pointer(T), b: Pointer(T)) -> Decision(address(at = a) != address(at = b))"
        row(Row::DecideAddressNotEqual),
    // What the checker knows of the tokens it holds (`luminus_checker_theories`, `token_facts.rs`),
    // each a look at the tokens it takes (`luminus_rules`, `looks.rs`).
    TokenBounded = "bounded": "tracked function (T: Type, at: Pointer(T), content: ghost Content(T), part: Part, sized: _, access: Access(at, content, part = part)) -> (access, fact: _)",
    TokensApart = "apart": "tracked function (T: Type = _, a: Pointer(T), b: Pointer(T), x: ghost Content(T) = _, y: ghost Content(T) = _, p: Part = _, q: Part = _, above: _ = _, sized: _ = _, left: Access(a, x, part = p), right: Access(b, y, part = q)) -> (left, right, fact: Not(Equal(a, b)))",
    TokensAgree = "agree": "tracked function (T: Type = _, at: Pointer(T), x: ghost Content(T) = _, y: ghost Content(T) = _, p: Part = _, q: Part = _, sized: _ = _, left: Access(at, x, part = p), right: Access(at, y, part = q)) -> (left, right, fact: Equal(x, y))",
    BelowFrozen = "below_frozen": "tracked function (T: Type, at: Pointer(T), x: Content(T), y: Content(T), part: Part, sized: _, access: Access(at, x, part = part), frozen: Frozen(at, y)) -> (access, fact: _, same: Equal(x, y))",
    Placed = "placed": "tracked function (T: Type = _, at: Pointer(T), content: ghost Content(T) = _, part: Part = _, access: Access(at, content, part = part) = _) -> (access, aligned: _, not_null: _, inside: _)",
    // A view of a type into a number system, and the facts the checker
    // makes through one (`luminus_checker_asking`, `views.rs`).
    View = "View": "ghost function (T: Type, N: Type) -> ghost Type" known(Known::View),
    ViewEqual = "equal_have_equal_numbers": "function (T: Type = _, N: Type = _, view: View(T, N), a: T, b: T, same: a == b) -> view.number(a) == view.number(b)",
    ViewDiffer = "differing_have_differing_numbers": "function (T: Type = _, N: Type = _, view: View(T, N), a: T, b: T, differ: a != b) -> view.number(a) != view.number(b)",
    ViewNotDiffer = "not_differing_have_numbers_not_differing": "function (T: Type = _, N: Type = _, view: View(T, N), a: T, b: T, same: Not(a != b)) -> Not(view.number(a) != view.number(b))",
    ViewInRange = "number_in_range": "function (T: Type = _, N: Type = _, view: View(T, N), x: T) -> view.Range(view.number(x))",
    ViewInjective = "equal_numbers_give_equal_values": "function (T: Type = _, N: Type = _, view: View(T, N), a: T, b: T, same: view.number(a) == view.number(b)) -> a == b",
    // The lemmas a proof of decided equality is written with.
    Symmetry = "symmetry": "function (T: Type = _, a: T = _, b: T = _, equal: a == b) -> b == a",
    Transitivity = "transitivity": "function (T: Type = _, a: T = _, b: T = _, c: T = _, ab: a == b, bc: b == c) -> a == c",
    Congruence = "congruence": "function (A: Type = _, B: Type = _, f: ghost function (x: A) -> B, a: A = _, b: A = _, equal: a == b) -> f(a) == f(b)",
    CongruenceWith = "congruence_with": "function (H: Type = _, A: function (held: H) -> Type, B: function (held: H) -> Type, f: ghost function (held: H, x: A(held)) -> B(held), held: ghost H, a: A(held) = _, b: A(held) = _, equal: a == b) -> f(held, a) == f(held, b)",
    // What the checker writes for a form of the language.
    Not = "Not": "function (P: Type) -> proposition Type",
    Decision = "Decision": "ghost function (P: ghost Type) -> free Type"
        constructors(enumerations::DecisionForm::NAMES),
    // What a cell holds, and its full form (`language/memory.md`).
    Content = "Content" known(Known::Content) constructors(enumerations::ContentForm::NAMES),
    ArrayLength = "array_length" known(Known::ArrayLength),
    // The cell of a local with an address (`language/memory.md`).
    Frame = "Frame" known(Known::Frame),
    FrameCell = "cell": "function (T: linear Type) -> (at: Pointer(T), access: Access(at, .Uninitialized), mark: Frame(at))"
        row(Row::Cell),
    // An array in the frame whose length is known when the program runs
    // (`language/library.md`, The stack): the cell of a local with an
    // address of an array, made empty, whose element type is chosen where
    // the program is compiled.
    Alloca = "alloca": "function (T: linear Type, count: FixedInteger(.Unsigned, .Bits64)) -> (at: Pointer(Array(T, natural(count))), access: Access(at, .Uninitialized), mark: Frame(at))"
        row(Row::Alloca),
    Held = "held" known(Known::Held),
    EndCell = "end_cell" known(Known::EndCell),
    Text = "Text": "free Type",
    TextOf = "text_of": "ghost function (bytes: List(FixedInteger(.Unsigned, .Bits8))) -> Text",
    TextAddress = "text_address" known(Known::StaticAddress)
        row(Row::TextAddress),
    TextFrozen = "text_frozen": "function (bytes: constant List(FixedInteger(.Unsigned, .Bits8))) -> Frozen(text_address(bytes), text_of(bytes))",
    ConstantAddress = "constant_address" known(Known::StaticAddress)
        row(Row::ConstantAddress),
    ConstantFrozen = "constant_frozen": "function (T: Type = _, value: constant T) -> Frozen(constant_address(value), value)",
    ReadAt = "read_at": "function (T: free Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n) = _, part: Part = _, i: FixedInteger(.Unsigned, .Bits64), inside: i < n = _, full: Full(content_at(cells, i)) = _, access: Access(at, cells, part = part)) -> (got: T, same: .Initialized(got) == content_at(cells, i), access: Access(at, cells, part = part))"
        row(Row::ReadAt),
    MoveOutAt = "move_out_at": "function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n) = _, i: FixedInteger(.Unsigned, .Bits64), inside: i < n, full: Full(content_at(cells, i)), access: Access(at, cells)) -> (got: T, same: .Initialized(got) == content_at(cells, i), access: Access(at, update(cells, i, .Uninitialized)))"
        row(Row::MoveOutAt),
    WriteAt = "write_at": "function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n) = _, i: FixedInteger(.Unsigned, .Bits64), inside: i < n = _, empty: content_at(cells, i) == .Uninitialized = _, access: Access(at, cells) = _, value: T) -> (access: Access(at, update(cells, i, value)))"
        row(Row::WriteAt),
    IndexOf = "index": "function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: FixedInteger(.Unsigned, .Bits64), inside: i < n = _) -> (cell: Pointer(T), same: Equal(cell, at_cell(at, i)))"
        row(Row::Index),
    AtCell = "at_cell": "ghost function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: Natural) -> Pointer(T)",
    AtOffset = "at_offset" known(Known::AtOffset),
    Outer = "outer" known(Known::Outer) row(Row::Outer),
    SizeWord = "size_word": "function (T: Type) -> (n: FixedInteger(.Unsigned, .Bits64), same: _)" row(Row::SizeWord),
    AlignWord = "align_word": "function (T: Type) -> (n: FixedInteger(.Unsigned, .Bits64), same: _)" row(Row::AlignWord),
    Retype = "retype" known(Known::Retype) row(Row::Retype),
    WithAddress = "with_address" known(Known::WithAddress) row(Row::WithAddress),
    Slice = "slice": "function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), from: FixedInteger(.Unsigned, .Bits64), count: FixedInteger(.Unsigned, .Bits64), fits: _ = _) -> (piece: _, same: _)"
        row(Row::Slice),
    Full = "Full": "ghost function (T: Type = _, content: Content(T)) -> ghost Type",
    // A content shown full opened to `.Initialized` of its value, which
    // the cut of an access by field asks (`language/tokens.md`, Cutting
    // and mending).
    FullContentIsInitialized = "full_content_is_initialized_filled_value": "function (T: Type = _, content: Content(T) = _, full: Full(content)) -> (value: ghost T = _, filled: Filled(value), same: content == .Initialized(value))",
    Filled = "Filled": "function (T: Type = _, value: T) -> ghost Type",
    DecideNot = "decide_not": "function (P: ghost Type, decided: Decision(P), objective: Objective(P)) -> Decision(Not(P))",
    Accessible = "Accessible": "ghost function (T: Type = _, less: function (small: T, big: T) -> ghost Type, x: T) -> ghost Type",
    EveryNaturalIsAccessible = "every_natural_is_accessible": "function (n: Natural = _) -> Accessible(Less, n)",
    NaturalFirstPairsAreAccessible = "natural_first_pairs_are_accessible": "function (B: Type = _, less_b: function (small: B, big: B) -> ghost Type = _, all_b: function (b: B = _) -> Accessible(less_b, b), objective_b: Objective(B)) -> function (pair: (first: Natural, second: B) = _) -> Accessible(function (small, big) { Lexicographic(Less, less_b, small, big) }, pair)",
    Length = "length": "function (T: Type = _, items: List(T)) -> Natural"
        known(list = List, natural = Natural => Known::ListFunction { function: ListFunction::Length, list, natural }),
    // The lists of the cells of an array (`language/proofs.md`,
    // Contents).
    Append = "append": "function (T: Type = _, left: List(T), right: List(T)) -> List(T)",
    Take = "take": "function (T: Type = _, count: Natural, items: List(T)) -> List(T)"
        known(list = List, natural = Natural => Known::ListFunction { function: ListFunction::Take, list, natural }),
    Drop = "drop": "function (T: Type = _, count: Natural, items: List(T)) -> List(T)"
        known(list = List, natural = Natural => Known::ListFunction { function: ListFunction::Drop, list, natural }),
    Update = "update": "function (T: Type = _, c: List(Content(T)), i: Natural, value: Content(T)) -> List(Content(T))",
    Contents = "contents": "function (T: Type = _, items: List(T)) -> List(Content(T))",
    ContentAt = "content_at": "function (T: Type = _, c: List(Content(T)), i: Natural) -> Content(T)",
    // What `Full` and `Filled` are shown by (`language/proofs.md`, `Filled`).
    FilledCells = "FilledCells": "function (T: Type = _, cells: List(Content(T))) -> ghost Type",
    Solid = "Solid": "function (T: Type) -> ghost Type",
    ValueWithoutArrayIsFilled = "value_without_array_is_filled": "ghost function (T: Type = _, value: T, none: _) -> Filled(value)",
    PrependKeepsCellsFilled = "prepend_keeps_cells_filled": "function (T: Type = _, value: T, rest: List(Content(T)), here: Filled(value), others: FilledCells(rest)) -> FilledCells(.Prepend(.Initialized(value), rest))",
    Lexicographic = "Lexicographic": "ghost function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B)) -> ghost Type" { 0: "function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B), smaller: less_a(small.first, big.first)) -> Lexicographic(less_a, less_b, small, big)", 1: "function (A: Type = _, B: Type = _, less_a: function (small: A, big: A) -> ghost Type, less_b: function (small: B, big: B) -> ghost Type, small: (first: A, second: B), big: (first: A, second: B), same: small.first == big.first, smaller: less_b(small.second, big.second)) -> Lexicographic(less_a, less_b, small, big)" },
    Replicate = "replicate": "function (T: Type = _, count: Natural, item: T) -> List(T)"
        known(list = List, natural = Natural => Known::ListFunction { function: ListFunction::Replicate, list, natural }),
    // The operations at each number (`luminus_checker`, `operation.rs`).
    NaturalDifference = "natural_difference": "function (a: Natural, b: Natural, fits: NaturalLessOrEqual(b, a)) -> Natural"
        known(of = Natural => Known::Operation { operation: Operation::Difference, of }),
    NaturalQuotient = "natural_quotient": "function (a: Natural, b: Natural, nonzero: b != 0) -> Natural",
    NaturalRemainder = "natural_remainder": "function (a: Natural, b: Natural, nonzero: b != 0) -> Natural",
    NaturalLess = "NaturalLess": "function (m: Natural, n: Natural) -> proposition Type",
    IntegerSum = "integer_sum"
        known(of = Integer => Known::Operation { operation: Operation::Sum, of }),
    IntegerNegation = "integer_negation"
        known(of = Integer => Known::Operation { operation: Operation::Negation, of }),
    IntegerDifference = "integer_difference": "function (x: Integer, y: Integer) -> Integer",
    IntegerProduct = "integer_product"
        known(of = Integer, sum = IntegerSum => Known::Operation { operation: Operation::Product { sum }, of }),
    IntegerQuotient = "integer_quotient": "function (x: Integer, y: Integer, nonzero: y != 0) -> Integer",
    IntegerRemainder = "integer_remainder": "function (x: Integer, y: Integer, nonzero: y != 0) -> Integer",
    IntegerLess = "IntegerLess": "function (x: Integer, y: Integer) -> proposition Type",
    IntegerLessOrEqual = "IntegerLessOrEqual"
        known(of = Integer, unit = Unit, empty = Empty => Known::Operation { operation: Operation::LessOrEqual { unit, empty }, of }),
    Absurd = "absurd": "function (T: Type = _, e: Empty = _) -> T",
    Convert = "convert": "function (from_sign: constant Sign = _, from_width: constant Width = _, sign: constant Sign = _, width: constant Width = _, x: FixedInteger(from_sign, from_width), fits: _, under: _) -> (to: FixedInteger(sign, width), same: _)"
        row(Row::Convert),
    FixedIntegerSum = "fixed_integer_sum": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), fits: _, under: _) -> (sum: FixedInteger(sign, width), same: _)"
        row(Row::Sum),
    FixedIntegerDifference = "fixed_integer_difference": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), fits: _, under: _) -> (difference: FixedInteger(sign, width), same: _)"
        row(Row::Difference),
    FixedIntegerProduct = "fixed_integer_product": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), fits: _, under: _) -> (product: FixedInteger(sign, width), same: _)"
        row(Row::Product),
    FixedIntegerQuotient = "fixed_integer_quotient": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), not_zero: _, divides: _) -> (quotient: FixedInteger(sign, width), same: _)"
        row(Row::Quotient),
    FixedIntegerRemainder = "fixed_integer_remainder": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), not_zero: _, divides: _) -> (remainder: FixedInteger(sign, width), same: _)"
        row(Row::Remainder),
    FixedIntegerMinimum = "fixed_integer_minimum": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (minimum: FixedInteger(sign, width), same: _)"
        row(Row::Minimum),
    FixedIntegerMaximum = "fixed_integer_maximum": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (maximum: FixedInteger(sign, width), same: _)"
        row(Row::Maximum),
    FixedIntegerAnd = "fixed_integer_and": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::And),
    FixedIntegerOr = "fixed_integer_or": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::Or),
    FixedIntegerXor = "fixed_integer_xor": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::Xor),
    FixedIntegerShiftLeft = "fixed_integer_shift_left": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), counts: _ = _, shifts: _ = _) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::ShiftLeft),
    FixedIntegerShiftRight = "fixed_integer_shift_right": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width), counts: _ = _, shifts: _ = _) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::ShiftRight),
    WrappingSum = "wrapping_sum": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (sum: FixedInteger(sign, width), same: _)"
        row(Row::WrappingSum),
    WrappingDifference = "wrapping_difference": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (difference: FixedInteger(sign, width), same: _)"
        row(Row::WrappingDifference),
    WrappingProduct = "wrapping_product": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (product: FixedInteger(sign, width), same: _)"
        row(Row::WrappingProduct),
    FixedIntegerNot = "fixed_integer_not": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::Not),
    CountOnes = "count_ones": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width)) -> (count: FixedInteger(sign, width), same: _)"
        row(Row::CountOnes),
    CountLeadingZeros = "count_leading_zeros": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width)) -> (count: FixedInteger(sign, width), same: _)"
        row(Row::CountLeadingZeros),
    CountTrailingZeros = "count_trailing_zeros": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width)) -> (count: FixedInteger(sign, width), same: _)"
        row(Row::CountTrailingZeros),
    SwapBytes = "swap_bytes": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::SwapBytes),
    ReverseBits = "reverse_bits": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::ReverseBits),
    RotateLeft = "rotate_left": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::RotateLeft),
    RotateRight = "rotate_right": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::RotateRight),
    WideProduct = "wide_product": "function (width: constant Width = _, a: FixedInteger(.Unsigned, width), b: FixedInteger(.Unsigned, width)) -> (low: FixedInteger(.Unsigned, width), high: FixedInteger(.Unsigned, width), same: _)"
        row(Row::WideProduct),
    SumWithCarry = "sum_with_carry": "function (width: constant Width = _, a: FixedInteger(.Unsigned, width), b: FixedInteger(.Unsigned, width), carry: FixedInteger(.Unsigned, width), bit: _ = _) -> (sum: FixedInteger(.Unsigned, width), carry_out: FixedInteger(.Unsigned, width), same: _)"
        row(Row::SumWithCarry),
    DifferenceWithBorrow = "difference_with_borrow": "function (width: constant Width = _, a: FixedInteger(.Unsigned, width), b: FixedInteger(.Unsigned, width), borrow: FixedInteger(.Unsigned, width), bit: _ = _) -> (difference: FixedInteger(.Unsigned, width), borrow_out: FixedInteger(.Unsigned, width), same: _)"
        row(Row::DifferenceWithBorrow),
    CheckedSum = "checked_sum": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Result((sum: FixedInteger(sign, width), same: _), _)"
        row(Row::CheckedSum),
    CheckedDifference = "checked_difference": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Result((difference: FixedInteger(sign, width), same: _), _)"
        row(Row::CheckedDifference),
    CheckedProduct = "checked_product": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Result((product: FixedInteger(sign, width), same: _), _)"
        row(Row::CheckedProduct),
    CheckedQuotient = "checked_quotient": "function (sign: constant Sign = _, width: constant Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Result((quotient: FixedInteger(sign, width), same: _), _)"
        row(Row::CheckedQuotient),
    CheckedRemainder = "checked_remainder": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Result((remainder: FixedInteger(sign, width), same: _), _)"
        row(Row::CheckedRemainder),
    CheckedShiftLeft = "checked_shift_left": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Result((result: FixedInteger(sign, width), same: _), _)"
        row(Row::CheckedShiftLeft),
    CheckedShiftRight = "checked_shift_right": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Result((result: FixedInteger(sign, width), same: _), _)"
        row(Row::CheckedShiftRight),
    CheckedConvert = "checked_convert": "function (from_sign: constant Sign = _, from_width: constant Width = _, sign: constant Sign, width: constant Width, x: FixedInteger(from_sign, from_width)) -> Result((to: FixedInteger(sign, width), same: _), _)"
        row(Row::CheckedConvert),
    WrappingConvert = "wrapping_convert": "function (from_sign: constant Sign = _, from_width: constant Width = _, sign: constant Sign, width: constant Width, x: FixedInteger(from_sign, from_width)) -> (to: FixedInteger(sign, width), same: _)"
        row(Row::WrappingConvert),
    FixedIntegerLess = "FixedIntegerLess": "function (sign: Sign = _, width: Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> proposition Type",
    FixedIntegerLessOrEqual = "FixedIntegerLessOrEqual": "function (sign: Sign = _, width: Width = _, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> proposition Type",
    PartFraction = "part_fraction"
        known(of = Part, top = PartTop, bottom = PartBottom => Known::Fraction { of, top, bottom, signed: false })
        operator("/"),
    PartQuotient = "part_quotient"
        known(of = PartFraction => Known::Operation { operation: Operation::Quotient, of }),
    PartInverse = "part_inverse"
        known(of = PartFraction => Known::Operation { operation: Operation::Inverse, of }),
    PartSum = "part_sum"
        known(of = PartFraction => Known::Operation { operation: Operation::Sum, of }),
    PartProduct = "part_product"
        known(of = PartFraction, sum = PartSum => Known::Operation { operation: Operation::Product { sum }, of }),
    PartLess = "PartLess"
        known(of = PartFraction => Known::Operation { operation: Operation::Less, of }),
    PartLessOrEqual = "PartLessOrEqual"
        known(of = PartFraction, unit = Unit, empty = Empty => Known::Operation { operation: Operation::LessOrEqual { unit, empty }, of }),
    // What decided arithmetic reads of a part and of a rational
    // (`luminus_rules_conversion`, `fractions.rs`).
    PartTop = "part_top": "function (p: Part) -> Natural",
    PartBottom = "part_bottom": "function (p: Part) -> Natural",
    PartHalf = "part_half"
        known(of = PartFraction => Known::Operation { operation: Operation::Half, of }),
    PartRest = "part_rest"
        known(of = PartFraction => Known::Operation { operation: Operation::Difference, of }),
    PartTopIsPositive = "part_top_is_positive"
        known(of = PartFraction => Known::FractionLaw { law: FractionLaw::TopPositive, of }),
    PartBottomIsPositive = "part_bottom_is_positive"
        known(of = PartFraction => Known::FractionLaw { law: FractionLaw::BottomPositive, of }),
    PartFractionKeepsRatio = "part_fraction_keeps_ratio"
        known(of = PartFraction => Known::FractionLaw { law: FractionLaw::KeepsRatio { above: true }, of }),
    PartsOfEqualCrossProductsAreEqual = "parts_of_equal_cross_products_are_equal"
        known(of = PartFraction => Known::FractionLaw { law: FractionLaw::OneSpelling, of }),
    RationalTop = "rational_top": "function (x: Rational) -> Integer",
    RationalBottom = "rational_bottom": "function (x: Rational) -> Natural",
    RationalFraction = "rational_fraction"
        known(of = Rational, top = RationalTop, bottom = RationalBottom => Known::Fraction { of, top, bottom, signed: true })
        operator("/"),
    RationalSum = "rational_sum"
        known(of = RationalFraction => Known::Operation { operation: Operation::Sum, of }),
    RationalProduct = "rational_product"
        known(of = RationalFraction, sum = RationalSum => Known::Operation { operation: Operation::Product { sum }, of }),
    RationalNegation = "rational_negation"
        known(of = RationalFraction => Known::Operation { operation: Operation::Negation, of }),
    RationalDivided = "rational_divided"
        known(of = RationalFraction => Known::Operation { operation: Operation::Quotient, of }),
    RationalInverse = "rational_inverse"
        known(of = RationalFraction => Known::Operation { operation: Operation::Inverse, of }),
    RationalDifference = "rational_difference"
        known(of = RationalFraction => Known::Operation { operation: Operation::Difference, of }),
    RationalLess = "RationalLess"
        known(of = RationalFraction => Known::Operation { operation: Operation::Less, of }),
    RationalLessOrEqual = "RationalLessOrEqual"
        known(of = RationalFraction, unit = Unit, empty = Empty => Known::Operation { operation: Operation::LessOrEqual { unit, empty }, of }),
    RationalBottomIsPositive = "rational_bottom_is_positive"
        known(of = RationalFraction => Known::FractionLaw { law: FractionLaw::BottomPositive, of }),
    RationalFractionKeepsRatio = "rational_fraction_keeps_ratio"
        known(of = RationalFraction => Known::FractionLaw { law: FractionLaw::KeepsRatio { above: false }, of }),
    RationalsOfEqualCrossProductsAreEqual = "rationals_of_equal_cross_products_are_equal"
        known(of = RationalFraction => Known::FractionLaw { law: FractionLaw::OneSpelling, of }),
    // The decisions of the comparisons.
    DecideNaturalLess = "decide_natural_less": "ghost function (a: Natural, b: Natural) -> Decision(NaturalLess(a, b))",
    DecideNaturalLessOrEqual = "decide_natural_less_or_equal": "ghost function (a: Natural, b: Natural) -> Decision(NaturalLessOrEqual(a, b))",
    DecideNaturalEqual = "decide_natural_equal": "ghost function (a: Natural = _, b: Natural = _) -> Decision(a == b)",
    DecideIntegerLess = "decide_integer_less": "ghost function (a: Integer, b: Integer) -> Decision(IntegerLess(a, b))",
    DecideIntegerLessOrEqual = "decide_integer_less_or_equal": "ghost function (a: Integer, b: Integer) -> Decision(IntegerLessOrEqual(a, b))",
    DecideIntegerEqual = "decide_integer_equal": "ghost function (a: Integer = _, b: Integer = _) -> Decision(a == b)",
    DecideFixedIntegerLess = "decide_fixed_integer_less": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(FixedIntegerLess(a, b))"
        row(Row::DecideLess),
    DecideFixedIntegerLessOrEqual = "decide_fixed_integer_less_or_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(FixedIntegerLessOrEqual(a, b))"
        row(Row::DecideLessOrEqual),
    DecideFixedIntegerEqual = "decide_fixed_integer_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(a == b)"
        row(Row::DecideEqual),
    DecideFixedIntegerNotEqual = "decide_fixed_integer_not_equal": "function (sign: constant Sign, width: constant Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Decision(a != b)"
        row(Row::DecideNotEqual),
    DecidePartLess = "decide_part_less": "ghost function (a: Part, b: Part) -> Decision(PartLess(a, b))",
    DecidePartLessOrEqual = "decide_part_less_or_equal": "ghost function (a: Part, b: Part) -> Decision(PartLessOrEqual(a, b))",
    DecidePartEqual = "decide_part_equal": "ghost function (a: Part = _, b: Part = _) -> Decision(a == b)",
    // The floats of `floats.lus`: a literal, its bits, the operators, the
    // propositions and the decisions of a comparison.
    FromBits = "from_bits" known(bits_of = BitsOf => Known::FromBits { bits_of })
        row(Row::FloatOfBits),
    FloatToBits = "float_to_bits": "function (precision: constant _ = _, x: Float(precision)) -> (bits: _, same: _)"
        row(Row::BitsOfFloat),
    FloatNegation = "float_negation": "function (precision: constant _ = _, x: Float(precision)) -> (result: Float(precision), same: _)"
        row(Row::FloatNegation),
    FloatAbsolute = "float_absolute": "function (precision: constant _ = _, x: Float(precision)) -> (result: Float(precision), same: _)"
        row(Row::FloatAbsolute),
    CopySign = "copy_sign": "function (precision: constant _ = _, x: Float(precision), y: Float(precision)) -> (result: Float(precision), same: _)"
        row(Row::CopySign),
    FloatToInteger = "float_to_integer": "function (precision: constant _ = _, sign: constant Sign, width: constant Width, x: Float(precision)) -> (n: FixedInteger(sign, width), same: _)"
        row(Row::IntegerOfFloat),
    FloatFromInteger = "float_from_integer": "function (sign: constant Sign = _, width: constant Width = _, precision: constant _, n: FixedInteger(sign, width)) -> (x: Float(precision), same: _)"
        row(Row::FloatOfInteger),
    SquareRoot = "square_root": "function (precision: constant _ = _, x: Float(precision)) -> (result: Float(precision), same: _)"
        row(Row::SquareRoot),
    FusedMultiplyAdd = "fused_multiply_add": "function (precision: constant _ = _, a: Float(precision), b: Float(precision), c: Float(precision)) -> (result: Float(precision), same: _)"
        row(Row::FusedMultiplyAdd),
    ToPrecision = "to_precision": "function (from: constant _ = _, precision: constant _, x: Float(from)) -> (result: Float(precision), same: _)"
        row(Row::FloatOfFloat),
    IsNegative = "is_negative": "function (precision: constant _ = _, x: Float(precision)) -> Decision(_)"
        row(Row::IsNegative),
    IsNan = "is_nan": "function (precision: constant _ = _, x: Float(precision)) -> Decision(_)"
        row(Row::IsNan),
    IsInfinite = "is_infinite": "function (precision: constant _ = _, x: Float(precision)) -> Decision(_)"
        row(Row::IsInfinite),
    IsZero = "is_zero": "function (precision: constant _ = _, x: Float(precision)) -> Decision(_)"
        row(Row::IsZero),
    IsSubnormal = "is_subnormal": "function (precision: constant _ = _, x: Float(precision)) -> Decision(_)"
        row(Row::IsSubnormal),
    FloatLiteral = "float_literal": "function (precision: constant _, single: FixedInteger(.Unsigned, .Bits32), double: FixedInteger(.Unsigned, .Bits64)) -> Float(precision)",
    // The vectors of `simd.lus`: the former and the count of its lanes,
    // which `layout` reads, the lanes a vector is known by, and what a
    // vector literal is written with.
    Vector = "Vector"
        known(count = LaneCount => Known::Former { table: Some(Table::Vector { count }), memory: None, cells: None }),
    LaneCount = "count": "function (lanes: _) -> Natural",
    Lane = "lane" known(Known::Lane),
    LoadLanes = "load_lanes": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _, n: Natural = _, at: Pointer(Array(FixedInteger(sign, width), n)), cells: ghost Array(FixedInteger(sign, width), n) = _, part: _ = _, i: FixedInteger(.Unsigned, .Bits64), fits: _ = _, full: _ = _, access: _ = _) -> (v: Vector(sign, width, lanes), same: _, access: _)"
        row(Row::LoadLanes),
    LoadLanesAligned = "load_lanes_aligned": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _, n: Natural = _, at: Pointer(Array(FixedInteger(sign, width), n)), cells: ghost Array(FixedInteger(sign, width), n) = _, part: _ = _, i: FixedInteger(.Unsigned, .Bits64), fits: _ = _, multiple: _ = _, aligned: _ = _, full: _ = _, access: _ = _) -> (v: Vector(sign, width, lanes), same: _, access: _)"
        row(Row::LoadLanesAligned),
    StoreLanes = "store_lanes": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, n: Natural = _, at: Pointer(Array(FixedInteger(sign, width), n)), cells: ghost Array(FixedInteger(sign, width), n) = _, i: FixedInteger(.Unsigned, .Bits64), fits: _ = _, access: _ = _, v: Vector(sign, width, lanes)) -> (written: ghost Array(FixedInteger(sign, width), count(lanes)), filled: _, same: _, access: _)"
        row(Row::StoreLanes),
    StoreLanesAligned = "store_lanes_aligned": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, n: Natural = _, at: Pointer(Array(FixedInteger(sign, width), n)), cells: ghost Array(FixedInteger(sign, width), n) = _, i: FixedInteger(.Unsigned, .Bits64), fits: _ = _, multiple: _ = _, aligned: _ = _, access: _ = _, v: Vector(sign, width, lanes)) -> (written: ghost Array(FixedInteger(sign, width), count(lanes)), filled: _, same: _, access: _)"
        row(Row::StoreLanesAligned),
    Splat = "splat": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _, x: FixedInteger(sign, width)) -> (v: Vector(sign, width, lanes), same: _)"
        known(Known::VectorLiteral)
        row(Row::Splat),
    Shuffle = "shuffle": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, out: constant _ = lanes, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes), indices: constant _, inside: _ = _) -> (result: Vector(sign, width, out), same: _)"
        row(Row::Shuffle),
    Insert = "insert": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes), i: FixedInteger(.Unsigned, .Bits64), x: FixedInteger(sign, width), inside: _ = _) -> (result: Vector(sign, width, lanes), at: lane(result, _) == _, others: ghost function (j: Natural, below: j < count(lanes), other: _) -> lane(result, j) == lane(v, j))"
        known(Known::VectorLiteral)
        row(Row::Insert),
    Extract = "extract": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes), i: FixedInteger(.Unsigned, .Bits64), inside: _ = _) -> (x: FixedInteger(sign, width), same: _)"
        row(Row::Extract),
    LanesWrappingSum = "lanes_wrapping_sum": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (sum: Vector(sign, width, lanes), same: _)"
        row(Row::WrappingSum),
    LanesWrappingDifference = "lanes_wrapping_difference": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (difference: Vector(sign, width, lanes), same: _)"
        row(Row::WrappingDifference),
    LanesWrappingProduct = "lanes_wrapping_product": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (product: Vector(sign, width, lanes), same: _)"
        row(Row::WrappingProduct),
    LanesMinimum = "lanes_minimum": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::Minimum),
    LanesMaximum = "lanes_maximum": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::Maximum),
    LanesAnd = "lanes_and": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::And),
    LanesOr = "lanes_or": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::Or),
    LanesXor = "lanes_xor": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::Xor),
    LanesNot = "lanes_not": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::Not),
    LanesShiftLeft = "lanes_shift_left": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes), shifts: _) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::ShiftLeft),
    LanesShiftRight = "lanes_shift_right": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes), shifts: _) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::ShiftRight),
    LanesRotateLeft = "lanes_rotate_left": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::RotateLeft),
    LanesRotateRight = "lanes_rotate_right": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::RotateRight),
    LanesCountOnes = "lanes_count_ones": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes)) -> (counts: Vector(sign, width, lanes), same: _)"
        row(Row::CountOnes),
    LanesCountLeadingZeros = "lanes_count_leading_zeros": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes)) -> (counts: Vector(sign, width, lanes), same: _)"
        row(Row::CountLeadingZeros),
    LanesCountTrailingZeros = "lanes_count_trailing_zeros": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes)) -> (counts: Vector(sign, width, lanes), same: _)"
        row(Row::CountTrailingZeros),
    LanesSwapBytes = "lanes_swap_bytes": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::SwapBytes),
    LanesReverseBits = "lanes_reverse_bits": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::ReverseBits),
    LanesLess = "lanes_less": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (mask: Vector(sign, width, lanes), same: _)"
        row(Row::LanesLess),
    LanesEqual = "lanes_equal": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (mask: Vector(sign, width, lanes), same: _)"
        row(Row::LanesEqual),
    LanesSelect = "lanes_select": "function (mask_sign: constant Sign = _, sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, mask: Vector(mask_sign, width, lanes), a: Vector(sign, width, lanes), b: Vector(sign, width, lanes)) -> (result: Vector(sign, width, lanes), same: _)"
        row(Row::Select),
    ReduceSum = "reduce_sum": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes)) -> (sum: FixedInteger(sign, width), same: _)"
        row(Row::ReduceSum),
    ReduceAnd = "reduce_and": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::ReduceAnd),
    ReduceOr = "reduce_or": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::ReduceOr),
    ReduceXor = "reduce_xor": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes)) -> (result: FixedInteger(sign, width), same: _)"
        row(Row::ReduceXor),
    ReduceMinimum = "reduce_minimum": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes)) -> (least: FixedInteger(sign, width), same: _)"
        row(Row::ReduceMinimum),
    ReduceMaximum = "reduce_maximum": "function (sign: constant Sign = _, width: constant Width = _, lanes: constant _ = _, v: Vector(sign, width, lanes)) -> (greatest: FixedInteger(sign, width), same: _)"
        row(Row::ReduceMaximum),
    // A value seen through its layout (the prelude, `rep`) and the words
    // of `bytes.lus` it gives.
    Rep = "rep" known(layout = LayoutOf => Known::Rep { layout }),
    RepCells = "rep_cells" known(rep = Rep => Known::RepWord { word: RepWord::Cells, rep }),
    FixedIntegerBytes = "fixed_integer_bytes"
        known(rep = Rep => Known::RepWord { word: RepWord::Integer, rep }),
    AddressRep = "address_rep" known(rep = Rep => Known::RepWord { word: RepWord::Address, rep }),
    // What the hole of `Valid` reads and writes (`luminus_checker_propositions`, `valid/`).
    Valid = "Valid": "ghost function (T: Type, bytes: List(Content(Byte))) -> ghost Type",
    Kept = "Kept": "ghost function (T: Type, bytes: List(Content(Byte)), part: Part) -> ghost Type"
        constructors(enumerations::KeptForm::NAMES),
    ToBytes = "to_bytes": "function (T: Type = _, item: T) -> List(Content(Byte))",
    CellsAsArray = "cells_as_array": "ghost function (T: linear Type = _, n: Natural = _, cells: List(Content(T)), long: length(cells) == n) -> Array(T, n)",
    Bounded = "Bounded": "function (T: Type = _, value: T) -> ghost Type",
    HeldBounded = "held_bounded": "function (T: Type = _, value: T) -> Bounded(value)"
        known(Known::Held),
    BytesOf = "bytes_of": "function (T: Type = _, at: Pointer(T)) -> Pointer(Array(Byte, size_of(layout(T))))",
    Number = "number": "function (n: FixedInteger(.Unsigned, .Bits8)) -> Byte"
        row(Row::ByteOfNumber),
    ByteValue = "byte_value": "function (b: Byte) -> FixedInteger(.Unsigned, .Bits8)"
        row(Row::NumberOfByte),
    Piece = "piece": "ghost function (T: Type = _, of: Pointer(T), k: Natural) -> Byte",
    AddressAs = "address_as": "ghost function (U: Type = _, T: Type, of: Pointer(U)) -> Pointer(T)",
    FromNumbers = "from_numbers": "ghost function (sign: Sign, width: Width = _, values: List(FixedInteger(.Unsigned, .Bits8))) -> FixedInteger(sign, width)",
    Numbers = "numbers": "function (values: List(FixedInteger(.Unsigned, .Bits8))) -> List(Byte)",
    NumbersAtReadAsInteger = "numbers_at_read_as_integer": "function (sign: Sign, width: Width, values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural, inside: _) -> take(_, _) == contents(_)",
    NumberAt = "number_at": "ghost function (values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural) -> Byte",
    NumberAtReadsAsByte = "number_at_reads_as_byte": "function (values: List(FixedInteger(.Unsigned, .Bits8)), at: Natural, inside: at < length(numbers(values))) -> take(1, drop(at, contents(numbers(values)))) == contents(.Prepend(number_at(values, at), .Nil))",
    Whole = "whole": "function (layout: Layout) -> Bool" known(Known::Whole),
    SizeOf = "size_of": "function (layout: _) -> Natural" known(Known::SizeOf),
    BitsOf = "bits_of" known(of = Natural => Known::NumberOf { number: NumberOf::Bits, of }),
    FloatSum = "float_sum": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> (sum: Float(precision), same: _)"
        row(Row::FloatSum),
    FloatDifference = "float_difference": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> (difference: Float(precision), same: _)"
        row(Row::FloatDifference),
    FloatProduct = "float_product": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> (product: Float(precision), same: _)"
        row(Row::FloatProduct),
    FloatQuotient = "float_quotient": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> (quotient: Float(precision), same: _)"
        row(Row::FloatQuotient),
    Before = "Before": "function (precision: _ = _, a: Float(precision), b: Float(precision)) -> ghost Type"
        operator("<"),
    BeforeOrSame = "BeforeOrSame": "function (precision: _ = _, a: Float(precision), b: Float(precision)) -> ghost Type"
        operator("<="),
    Same = "Same": "function (precision: _ = _, a: Float(precision), b: Float(precision)) -> ghost Type",
    DecideBefore = "decide_before": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> Decision(a < b)"
        row(Row::DecideBefore),
    DecideBeforeOrSame = "decide_before_or_same": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> Decision(a <= b)"
        row(Row::DecideBeforeOrSame),
    DecideSame = "decide_same": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> Decision(a == b)"
        row(Row::DecideSame),
    DecideNotSame = "decide_not_same": "function (precision: constant _, a: Float(precision), b: Float(precision)) -> Decision(a != b)"
        row(Row::DecideNotSame),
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
    // tidy(table): no answer: the one declaration of each role, made before any file is checked
    declared: Map<Role, (u32, u32)>,
    /// The row each role declared answers alone, where a rule asks its
    /// member by one (`Role::known_alone`): a row of these that no member
    /// answers where a rule asks it is refused, not read as none
    /// (`luminus_rules`, `RowsInForce::member`).
    // tidy(table): no answer: the rows the roles declared answer alone, made with the declarations
    rows: luminus_structures::Set<luminus_rules::StatedRow>,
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
                if let Some(row) = role.known_alone().and_then(crate::names::row_alone) {
                    roles.rows.insert(row);
                }
            }
        }
        roles
    }

    /// The rows the roles declared answer alone (`rows`). O(1).
    #[must_use]
    pub(crate) fn rows(&self) -> &luminus_structures::Set<luminus_rules::StatedRow> {
        &self.rows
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
        // An attribute before a forward declaration is one of the
        // definition it declares (`language/syntax.md`, Attributes).
        for (name, node) in crate::attribute_names::written(*statement) {
            if name != crate::attribute_names::AttributeName::Role {
                continue;
            }
            let mut arguments = statement.attribute(node).arguments;
            let (Some(argument), None) = (arguments.next(), arguments.next()) else {
                continue;
            };
            let entry = statement.entry(argument);
            if entry.name.is_none()
                && let Some(name) = statement.expression(entry.value).name()
                && let Some(role) = Role::of_name(statement.text(name))
            {
                roles.push((role, index as u32));
            }
        }
    }
    roles
}

/// The type a declaration that plays a role has where no rule checks it, as source text: its names are roles and binders of
/// the text, and `_` stands where the compiler reads nothing, which the
/// declaration fills. A `type` writes the type of its former, and the
/// type of each constructor the compiler reads, by its number.
#[derive(Clone, Copy, Debug)]
pub struct Expected {
    pub type_: &'static str,
    pub constructors: &'static [(luminus_rules::terms::ConstructorNumber, &'static str)],
}

/// How the rules read the constructors of the type that plays a role,
/// where no shape tells two of them apart (`luminus_rules`,
/// `enumerations.rs`, `layout_node.rs`), so a library that reorders,
/// renames or adds one is refused at its attribute and no answer follows
/// its order (`luminus_checker_state`, `roles.rs`, `names_fit`).
#[derive(Clone, Copy, Debug)]
pub enum ConstructorsRead {
    /// By their place: the names of the one table of them, in its order.
    Named(&'static [&'static str]),
    /// As the one constructor of a type of one (`ConstructorNumber::ONLY`).
    One,
}

impl Role {
    /// What the rules know the member that plays the role as, where its
    /// row names no other role beside it.
    fn known_of_itself(self) -> Option<Known> {
        self.known(|_| None)
    }

    /// The known name of the member that plays this role, where it names
    /// no other member and a rule asks for it by that name alone, with no
    /// member beside (`names.rs`, `row_alone`): `layout`, `replicate`,
    /// `Content`, `List` and the types the body of `main` is entered
    /// under and leaves.
    #[must_use]
    fn known_alone(self) -> Option<Known> {
        self.known_of_itself()
            .filter(|known| crate::names::row_alone(*known).is_some())
    }

    /// The role whose member answers a row alone (`known_alone`), where
    /// one does. O(the roles).
    #[must_use]
    pub fn answering(row: luminus_rules::StatedRow) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|role| role.known_alone().and_then(crate::names::row_alone) == Some(row))
    }

    /// The operator a call of the member that plays the role is written
    /// as in a message, where it is one: the function of each operation
    /// over any instance of its trait (`operations.rs`, `FUNCTIONS`), and
    /// what its row writes, as the fractions that write a part and a
    /// rational and the orders of two floats, which no instance says.
    /// O(the functions of the operations).
    #[must_use]
    pub fn operator(self) -> Option<&'static str> {
        self.operator_written().or_else(|| {
            crate::operations::FUNCTIONS
                .into_iter()
                .find_map(|(operation, function)| (self == function).then(|| operation.symbol())?)
        })
    }

    /// The role of the trait whose instance at a former is the instance of
    /// a judgment there: the judgment's former, and `Fractional` for
    /// `Splits` (`language/proofs.md`, `Splits`).
    #[must_use]
    pub fn instancing(judgment: luminus_rules::terms::Judgment) -> Option<Self> {
        match judgment {
            luminus_rules::terms::Judgment::Splits => Some(Self::Fractional),
            judgment @ (luminus_rules::terms::Judgment::Objective
            | luminus_rules::terms::Judgment::Capturable
            | luminus_rules::terms::Judgment::NoSize
            | luminus_rules::terms::Judgment::Plain
            | luminus_rules::terms::Judgment::NoMask
            | luminus_rules::terms::Judgment::OneValue
            | luminus_rules::terms::Judgment::Depth) => Self::of_judgment(judgment),
        }
    }

    /// The roles this one's row names beside it: those its known name
    /// binds, those the texts of its expected type name, and those the
    /// forms of a text read (`[e; n]` and `==`). A declaration
    /// of this role is checked against them where it is declared, and one
    /// of them that no declaration plays before it is LUS1004 there
    /// (`language/library.md`, Roles), so wherever this role is played,
    /// each of them is too. Read once in a process from the table: O(1)
    /// after the first, which is O(the bytes of the texts).
    #[must_use]
    pub fn names(self) -> &'static [Role] {
        static NAMES: std::sync::OnceLock<Vec<Vec<Role>>> = std::sync::OnceLock::new();
        let all = NAMES.get_or_init(|| {
            Self::ALL
                .iter()
                .map(|&role| {
                    let mut named: Vec<Role> = role.bound().to_vec();
                    for text in role.texts() {
                        let words = text_words(text).free.into_iter().filter_map(Self::of_name);
                        // The forms a text writes that read a role: `[e; n]`
                        // reads `replicate`, and `a == b` reads `Equal`.
                        let forms = [
                            (text.contains("; "), Role::Replicate),
                            (text.contains(" == "), Role::Equal),
                        ];
                        let forms = forms
                            .into_iter()
                            .filter_map(|(writes, form)| writes.then_some(form));
                        for other in words.chain(forms) {
                            if other != role && !named.contains(&other) {
                                named.push(other);
                            }
                        }
                    }
                    named
                })
                .collect()
        });
        &all[self as usize]
    }

    /// The texts of its expected type: that of the type, then that of each
    /// constructor read.
    fn texts(self) -> impl Iterator<Item = &'static str> {
        self.expected().into_iter().flat_map(|expected| {
            std::iter::once(expected.type_)
                .chain(expected.constructors.iter().map(|(_, text)| *text))
        })
    }

    /// The role of the former of a judgment read off a type: the one
    /// whose row the rules know as that judgment; none for `Depth`, which
    /// is no goal. O(the roles).
    #[must_use]
    pub fn of_judgment(judgment: Judgment) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|role| role.known_of_itself() == Some(Known::Judged(judgment)))
    }
}

/// The words of an expected type, read by their neighbours alone: a
/// binder is a word a `:` follows; a field or a constructor follows a
/// `.`; an argument by name is a word a single `=` follows inside a
/// call; and the rest is `free`, a binder of the text where one binds
/// it, a role, or a word of the language. O(the bytes of the text).
struct Words<'t> {
    binders: Vec<&'t str>,
    free: Vec<&'t str>,
}

fn text_words(text: &str) -> Words<'_> {
    let bytes = text.as_bytes();
    let is_word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let before = |at: usize| text[..at].trim_end().bytes().last();
    let after = |at: usize| {
        let rest = text[at..].trim_start().as_bytes();
        (rest.first().copied(), rest.get(1).copied())
    };
    let mut words = Words {
        binders: Vec::new(),
        free: Vec::new(),
    };
    let mut at = 0;
    while at < bytes.len() {
        if !is_word(bytes[at]) {
            at += 1;
            continue;
        }
        let start = at;
        while at < bytes.len() && is_word(bytes[at]) {
            at += 1;
        }
        let word = &text[start..at];
        if word == "_" || bytes[start].is_ascii_digit() || before(start) == Some(b'.') {
            continue;
        }
        match after(at) {
            (Some(b':'), _) => words.binders.push(word),
            (Some(b'='), next)
                if next != Some(b'=') && matches!(before(start), Some(b'(' | b',')) => {}
            _ => words.free.push(word),
        }
    }
    let binders = words.binders.clone();
    words.free.retain(|word| !binders.contains(word));
    words
}

#[cfg(test)]
mod tests {
    use super::{Role, text_words};

    /// Every word an expected type names that none of its binders binds
    /// is a role or a word of the language: the names the checker reads
    /// of a text as the members that play them (`luminus_checker`,
    /// `expected_types.rs`, `mention_in_text`).
    #[test]
    fn every_name_of_a_text_is_a_role() {
        const LANGUAGE: &[&str] = &[
            "function",
            "ghost",
            "tracked",
            "linear",
            "free",
            "constant",
            "proposition",
            "Type",
        ];
        for &role in Role::ALL {
            for text in role.texts() {
                for word in text_words(text).free {
                    assert!(
                        LANGUAGE.contains(&word) || Role::of_name(word).is_some(),
                        "the expected type of `{}` names `{word}`, which is no role",
                        role.name()
                    );
                }
            }
        }
    }
}
