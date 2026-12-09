//! What the rules compute: the names the rules of the language know
//! (`Known`), the judgments the checker reads off a type, the
//! primitives only the checker writes, and the operations of a number
//! system.
//!
//! tidy(costless): types: the catalog of what the rules know, each read states its cost

use crate::declaration::Class;
use crate::handles::{ConstructorNumber, Target, Term};
use crate::inferable::Inferable;

/// A name the rules of the language know (`language/theory.md`,
/// Conversion and equality). A block states which of its members are
/// these, each with the members its rule produces, and the rules check
/// that the member has the shape the rule reads: so any type of that
/// shape may be stated, and a wrong statement is refused.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Known {
    /// The proposition of one constructor and no field.
    Unit,
    /// The proposition of no constructor.
    Empty,
    /// `Equal(T, left, right)`, whose one constructor is at
    /// `(T, left, left)`. Its rows give `unit` and `empty`.
    Equal { unit: Target, empty: Target },
    /// `Equivalent(T, Related, objective, a, b)`: the least equivalence
    /// that holds `Related`.
    Equivalent,
    /// `Quotient(T, Related, objective)`, whose one constructor holds a
    /// `T`. Two of its values are equal where `equivalent` says.
    Quotient { equivalent: Target },
    /// The former of a judgment read off a type (`luminus_rules`,
    /// `judgment.rs`): `Objective`, `Splits`, `Capturable` and `NoMask`
    /// declared formers of one type, `NoSize` and `Plain` definitions of
    /// one type that the judgment proves. A hole of it is decided by
    /// reading its type.
    Judged(Judgment),
    /// `Fractional(Token)` of `memory.lus`, the trait of what splits by
    /// part (`language/tokens.md`, The moves): a `type` of one parameter,
    /// a family of tokens over one binder of the known `Part`. Its instance
    /// at a declared former is the instance of `Splits` there
    /// (`Instance`).
    Fractional,
    /// `Divisible(Token)` of `memory.lus`, the trait of what is cut by
    /// field with no shell (`language/tokens.md`, Cutting and mending): a
    /// `type` of one parameter, a family of tokens over a cell's type, its
    /// address and a part. The cut through an instance gives the token
    /// at each field of the record in the program, at the same part, and
    /// the mend takes them all back (`luminus_rules_typing`, `cut_and_mend.rs`).
    Divisible,
    /// `Shelled(Token)` of `memory.lus`, the trait of what is cut by field
    /// with a shell (`language/tokens.md`, Cutting and mending): a `type`
    /// of one parameter, a family of tokens over a cell's type, its
    /// address, its content and a part. The cut through an instance is
    /// that of an access, its pieces and its shell of the family
    /// (`luminus_rules_typing`, `cut_and_mend.rs`).
    Shelled,
    /// The instance of a judgment at a former, the slot of the table of
    /// instances it is declared at (`language/tokens.md`, The table of
    /// instances): its type, past the binders of a function type, is the
    /// judgment at a type whose head is `former`. Proved by a definition
    /// or assumed by an `external`.
    Instance { judgment: Judgment, former: Target },
    /// `depth(P)`, a declared function of one type to the `Natural`: the
    /// largest bound of a mask the type reaches (`language/proofs.md`,
    /// Depth), which decided arithmetic reads by reading `P`.
    Depth { natural: Target },
    /// `nodes(T, value)`, a declared function to the `Natural`: the
    /// number of constructors a value is made of, which decided
    /// arithmetic reads on a value written with a constructor.
    Nodes { natural: Target },
    /// A declared former of the library that the backend's table lays
    /// out (`language/compilation.md`, Layout), or that the rules of a
    /// record in a cell read (`Memory`). The trust boundary its
    /// declaration already is.
    Former {
        table: Option<Table>,
        memory: Option<Memory>,
        /// Of the `Array`: the `List` and the `Content` its cells are,
        /// `List(Content(T))` of an `Array(T, n)` (`language/memory.md`,
        /// Arrays).
        cells: Option<[Target; 2]>,
    },
    /// An allocator of `memory.lus`, a declared function whose result is a
    /// tuple whose last field is of a `type` of two constructors, the
    /// first of no field and the second of one, as `Option`: in a run of
    /// the checker it never fails, and gives the second at a new address
    /// and new tokens of the checker's memory (`luminus_rules`,
    /// `equation.rs`, `allocated_call`).
    Allocates,
    /// The address in read-only static data of a value its keys give,
    /// which the linker resolves (`text_address` and `constant_address`
    /// of `memory.lus`): a declared function that runs, each of whose
    /// binders is a key or chosen at compile time. A call of it at value
    /// forms is a value form (`language/values.md`, Value forms;
    /// `luminus_rules`, `constant.rs`).
    StaticAddress,
    /// `at_offset(T, n, at, from, count)` of `memory.lus`: a declared
    /// function of five binders whose result is a `Pointer`, the range of
    /// `count` cells from the cell `from` of the array at `at`. A call
    /// whose arguments in the program are value forms is a value form, so
    /// the address of an element at a closed index inside a constant is
    /// one (`language/values.md`, Value forms; `luminus_rules`,
    /// `constant.rs`), and a call is a step of an address (`cells.rs`,
    /// `address_step`).
    AtOffset,
    /// `retype(T, U, at, fits)` of `memory.lus`: a declared function of
    /// four binders whose result is a `Pointer`, the address `at` seen at
    /// the type `U`. A value form as `AtOffset` is, and over a range of
    /// one cell, the step to that cell (`cells.rs`, `address_step`).
    Retype,
    /// `with_address(T, at, a, not_null, fits)` of `memory.lus`: a
    /// declared function of five binders whose result is a tuple whose
    /// first field is a `Pointer`, the address `at` moved to the number
    /// `a`. It moves an address within its allocation
    /// (`language/memory.md`, The number of an address), so the address it
    /// gives is of the allocation of `at` (`addresses.rs`, `allocation`).
    WithAddress,
    /// `outer(F, at, field, is)` of `memory.lus`, C's `container_of`: a
    /// declared function of four binders, a type, two addresses of it and
    /// a proof, to an address of it. A call whose `field` is in normal
    /// form the address of a field of the record at `r` is typed as the
    /// type of `r` and converts to `r`; any other `field` is refused
    /// (`luminus_rules`, `forms.rs`, `outer_result`).
    Outer,
    /// `pack(T, item)` (`packs`) or `unpack(T, item)` of `bytes.lus`: a
    /// declared function of a type and a value to the same value at
    /// alignment 1, `Unaligned(T)` of the former `unaligned`, or back.
    /// Each undoes the other by computation, and the frame of a cell of
    /// `Unaligned` of a record reads its fields through them
    /// (`luminus_rules_typing`, `frame.rs`).
    Packing { packs: bool, unaligned: Target },
    /// `from_bits(precision, bits)` of `floats.lus`: a declared function of
    /// a precision and an unsigned word to the tuple of a float and a
    /// proof, whose bits `bits_of` (`NumberOf::Bits`) reads. A call of it
    /// at a closed word, projected to its float, is a float literal
    /// (`language/values.md`, Literals).
    FromBits { bits_of: Target },
    /// `lane(v, i)` of `simd.lus`, a declared function of a vector and a
    /// `Natural` to a `Natural`: the number lane `i` holds, which a vector
    /// is known by as an integer is by its number. A call of it reads
    /// the statements of what made the vector (`luminus_rules`,
    /// `equation.rs`).
    Lane,
    /// `splat` and `insert` of `simd.lus`, which a vector literal is
    /// written with: a declared function whose result is a tuple whose
    /// first field is a vector. Its call at value forms, projected to the
    /// vector, is a value form (`language/values.md`, Value forms;
    /// `luminus_rules`, `constant.rs`).
    VectorLiteral,
    /// `layout(T)`, a declared function of one type to `Layout`, a `type`
    /// of no binder whose twelve constructors are those of
    /// `language/memory.md`, Layout: the checker computes it
    /// (`luminus_rules_layout`, `layout.rs`).
    Layout,
    /// `rep(T, value)`, a declared function of a type and a value of it,
    /// with `layout` beside it: the value seen through the layout of its
    /// type, which the checker computes by that layout
    /// (`luminus_rules_layout`, `rep.rs`).
    Rep { layout: Target },
    /// What `rep` of the member `rep` gives at a kind of layout whose
    /// words are written by the library, each a definition: of the cells
    /// of an array, of an integer and of an address.
    RepWord { word: RepWord, rep: Target },
    /// `Computes(T, from, to)`, a definition whose body is `equal` at
    /// its three binders: a lemma whose type is a function to it states
    /// a rule of computation.
    Computes { equal: Target },
    /// `Gives(P)`, a definition of one type that is that type: a lemma
    /// whose type is a function to it states a rule of the goal `P`
    /// (`language/theory.md`, Rules of a goal).
    Gives,
    /// `Natural`: a `type` of two constructors, the first of no field
    /// and the second of one field of the type itself. A closed value of
    /// it is held in binary (`language/values.md`, Literals).
    Natural,
    /// `Integer`: a `type` of two constructors, each of one field of
    /// `natural`.
    Integer { natural: Target },
    /// `List(T)`: a `type` of one parameter and two constructors, the
    /// first of no field and the second of a `T` and a list.
    List,
    /// `Content(T)`: a `type` of one parameter and two constructors, the
    /// first of no field and the second of a `T`, what a cell holds.
    /// An `Array(T, n)` fits a `List` of it (`language/memory.md`,
    /// Arrays).
    Content,
    /// `Effects(done)`: the token of effects, a `type` of one parameter,
    /// the events done (`language/library.md`, `main`).
    Effects,
    /// `Event`: an event of the trace, a `type` of no parameter.
    Event,
    /// `Exited`: what a program that ends by `exit` gives, a `type` of no
    /// parameter.
    Exited,
    /// `Result(T, E)`: a `type` of two parameters.
    Result,
    /// `replicate(T, count, item)`, `take(T, count, items)`,
    /// `drop(T, count, items)` and `length(T, items)`, definitions of a
    /// type, a `Natural` and a `T` or a `List(T)` to a `List(T)`, and of a
    /// type and a `List(T)` to a `Natural`: the list of `count` copies of
    /// `item`, the first `count` items of a list, the items after them,
    /// and how many there are. At a closed count a repeat is a literal,
    /// and its cuts and its length are read by the counts
    /// (`language/values.md`, Lists and arrays); a repeat whose count is
    /// no closed number is the call. `list` and `natural` are the `List`
    /// and the `Natural` beside it.
    ListFunction {
        function: ListFunction,
        list: Target,
        natural: Target,
    },
    /// `whole(layout)`, a definition of a `Layout` to a `Bool`: whether
    /// the bytes of a value give all of it, which the rules compute where
    /// they trust the walk of `Plain` to prove its definition.
    Whole,
    /// `size_of(layout)`, a definition of a `Layout` to a `Natural`: the
    /// bytes of a layout, which the rules compute where they trust the
    /// walk of `NoSize` to prove its definition.
    SizeOf,
    /// `array_length(T, n, a)`, a declared function of three binders,
    /// the last an erased `Array(T, n)`, to an `Equal` at its second:
    /// the length of the cells of an array, which a list seen as an
    /// array proves (`Primitive::Sized`).
    ArrayLength,
    /// `Obligations(thread, owed)` of `threads.lus`, a declared former of
    /// two binders, the second a `List` of the companion, to a `tracked`
    /// sort: what a thread owes (`language/concurrency.md`, Waits). An
    /// `unbounded` loop carries one at `.Nil` of that `List`, which its
    /// entry and each call of its name take (`language/syntax.md`, May
    /// not end).
    Obligations { list: Target },
    /// `waited` of `threads.lus`, a declared `tracked` function whose
    /// result is the `Obligations` of the companion it is given: a wait,
    /// which spends an observation of a signal among those named
    /// (`language/concurrency.md`, A turn that waits). A call of a join
    /// point that gives one at its binder of that `Obligations`, made of
    /// that binder, is a turn that waits (`luminus_rules_typing`, `join.rs`).
    Waited { obligations: Target },
    /// `progressed` of `effects.lus`, a declared `tracked` function whose
    /// first binder is a `List`, the trace at the head of a turn, and
    /// whose result is an `Effects`: what a turn of a server loop gives at
    /// the `Effects` the loop carries, with the proof that it made
    /// progress (`language/values.md`, How it ends, 4). A call of a join
    /// point that gives one at a binder of an `Effects` whose trace is the
    /// first argument is a turn of a server loop (`luminus_rules_typing`,
    /// `join.rs`).
    Progressed,
    /// `static(T, value)` of `memory.lus`, a declared function of a type
    /// and a `constant` of it to a `constant Pointer` of it: a cell of
    /// static memory, which stands only as the whole value of a
    /// definition at the top level (`language/values.md`,
    /// `memory.static`).
    StaticCell,
    /// `Frame(T, at)`, a declared former of a type and an address to a
    /// `tracked` sort: the mark of a cell in the frame, which only the
    /// member stated `EndCell` takes.
    Frame,
    /// `end_cell`, a declared function to `Unit` with one binder of a
    /// `Frame`: the end of a cell in the frame, which takes its mark.
    EndCell,
    /// A declared function of a value the program has in hand to what such
    /// a value is: `held(T, value) -> Filled(value)` and
    /// `held_bounded(T, value) -> Bounded(value)`. A call stands only on a
    /// value in hand (`luminus_rules`, `call.rs`, `held_in_hand`).
    Held,
    /// `Sign`: a `type` of two constructors of no field, unsigned then
    /// signed.
    Sign,
    /// `Width`: a `type` of four constructors of no field, of 8, 16, 32
    /// and 64 bits.
    Width,
    /// `FixedInteger(sign, width)`, a declared former.
    FixedInteger { sign: Target, width: Target },
    /// `Part`: a `type` of no binder, a number of the table of
    /// operators whose names the module of its former gives
    /// (`language/values.md`, Operators).
    Part,
    /// `Rational`: a `type` of no binder, a number of the table of
    /// operators whose names the module of its former gives.
    Rational,
    /// `fraction(t, b)` of a fraction type `of`: a `type` of no binder
    /// whose value decided arithmetic reads as the rational `top(x) /
    /// bottom(x)`, `top` of the `Integer` where `signed` and of the
    /// `Natural` otherwise, `bottom` of the `Natural`, and this member the
    /// value of the ratio `t / b` (`luminus_rules_conversion`, `fractions.rs`). The
    /// laws, the functions and the orders of the type name this member.
    Fraction {
        of: Target,
        top: Target,
        bottom: Target,
        signed: bool,
    },
    /// A law of the fraction type of the member `of` (`Known::Fraction`),
    /// which decided arithmetic reads where a hole states it read it.
    /// Checked by reading its type.
    FractionLaw { law: FractionLaw, of: Target },
    /// An operation of the number system `of`: the `Natural`, the
    /// `Integer`, or the member `fraction` of a fraction type. Conversion
    /// and decided arithmetic read it as that operation, whatever its
    /// body (`luminus_rules_conversion`, `reader.rs`), and the rules check the
    /// body computes it (`Operation`).
    Operation { operation: Operation, of: Target },
    /// The number of a literal in the number system `of`, the `Natural`
    /// or the `Integer`: a declared function computed in binary on a
    /// literal word or float (`luminus_rules`, `numbers.rs`).
    NumberOf { number: NumberOf, of: Target },
    /// `View(T, N)`, the trait of a view of a type into a number system
    /// (`language/proofs.md`, Decided arithmetic, Terms): a `type` of two
    /// parameters and one constructor, whose first field is the number
    /// of a value, `function (x: T) -> N`.
    View,
    /// The instance of `View` at the former `former`, from the table of
    /// instances: its type, past the binders of the former in order, is
    /// `View` at the former applied to them. The row of `Equal` at a
    /// declared former reads it (`luminus_rules`, `equality.rs`).
    ViewOf { view: Target, former: Target },
    /// `Opened(name, kind, thread, bound)` of `invariant.lus`, the token of
    /// an invariant that is open: a declared former to a `tracked` sort
    /// whose binder at 1 is of a `type` of three constructors, `.Atomic`
    /// of no field, `.Local` of one and `.Sequential` of one, a `List` of
    /// addresses. While one is held whose kind is not `.Local`, what runs
    /// is one instruction (`luminus_rules`, `replay/region.rs`).
    Opened,
    /// `Mask(thread, bound)` of `invariant.lus`, the right of a thread to
    /// open invariants below a bound: a declared former of two binders to
    /// a `tracked` sort. `first` is the first thread, a declared value of
    /// the type of its first binder, and `bound` the `type` of its second,
    /// whose first constructor, `.Top`, has no field
    /// (`luminus_values`, `enumerations.rs`, `BoundForm`). The body of
    /// `main` is entered under `Mask(first, .Top)` (`language/library.md`,
    /// `main`).
    Mask { first: Target, bound: Target },
    /// `Device(T, at, part)` of `device.lus`, the right to use the
    /// register at a declared address: a `type` of three parameters, a
    /// sort, a `Pointer` of it and a `Part`, to a `tracked` sort. The body
    /// of `main` is entered under the whole `Device` of each declared
    /// value of type `Pointer(T)` (`language/library.md`, `main`).
    Device,
    /// A declared function an atomic region reads by its role: an
    /// instruction of the target on memory, an observation or the
    /// resolution of a prophecy (`language/concurrency.md`, Invariants).
    Instruction(Instruction),
}

/// What a declared function a role names is to an atomic region
/// (`Known::Instruction`; `language/concurrency.md`, Invariants). An
/// operation on values plays no role: its declaration states it
/// (`Declaration::External`, `on_values`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Instruction {
    /// One atomic instruction on memory (`atomic.lus`).
    Atomic,
    /// One instruction on a sequential cell, at the address its binder at
    /// this position takes.
    Sequential { at: u8 },
    /// No instruction: `observe` of `threads.lus`, a declared `tracked`
    /// function, which stands in a region after its one instruction, once
    /// for it (`language/concurrency.md`, A turn that waits).
    Observation,
    /// No instruction: `resolve` of `prophecy.lus`, a declared function
    /// that runs and emits no code, which a region admits any number of
    /// times.
    Resolution,
}

/// The words `rep` gives by a definition of the library (`Known::RepWord`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RepWord {
    /// `rep_cells(T, cells)`: the cells of an array, each value seen
    /// through the layout of the element.
    Cells,
    /// `fixed_integer_bytes(sign, width, x)`: the bytes of an integer.
    Integer,
    /// `address_rep(T, at)`: an address, its number, the size of what it
    /// points to and its pieces.
    Address,
}

/// How the backend's table lays out a declared former
/// (`language/compilation.md`, Layout; `Known::Former`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Table {
    /// One byte: `Byte`, of no binder.
    Byte,
    /// One word, an address: `Pointer(T)` and `Thread(R)`, of one type.
    Address,
    /// `Array(T, n)`: `n` times `T`.
    Array,
    /// `Unaligned(T)`: `T` at alignment 1.
    Unaligned,
    /// `Float(precision)`: the unsigned integer of its width, of a
    /// precision of two constructors of no field, single then double.
    Float,
    /// `Vector(sign, width, lanes)`: `count(lanes)` integers of the sign
    /// and the width, the count the library's `count` gives of the lanes
    /// (`language/memory.md`, Vectors).
    Vector { count: Target },
}

impl Table {
    /// The same row with each member it names renamed.
    #[must_use]
    fn renamed(self, target: &mut impl FnMut(Target) -> Target) -> Self {
        match self {
            Self::Vector { count } => Self::Vector {
                count: target(count),
            },
            Self::Byte | Self::Address | Self::Array | Self::Unaligned | Self::Float => self,
        }
    }
}

/// What a declared former of `memory.lus` is to the rules of a record in
/// a cell (`luminus_rules_typing`, `cells.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Memory {
    /// `Pointer(T)`, an address.
    Pointer,
    /// `Access(T, at, content, part)`, the right to use a cell.
    Access,
    /// `Shell(T, at, content, part, taken, kept)`, what is left of an
    /// access to a record when its fields are taken.
    Shell,
}

impl Known {
    /// The same name with each member its rule produces renamed.
    #[must_use]
    pub(crate) fn renamed(self, target: &mut impl FnMut(Target) -> Target) -> Self {
        match self {
            Self::Equal { unit, empty } => Self::Equal {
                unit: target(unit),
                empty: target(empty),
            },
            Self::Quotient { equivalent } => Self::Quotient {
                equivalent: target(equivalent),
            },
            Self::Computes { equal } => Self::Computes {
                equal: target(equal),
            },
            Self::Depth { natural } => Self::Depth {
                natural: target(natural),
            },
            Self::Nodes { natural } => Self::Nodes {
                natural: target(natural),
            },
            Self::Obligations { list } => Self::Obligations { list: target(list) },
            Self::Waited { obligations } => Self::Waited {
                obligations: target(obligations),
            },
            Self::Mask { first, bound } => Self::Mask {
                first: target(first),
                bound: target(bound),
            },
            Self::Integer { natural } => Self::Integer {
                natural: target(natural),
            },
            Self::FixedInteger { sign, width } => Self::FixedInteger {
                sign: target(sign),
                width: target(width),
            },
            Self::Operation { operation, of } => Self::Operation {
                operation: operation.renamed(&mut *target),
                of: target(of),
            },
            Self::NumberOf { number, of } => Self::NumberOf {
                number: number.renamed(&mut *target),
                of: target(of),
            },
            Self::FromBits { bits_of } => Self::FromBits {
                bits_of: target(bits_of),
            },
            Self::Packing { packs, unaligned } => Self::Packing {
                packs,
                unaligned: target(unaligned),
            },
            Self::Instance { judgment, former } => Self::Instance {
                judgment,
                former: target(former),
            },
            Self::ViewOf { view, former } => Self::ViewOf {
                view: target(view),
                former: target(former),
            },
            Self::Rep { layout } => Self::Rep {
                layout: target(layout),
            },
            Self::RepWord { word, rep } => Self::RepWord {
                word,
                rep: target(rep),
            },
            Self::Former {
                table,
                memory,
                cells,
            } => Self::Former {
                table: table.map(|table| table.renamed(target)),
                memory,
                cells: cells.map(|[list, content]| [target(list), target(content)]),
            },
            // A name that names no member gives its fields as they are.
            Self::Unit => Self::Unit,
            Self::Empty => Self::Empty,
            Self::Equivalent => Self::Equivalent,
            Self::Judged(inner) => Self::Judged(inner),
            Self::Fractional => Self::Fractional,
            Self::Divisible => Self::Divisible,
            Self::Shelled => Self::Shelled,
            Self::Gives => Self::Gives,
            Self::Layout => Self::Layout,
            Self::Lane => Self::Lane,
            Self::VectorLiteral => Self::VectorLiteral,
            Self::Allocates => Self::Allocates,
            Self::StaticAddress => Self::StaticAddress,
            Self::AtOffset => Self::AtOffset,
            Self::Retype => Self::Retype,
            Self::WithAddress => Self::WithAddress,
            Self::Outer => Self::Outer,
            Self::Natural => Self::Natural,
            Self::List => Self::List,
            Self::Content => Self::Content,
            Self::Effects => Self::Effects,
            Self::Progressed => Self::Progressed,
            Self::Event => Self::Event,
            Self::Exited => Self::Exited,
            Self::Result => Self::Result,
            Self::ArrayLength => Self::ArrayLength,
            Self::ListFunction {
                function,
                list,
                natural,
            } => Self::ListFunction {
                function,
                list: target(list),
                natural: target(natural),
            },
            Self::Whole => Self::Whole,
            Self::SizeOf => Self::SizeOf,
            Self::StaticCell => Self::StaticCell,
            Self::Frame => Self::Frame,
            Self::EndCell => Self::EndCell,
            Self::Held => Self::Held,
            Self::Sign => Self::Sign,
            Self::Width => Self::Width,
            Self::Part => Self::Part,
            Self::Rational => Self::Rational,
            Self::Opened => Self::Opened,
            Self::Device => Self::Device,
            Self::View => Self::View,
            Self::Instruction(inner) => Self::Instruction(inner),
            Self::Fraction {
                of,
                top,
                bottom,
                signed,
            } => Self::Fraction {
                of: target(of),
                top: target(top),
                bottom: target(bottom),
                signed,
            },
            Self::FractionLaw { law, of } => Self::FractionLaw {
                law,
                of: target(of),
            },
        }
    }
}

/// A judgment the checker reads off a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Judgment {
    /// `Objective(P)`: a `P` does not depend on what a thread has seen.
    Objective,
    /// `Splits(T)`: every token a `T` holds has a part.
    Splits,
    /// `Capturable(P)`: a `P` is objective held at `ghost`.
    Capturable,
    /// `NoSize(T)`: the layout of `T` has no byte.
    NoSize,
    /// `Plain(T)`: every list of `size(T)` numbers is a value of `T`.
    Plain,
    /// `NoMask(S)`: `S` mentions no former of its thread.
    NoMask,
    /// `OneValue(T)`: every value of `T` is one value.
    OneValue,
    /// The bounds of a mask a type reaches (`language/proofs.md`, Depth),
    /// which `depth` is the largest of: asked by `reach`, never a goal.
    Depth,
}

impl Judgment {
    /// The judgment a known name is the former of.
    #[must_use]
    // tidy(decides known_quotient): a match that names every role, asking which judgment one is
    pub fn of(known: Known) -> Option<Self> {
        match known {
            Known::Judged(Self::Depth) => None,
            Known::Judged(judgment) => Some(judgment),
            Known::Unit
            | Known::Empty
            | Known::Equal { .. }
            | Known::Equivalent
            | Known::Quotient { .. }
            | Known::Fractional
            | Known::Divisible
            | Known::Shelled
            | Known::Instance { .. }
            | Known::Depth { .. }
            | Known::Nodes { .. }
            | Known::Former { .. }
            | Known::Allocates
            | Known::StaticAddress
            | Known::AtOffset
            | Known::Retype
            | Known::WithAddress
            | Known::Outer
            | Known::Packing { .. }
            | Known::FromBits { .. }
            | Known::Lane
            | Known::VectorLiteral
            | Known::Layout
            | Known::Rep { .. }
            | Known::RepWord { .. }
            | Known::Computes { .. }
            | Known::Gives
            | Known::Natural
            | Known::Integer { .. }
            | Known::List
            | Known::Content
            | Known::Effects
            | Known::Event
            | Known::Exited
            | Known::Result
            | Known::ListFunction { .. }
            | Known::Whole
            | Known::SizeOf
            | Known::ArrayLength
            | Known::Obligations { .. }
            | Known::Waited { .. }
            | Known::Progressed
            | Known::StaticCell
            | Known::Frame
            | Known::EndCell
            | Known::Held
            | Known::Sign
            | Known::Width
            | Known::FixedInteger { .. }
            | Known::Part
            | Known::Rational
            | Known::Fraction { .. }
            | Known::FractionLaw { .. }
            | Known::Operation { .. }
            | Known::NumberOf { .. }
            | Known::View
            | Known::ViewOf { .. }
            | Known::Opened
            | Known::Mask { .. }
            | Known::Device
            | Known::Instruction(_) => None,
        }
    }

    /// The judgment whose instance at a former an instance of the trait a
    /// known name is: the judgment of its former, and `Splits` of
    /// `Fractional` (`language/proofs.md`, `Splits`).
    #[must_use]
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other role is the judgment `of` gives, which names each"
    )]
    pub fn instanced_by(known: Known) -> Option<Self> {
        match known {
            Known::Fractional => Some(Self::Splits),
            known => Self::of(known),
        }
    }

    /// Whether a fact of the judgment `fact` answers for this one: its
    /// own, and `Objective` for `Capturable`.
    #[must_use]
    pub fn answered_by(self, fact: Self) -> bool {
        self == fact || (self == Self::Capturable && fact == Self::Objective)
    }

    /// What decides the judgment at a declared former of a class
    /// (`language/theory.md`, What a type is made of). A former of class
    /// `free` or `linear` gives data, which holds no token and no fact of
    /// a thread: `Objective`, `Splits`, `Capturable` and `NoMask` read its
    /// arguments, and its layout is its instance's to state. A proposition
    /// holds no token and no fact of a thread, and has no byte; a `ghost`
    /// former holds no token, so it splits and is of no thread; a
    /// `tracked` one held at `ghost`, what a lambda captures, is no
    /// resource. Neither of those has a byte, and no byte is a value of
    /// them, so none is plain. Every other answer is the former's
    /// instance, and `Capturable` reads that of `Objective`. A class not
    /// stated is asked of the instance.
    #[must_use]
    pub fn at_declared(self, class: Option<Class>) -> AtDeclared {
        match (self, class) {
            (Self::Depth, _) => AtDeclared::Holds,
            (Self::Plain, Some(Class::Proposition | Class::Ghost | Class::Tracked)) => {
                AtDeclared::Fails
            }
            (_, Some(Class::Proposition))
            | (Self::Splits | Self::NoMask | Self::NoSize, Some(Class::Ghost))
            | (Self::Capturable | Self::NoSize, Some(Class::Tracked)) => AtDeclared::Holds,
            (
                Self::Objective | Self::Splits | Self::Capturable | Self::NoMask,
                Some(Class::Free | Class::Linear),
            ) => AtDeclared::Arguments,
            (Self::Capturable, _) => AtDeclared::Instance(Self::Objective),
            (judgment, _) => AtDeclared::Instance(judgment),
        }
    }
}

/// What decides a judgment at a declared former (`Judgment::at_declared`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AtDeclared {
    /// The class answers: it holds.
    Holds,
    /// The class answers: it fails.
    Fails,
    /// It holds as the arguments the walk enters do.
    Arguments,
    /// It holds where the former has an instance of this judgment and its
    /// premises hold.
    Instance(Judgment),
}

/// What a block states it read of a member that plays a role, beside
/// its terms (`Block::rules`), as the rules that read it ask for it: the
/// kind of the role, which with the member it names where it names one
/// (`Known::stating`) is the one key the rules look a mention up by. A
/// rule of computation names its own lemma; `layout` names none, since a
/// run has one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Stating {
    /// The lemma of a rule of computation, which names itself.
    Rule,
    /// The instance of a judgment at the former it names, from the table
    /// of instances (`Known::Instance`).
    Instance(Judgment),
    /// The instance of `View` at the former it names (`Known::ViewOf`).
    View,
    /// What reads the number of an unsigned integer of the former it
    /// names (`NumberOf::Natural`).
    NaturalOf,
    /// What reads the number of a signed integer of the former it names
    /// (`NumberOf::Integer`).
    IntegerOf,
    /// `from_bits` of the `bits_of` it names.
    FromBits,
    /// A word of the `rep` it names.
    RepWord(RepWord),
    /// The member `fraction` of the fraction type it names.
    Fraction,
    /// A law of the fraction member it names.
    Law(LawKind),
    /// `pack` (`packs`) or `unpack` of the `Unaligned` former it names.
    Packing {
        packs: bool,
    },
    /// `layout`, which names no member: what lays a type out, asked of
    /// each binder that runs and at each copy (`copies.rs`).
    Layout,
    /// `replicate`, which names no member: the list an array that
    /// repeats an item is (`ListFunction::Replicate`).
    Replicate,
    /// `whole` and `size_of`, which name no member: what the definition
    /// of a judgment of memory computes (`Known::Whole`, `SizeOf`).
    Whole,
    SizeOf,
}

/// What kind of law of a fraction type a law is: `KeepsRatio` says
/// besides whether it asks the top above zero.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LawKind {
    BottomPositive,
    TopPositive,
    KeepsRatio,
    OneSpelling,
}

impl FractionLaw {
    /// The kind of the law.
    #[must_use]
    fn kind(self) -> LawKind {
        match self {
            Self::BottomPositive => LawKind::BottomPositive,
            Self::TopPositive => LawKind::TopPositive,
            Self::KeepsRatio { .. } => LawKind::KeepsRatio,
            Self::OneSpelling => LawKind::OneSpelling,
        }
    }
}

/// How a rule asks for a member stated a known name (`Known::asked_by`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AskedBy {
    /// By the name alone: `Content`, `List` and the types of `main`.
    Alone,
    /// By what a block states it read of it, and the member the name
    /// names, where it names one.
    Stating(Stating, Option<Target>),
}

impl Known {
    /// How a rule asks for a member stated this name: by the name alone,
    /// or by what a block states it read of it and the member the name
    /// names; none for a name no rule asks for. O(1).
    #[must_use]
    pub fn asked_by(self) -> Option<AskedBy> {
        Some(match self {
            Self::NumberOf {
                number: NumberOf::Natural { fixed },
                ..
            } => AskedBy::Stating(Stating::NaturalOf, Some(fixed)),
            Self::NumberOf {
                number: NumberOf::Integer { fixed },
                ..
            } => AskedBy::Stating(Stating::IntegerOf, Some(fixed)),
            Self::FromBits { bits_of } => AskedBy::Stating(Stating::FromBits, Some(bits_of)),
            Self::RepWord { word, rep } => AskedBy::Stating(Stating::RepWord(word), Some(rep)),
            Self::Fraction { of, .. } => AskedBy::Stating(Stating::Fraction, Some(of)),
            Self::FractionLaw { law, of } => AskedBy::Stating(Stating::Law(law.kind()), Some(of)),
            Self::Packing { packs, unaligned } => {
                AskedBy::Stating(Stating::Packing { packs }, Some(unaligned))
            }
            Self::Layout => AskedBy::Stating(Stating::Layout, None),
            Self::ListFunction {
                function: ListFunction::Replicate,
                ..
            } => AskedBy::Stating(Stating::Replicate, None),
            Self::Whole => AskedBy::Stating(Stating::Whole, None),
            Self::SizeOf => AskedBy::Stating(Stating::SizeOf, None),
            Self::Instance { judgment, former } => {
                AskedBy::Stating(Stating::Instance(judgment), Some(former))
            }
            Self::ViewOf { former, .. } => AskedBy::Stating(Stating::View, Some(former)),
            Self::Content
            | Self::List
            | Self::Effects
            | Self::Event
            | Self::Exited
            | Self::Result => AskedBy::Alone,
            Self::Unit
            | Self::Empty
            | Self::Equal { .. }
            | Self::Equivalent
            | Self::Quotient { .. }
            | Self::Judged(_)
            | Self::Fractional
            | Self::Divisible
            | Self::Shelled
            | Self::Depth { .. }
            | Self::Nodes { .. }
            | Self::Former { .. }
            | Self::Allocates
            | Self::StaticAddress
            | Self::AtOffset
            | Self::Retype
            | Self::WithAddress
            | Self::Outer
            | Self::Lane
            | Self::VectorLiteral
            | Self::Rep { .. }
            | Self::Computes { .. }
            | Self::Gives
            | Self::Natural
            | Self::Integer { .. }
            | Self::ArrayLength
            | Self::Obligations { .. }
            | Self::Waited { .. }
            | Self::Progressed
            | Self::StaticCell
            | Self::Frame
            | Self::EndCell
            | Self::Held
            | Self::Sign
            | Self::Width
            | Self::FixedInteger { .. }
            | Self::Part
            | Self::Rational
            | Self::Operation { .. }
            | Self::NumberOf { .. }
            | Self::View
            | Self::Opened
            | Self::ListFunction { .. }
            | Self::Mask { .. }
            | Self::Device
            | Self::Instruction(_) => return None,
        })
    }

    /// What a block states it read of a member stated this name, and the
    /// member the name names, where a rule asks for it by that member;
    /// none for a name no rule asks for so (`asked_by`). O(1).
    #[must_use]
    pub fn stating(self) -> Option<(Stating, Option<Target>)> {
        match self.asked_by()? {
            AskedBy::Stating(stating, member) => Some((stating, member)),
            AskedBy::Alone => None,
        }
    }
}

/// A law of a fraction type, as its type states it of `top`, `bottom`
/// and `fraction`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FractionLaw {
    /// `0 < bottom(x)`.
    BottomPositive,
    /// `0 < top(x)`: every value is above zero.
    TopPositive,
    /// `top(fraction(t, b)) * b == t * bottom(fraction(t, b))` where `0 <
    /// b`, and where `above` where `0 < t` too.
    KeepsRatio { above: bool },
    /// `a == b` where `top(a) * bottom(b) == top(b) * bottom(a)`: each
    /// ratio has one spelling.
    OneSpelling,
}

/// An operation only the checker writes (`Form::Primitive`): one kind
/// of node over a fixed set of operations, as GHC holds its primitive
/// operations and LLVM its intrinsics. Each states its type beside it,
/// and its rule derives the type and compares. Each holds its parts by
/// name, a part the rules infer as an `Inferable`: `I` is a list of
/// parts the rules infer and `C` one of parts that only check, slices
/// where a builder is given them (`WrittenPrimitive`), `Inferables` and
/// `Terms` where a form is read (`Form::Primitive`). A walk that reads
/// every part alike takes them in the order a node holds them (`parts`).
#[derive(Clone, Copy, Debug)]
pub enum Primitive<I, C> {
    /// The address of the field of that number, counted from zero among
    /// the fields of the constructor of that number, in the cell at
    /// `address`; its type is `Pointer` of the cell of the field
    /// (`language/memory.md`, A record in a cell, A variant in a cell). A
    /// record is the case of its one constructor.
    FieldAddress {
        constructor: ConstructorNumber,
        field: u32,
        address: Inferable,
    },
    /// The cut of an access to a record by field, a tuple of its type:
    /// into the access to the cell of each field in the program, the
    /// `tracked` fields of its content and the shell (`language/memory.md`,
    /// A record in a cell).
    Cut { access: Inferable },
    /// The cut of a token of a record through an instance of `Divisible`,
    /// into the token at each field in the program (`language/tokens.md`,
    /// Cutting and mending); through one of `Shelled`, the cut of a token
    /// of the instance's family as of an access, its pieces and its shell
    /// of that family.
    CutThrough {
        instance: Inferable,
        token: Inferable,
    },
    /// The mend of a token of a record by field, of its type, from the
    /// shell of a cut and a piece for each field the cut gives, in order.
    Mend { shell: Inferable, pieces: I },
    /// The mend of a token of a record through an instance of
    /// `Divisible`, from the token at each field in the program, in order.
    MendThrough { instance: Inferable, pieces: I },
    /// The values of an array where code runs, of its type, `Array(T, n)`
    /// written out: its value is the list of `.Initialized` of each item,
    /// a list of the type of its cells, `List(Content(T))` written out
    /// (`language/memory.md`, Arrays).
    Array { cells_type: Term, items: C },
    /// The values of an array where code runs that repeats one item, taken
    /// `n` times, `n` a closed number, as `Array`.
    RepeatedArray { cells_type: Term, item: Term },
    /// A list of cells where an array is expected, seen at its type,
    /// `Array(T, n)` written out: the cells, a `List(Content(T))`, the
    /// proof of their length, and the mention of `array_length` that
    /// states it at `T` and `n` (`language/memory.md`, The length of a
    /// content). Its value is that of the cells.
    Sized {
        cells: Inferable,
        proof: Term,
        statement: Inferable,
    },
    /// The address of a cell of a some-type `S` viewed at values of the
    /// binders it leaves out, each erased (`language/memory.md`, Views):
    /// its type is `Pointer` of the value's type at them. An address
    /// grants nothing: only a move of a view makes a token at it.
    View { address: Inferable, values: I },
    /// A move of a view: a token of a cell of a some-type taken at its
    /// view, `into` it, or back. Its type is the access it gives
    /// (`language/memory.md`, Views).
    Viewed { into: bool, token: Inferable },
    /// The value in a cell, read for its tag by a `match` on its address
    /// (`language/syntax.md`, A `match` on an address): a token at the
    /// cell, an access or a shell whose content is `.Initialized(value)`,
    /// which it looks at and does not take, and the value, erased, which
    /// is its value. Its type is the cell's.
    Tag { token: Inferable, value: Inferable },
}

/// A primitive as whoever writes one gives it to the builder
/// (`TermBuilder::primitive`), its lists slices.
pub type WrittenPrimitive<'a> = Primitive<&'a [Inferable], &'a [Term]>;

impl<I, C> Primitive<I, C>
where
    I: IntoIterator,
    I::Item: std::borrow::Borrow<Inferable>,
    C: IntoIterator,
    C::Item: std::borrow::Borrow<Term>,
{
    /// The same primitive with its lists in vectors of its own, apart
    /// from the store it was read from. O(the parts).
    pub fn owned(self) -> Primitive<Vec<Inferable>, Vec<Term>> {
        use std::borrow::Borrow;
        let inferred = |list: I| list.into_iter().map(|each| *each.borrow()).collect();
        match self {
            Self::FieldAddress {
                constructor,
                field,
                address,
            } => Primitive::FieldAddress {
                constructor,
                field,
                address,
            },
            Self::Cut { access } => Primitive::Cut { access },
            Self::CutThrough { instance, token } => Primitive::CutThrough { instance, token },
            Self::Mend { shell, pieces } => Primitive::Mend {
                shell,
                pieces: inferred(pieces),
            },
            Self::MendThrough { instance, pieces } => Primitive::MendThrough {
                instance,
                pieces: inferred(pieces),
            },
            Self::Array { cells_type, items } => Primitive::Array {
                cells_type,
                items: items.into_iter().map(|each| *each.borrow()).collect(),
            },
            Self::RepeatedArray { cells_type, item } => {
                Primitive::RepeatedArray { cells_type, item }
            }
            Self::Sized {
                cells,
                proof,
                statement,
            } => Primitive::Sized {
                cells,
                proof,
                statement,
            },
            Self::View { address, values } => Primitive::View {
                address,
                values: inferred(values),
            },
            Self::Viewed { into, token } => Primitive::Viewed { into, token },
            Self::Tag { token, value } => Primitive::Tag { token, value },
        }
    }

    /// Each part, in the order a node holds them (`store.rs`): the order
    /// of the fields of its variant, a list in its order. O(the parts).
    pub fn parts(self, mut part: impl FnMut(Term)) {
        use std::borrow::Borrow;
        match self {
            Self::FieldAddress { address: one, .. }
            | Self::Cut { access: one }
            | Self::Viewed { token: one, .. } => part(one.term()),
            Self::CutThrough {
                instance: first,
                token: second,
            }
            | Self::Tag {
                token: first,
                value: second,
            } => {
                part(first.term());
                part(second.term());
            }
            Self::Mend {
                shell: first,
                pieces: list,
            }
            | Self::MendThrough {
                instance: first,
                pieces: list,
            }
            | Self::View {
                address: first,
                values: list,
            } => {
                part(first.term());
                for each in list {
                    part(each.borrow().term());
                }
            }
            Self::Array { cells_type, items } => {
                part(cells_type);
                for item in items {
                    part(*item.borrow());
                }
            }
            Self::RepeatedArray { cells_type, item } => {
                part(cells_type);
                part(item);
            }
            Self::Sized {
                cells,
                proof,
                statement,
            } => {
                part(cells.term());
                part(proof);
                part(statement.term());
            }
        }
    }
}

/// A function of a list the rules read by the count of a repeat
/// (`Known::ListFunction`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ListFunction {
    Replicate,
    Take,
    Drop,
    Length,
}

/// An operation of a number system (`Known::Operation`), whatever the
/// system. A variant names a member beside the system where a rule
/// writes it: the sum the equations of a product are written with, the
/// `Unit` and the `Empty` an order of the `Natural` computes to, the
/// `Integer` a signed difference gives.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Operation {
    /// `a + b`.
    Sum,
    /// `a - b`: of the `Natural`, zero where `b` is above `a`, but where
    /// a third binder holds the proof that `b <= a`; of a fraction type
    /// with no sign, given that `b` is below `a`.
    Difference,
    /// `a - b` of two `Natural`, an `integer`.
    SignedDifference { integer: Target },
    /// `-x`.
    Negation,
    /// `a · b`, with the `sum` of the system.
    Product { sum: Target },
    /// `x / 2`: of the `Natural`, rounded down.
    Half,
    /// `a / b`: of the `Natural`, rounded down, and 0 by zero; of the
    /// `Integer`, rounded towards zero, and 0 by zero; of a fraction
    /// type, exact, and of one with a sign owing `b` not zero, a third
    /// binder.
    Quotient,
    /// What `a / b` leaves: of the `Natural`, `a` by zero; of the
    /// `Integer`, of the sign of `a`.
    Remainder,
    /// `x / m` of the `Integer` by a `Natural`, rounded down.
    FlooredQuotient,
    /// What `x / m` rounded down leaves, a `Natural`.
    Modulo,
    /// The lesser of two values.
    Minimum,
    /// The greater of two values.
    Maximum,
    /// `1 / x` of a fraction type.
    Inverse,
    /// Two to the power `w`, by `sum`.
    PowerOfTwo { sum: Target },
    /// The quotients counted by a division that takes one unit of its
    /// dividend a step (`library/prelude.lus`, `quotient_count`).
    QuotientCount,
    /// What is left of the countdown of that division.
    RemainderCount,
    /// `a <= b`, a proposition: of the `Natural`, `unit` or `empty`.
    LessOrEqual { unit: Target, empty: Target },
    /// `a < b`, a proposition.
    Less,
}

impl Operation {
    /// The same operation with each member it names renamed.
    #[must_use]
    fn renamed(self, mut target: impl FnMut(Target) -> Target) -> Self {
        match self {
            Self::SignedDifference { integer } => Self::SignedDifference {
                integer: target(integer),
            },
            Self::Product { sum } => Self::Product { sum: target(sum) },
            Self::PowerOfTwo { sum } => Self::PowerOfTwo { sum: target(sum) },
            Self::LessOrEqual { unit, empty } => Self::LessOrEqual {
                unit: target(unit),
                empty: target(empty),
            },
            Self::Sum
            | Self::Difference
            | Self::Negation
            | Self::Half
            | Self::Quotient
            | Self::Remainder
            | Self::FlooredQuotient
            | Self::Modulo
            | Self::Minimum
            | Self::Maximum
            | Self::Inverse
            | Self::QuotientCount
            | Self::RemainderCount
            | Self::Less => self,
        }
    }
}

/// The number of a literal (`Known::NumberOf`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NumberOf {
    /// The number of an unsigned integer of the fixed former `fixed`.
    Natural { fixed: Target },
    /// The number of an integer of a fixed sign and width.
    Integer { fixed: Target },
    /// The number the bits of a float spell, `bits_of` of `floats.lus`, a
    /// declared function of a precision and a float: the bits of a float
    /// literal (`luminus_rules`, `floats.rs`).
    Bits,
}

impl NumberOf {
    /// The same number with each member it names renamed.
    #[must_use]
    fn renamed(self, mut target: impl FnMut(Target) -> Target) -> Self {
        match self {
            Self::Natural { fixed } => Self::Natural {
                fixed: target(fixed),
            },
            Self::Integer { fixed } => Self::Integer {
                fixed: target(fixed),
            },
            Self::Bits => self,
        }
    }
}

/// The width of a tag `#[tag(W)]` fixes: one of the four unsigned
/// integers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum TagWidth {
    U8,
    U16,
    U32,
    U64,
}

impl TagWidth {
    /// Its bytes.
    #[must_use]
    pub const fn bytes(self) -> u8 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}
