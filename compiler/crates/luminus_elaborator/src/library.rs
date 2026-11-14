//! The names of the library that the compiler knows, and the one lookup
//! of each.
//!
//! The compiler reads some members of the library by their name: the
//! names the rules know (`definition.rs`, `state_known`), what an
//! operator, a literal or a trait of the table stands for
//! (`operators.rs`, `literals.rs`), and what the checker writes itself,
//! as `Equal`. Each is a variant of `Name`, and its spelling is written
//! once, in the table below: a member of the library renamed is one line
//! here, and every reader finds it or none does.
//!
//! A name is looked up in the file itself where the file is one of the
//! library that knows (its `Header`), and in the modules of the library
//! always in scope otherwise, whatever they export (`stands`).
//!
//! Time: O(1) for a lookup, one probe of the names of a file or of a
//! module for each module of the library in scope.

use std::sync::Arc;

use luminus_terms::{Block, Member};

use crate::elaboration::Elaboration;
use crate::names::Stands;

macro_rules! names {
    ($($variant:ident = $spelling:literal,)*) => {
        /// A name of the library the compiler knows.
        #[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
        pub(crate) enum Name {
            $($variant,)*
        }

        impl Name {
            /// How the library writes it.
            pub(crate) fn spelling(self) -> &'static str {
                match self {
                    $(Self::$variant => $spelling,)*
                }
            }

            /// The name a spelling is, where the compiler knows one.
            pub(crate) fn of_spelling(text: &str) -> Option<Self> {
                match text {
                    $($spelling => Some(Self::$variant),)*
                    _ => None,
                }
            }
        }
    };
}

names! {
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
    NamedPiece = "Piece",
    Option = "Option",
    // What `main` is (`language/library.md`, `main`).
    Effects = "Effects",
    Event = "Event",
    Exited = "Exited",
    Result = "Result",
    Access = "Access",
    Mask = "Mask",
    Trade = "Trade",
    Invariant = "Invariant",
    // The formers of the backend's table, which `layout` reads
    // (`language/compilation.md`, Layout), and `layout` itself.
    Pointer = "Pointer",
    Byte = "Byte",
    Unaligned = "Unaligned",
    Float = "Float",
    LayoutOf = "layout",
    // A read and a write of a cell (`language/memory.md`).
    Allocate = "allocate",
    Read = "read",
    MoveOut = "move_out",
    Write = "write",
    // The number of an address, and `==` and `!=` on two.
    AddressOf = "address",
    DecideAddressEqual = "decide_address_equal",
    DecideAddressNotEqual = "decide_address_not_equal",
    // The facts the checker states of the number of a fixed integer.
    UnsignedValueIsBelowPowerOfTwo = "unsigned_value_is_below_power_of_two",
    IntegerRangeLow = "integer_range_low",
    IntegerRangeHigh = "integer_range_high",
    IntegerNatural = "integer_natural",
    // The facts the checker makes of two values of a fixed integer type.
    DifferingUnsigned = "differing_unsigned_have_differing_naturals",
    DifferingValues = "differing_values_have_differing_integers",
    NotDifferingUnsigned = "not_differing_unsigned_are_equal_naturals",
    NotDifferingValues = "not_differing_values_are_equal_integers",
    EqualUnsigned = "equal_unsigned_have_equal_naturals",
    EqualValues = "equal_values_have_equal_integers",
    // The lemmas a proof of decided equality is written with.
    Symmetry = "symmetry",
    Transitivity = "transitivity",
    Congruence = "congruence",
    // What the checker writes for a form of the language.
    Not = "Not",
    // What a cell holds, and its full form (`language/memory.md`).
    Content = "Content",
    ArrayLength = "array_length",
    // The cell of a local with an address (`language/memory.md`).
    Frame = "Frame",
    FrameCell = "cell",
    Held = "held",
    EndCell = "end_cell",
    Forget = "forget",
    SplitPart = "split_part",
    JoinPart = "join_part",
    Thaw = "thaw",
    Freeze = "freeze",
    Text = "Text",
    TextOf = "text_of",
    TextAddress = "text_address",
    TextFrozen = "text_frozen",
    ConstantAddress = "constant_address",
    ConstantFrozen = "constant_frozen",
    ReadAt = "read_at",
    MoveOutAt = "move_out_at",
    WriteAt = "write_at",
    IndexOf = "index",
    AtCell = "at_cell",
    Full = "Full",
    Filled = "Filled",
    DecideNot = "decide_not",
    Accessible = "Accessible",
    EveryNaturalIsAccessible = "every_natural_is_accessible",
    NaturalFirstPairsAreAccessible = "natural_first_pairs_are_accessible",
    Length = "length",
    // The lists of the cells of an array, and the steps of their
    // lengths (`language/proofs.md`, Contents).
    Append = "append",
    Take = "take",
    Drop = "drop",
    Update = "update",
    Contents = "contents",
    ContentAt = "content_at",
    LengthOfAppend = "length_of_append_is_sum_of_lengths",
    LengthOfReplicate = "length_of_replicate_is_count",
    LengthOfTake = "length_of_take_is_minimum",
    LengthOfDrop = "length_of_drop_is_difference",
    UpdateKeepsLength = "update_keeps_length",
    ContentsKeepLength = "contents_keep_length",
    // What `Full` and `Filled` are shown by (`language/proofs.md`, `Filled`).
    FilledCells = "FilledCells",
    Solid = "Solid",
    ContentOfFilledCellsIsFull = "content_of_filled_cells_is_full",
    PrependKeepsCellsFilled = "prepend_keeps_cells_filled",
    AppendKeepsCellsFilled = "append_keeps_cells_filled",
    ReplicateOfFilledIsFilled = "replicate_of_filled_is_filled",
    TakeKeepsCellsFilled = "take_keeps_cells_filled",
    DropKeepsCellsFilled = "drop_keeps_cells_filled",
    UpdateWithFilledKeepsCellsFilled = "update_with_filled_keeps_cells_filled",
    // The steps of a content (`language/proofs.md`, Contents).
    UpdateWritesItsIndex = "update_writes_its_index",
    UpdateKeepsOtherIndices = "update_keeps_other_indices",
    AppendKeepsLeftContents = "append_keeps_left_contents",
    AppendShiftsRightContents = "append_shifts_right_contents",
    EveryContentOfReplicateIsValue = "every_content_of_replicate_is_value",
    TakeKeepsContentsBelowCount = "take_keeps_contents_below_count",
    DropShiftsContentsByCount = "drop_shifts_contents_by_count",
    ContentsHoldInitializedElements = "contents_hold_initialized_elements",
    Lexicographic = "Lexicographic",
    Replicate = "replicate",
    // The operations at each number (`operators.rs`).
    NaturalDifference = "natural_difference",
    NaturalQuotient = "natural_quotient",
    NaturalRemainder = "natural_remainder",
    NaturalLess = "NaturalLess",
    IntegerSum = "integer_sum",
    IntegerNegation = "integer_negation",
    IntegerDifference = "integer_difference",
    IntegerProduct = "integer_product",
    IntegerQuotient = "integer_quotient",
    IntegerRemainder = "integer_remainder",
    IntegerLess = "IntegerLess",
    IntegerLessOrEqual = "IntegerLessOrEqual",
    FixedIntegerSum = "fixed_integer_sum",
    FixedIntegerDifference = "fixed_integer_difference",
    FixedIntegerProduct = "fixed_integer_product",
    FixedIntegerQuotient = "fixed_integer_quotient",
    FixedIntegerRemainder = "fixed_integer_remainder",
    FixedIntegerMinimum = "fixed_integer_minimum",
    FixedIntegerMaximum = "fixed_integer_maximum",
    FixedIntegerLess = "FixedIntegerLess",
    FixedIntegerLessOrEqual = "FixedIntegerLessOrEqual",
    PartFraction = "part_fraction",
    PartQuotient = "part_quotient",
    PartInverse = "part_inverse",
    PartSum = "part_sum",
    PartProduct = "part_product",
    PartLess = "PartLess",
    PartLessOrEqual = "PartLessOrEqual",
    // What decided arithmetic reads of a part and of a rational
    // (`luminus_kernel`, `reading.rs`, fractions).
    PartTop = "part_top",
    PartBottom = "part_bottom",
    PartHalf = "part_half",
    PartTopIsPositive = "part_top_is_positive",
    PartBottomIsPositive = "part_bottom_is_positive",
    PartFractionKeepsRatio = "part_fraction_keeps_ratio",
    PartsOfEqualCrossProductsAreEqual = "parts_of_equal_cross_products_are_equal",
    RationalTop = "rational_top",
    RationalBottom = "rational_bottom",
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
    DecideNaturalLess = "decide_natural_less",
    DecideNaturalLessOrEqual = "decide_natural_less_or_equal",
    DecideNaturalEqual = "decide_natural_equal",
    DecideIntegerLess = "decide_integer_less",
    DecideIntegerLessOrEqual = "decide_integer_less_or_equal",
    DecideIntegerEqual = "decide_integer_equal",
    DecideFixedIntegerLess = "decide_fixed_integer_less",
    DecideFixedIntegerLessOrEqual = "decide_fixed_integer_less_or_equal",
    DecideFixedIntegerEqual = "decide_fixed_integer_equal",
    DecideFixedIntegerNotEqual = "decide_fixed_integer_not_equal",
    DecidePartLess = "decide_part_less",
    DecidePartLessOrEqual = "decide_part_less_or_equal",
    DecidePartEqual = "decide_part_equal",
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
    Valid = "Valid",
    Kept = "Kept",
    BytesOfValidValue = "bytes_of_valid_value",
    ToBytes = "to_bytes",
    LengthOfBytesIsSize = "length_of_bytes_is_size",
    ToBytesReadsBack = "to_bytes_reads_back",
    Bounded = "Bounded",
    HeldBounded = "held_bounded",
    Number = "number",
    Piece = "piece",
    AddressAs = "address_as",
    ReadCellsMakeValidArray = "read_cells_make_valid_array",
    FromNumbers = "from_numbers",
    Numbers = "numbers",
    Whole = "whole",
    NumbersAtReadAsInteger = "numbers_at_read_as_integer",
    NumberAt = "number_at",
    NumberAtReadsAsByte = "number_at_reads_as_byte",
    NumbersReadAsInteger = "numbers_read_as_integer",
    PiecesOfRetypedAddressAreSame = "pieces_of_retyped_address_are_same",
    RetypedSmallerAddressKeepsBound = "retyped_smaller_address_keeps_bound",
    RetypedAddressIsBounded = "retyped_address_is_bounded",
    SizeOf = "size_of",
    BitsOf = "bits_of",
    FloatSum = "float_sum",
    FloatDifference = "float_difference",
    FloatProduct = "float_product",
    FloatQuotient = "float_quotient",
    Before = "Before",
    BeforeOrSame = "BeforeOrSame",
    Same = "Same",
    DecideBefore = "decide_before",
    DecideBeforeOrSame = "decide_before_or_same",
    DecideSame = "decide_same",
    DecideNotSame = "decide_not_same",
    // The traits of the table of instances (`language/tokens.md`).
    Order = "Order",
    DecidableOrder = "DecidableOrder",
    DecidableEquality = "DecidableEquality",
    Addition = "Addition",
    Subtraction = "Subtraction",
    Multiplication = "Multiplication",
    Division = "Division",
    Remainder = "Remainder",
    // The instances the table gives.
    OrderOfNatural = "order_of_natural",
    OrderOfInteger = "order_of_integer",
    AdditionOfNatural = "addition_of_natural",
    SubtractionOfNatural = "subtraction_of_natural",
    MultiplicationOfNatural = "multiplication_of_natural",
    DivisionOfNatural = "division_of_natural",
    RemainderOfNatural = "remainder_of_natural",
    AdditionOfInteger = "addition_of_integer",
    SubtractionOfInteger = "subtraction_of_integer",
    MultiplicationOfInteger = "multiplication_of_integer",
    DivisionOfInteger = "division_of_integer",
    RemainderOfInteger = "remainder_of_integer",
    OrderOfFixedInteger = "order_of_fixed_integer",
    DecidableOrderOfFixedInteger = "decidable_order_of_fixed_integer",
    DecidableEqualityOfFixedInteger = "decidable_equality_of_fixed_integer",
    AdditionOfFixedInteger = "addition_of_fixed_integer",
    SubtractionOfFixedInteger = "subtraction_of_fixed_integer",
    MultiplicationOfFixedInteger = "multiplication_of_fixed_integer",
    DivisionOfFixedInteger = "division_of_fixed_integer",
    RemainderOfFixedInteger = "remainder_of_fixed_integer",
    OrderOfPart = "order_of_part",
    AdditionOfPart = "addition_of_part",
    MultiplicationOfPart = "multiplication_of_part",
    DivisionOfPart = "division_of_part",
    AdditionOfRational = "addition_of_rational",
    SubtractionOfRational = "subtraction_of_rational",
    MultiplicationOfRational = "multiplication_of_rational",
    DivisionOfRational = "division_of_rational",
    AdditionOfFloat = "addition_of_float",
    SubtractionOfFloat = "subtraction_of_float",
    MultiplicationOfFloat = "multiplication_of_float",
    DivisionOfFloat = "division_of_float",
    // The function of each operation, which reads an instance of its
    // trait.
    Less = "Less",
    LessOrEqual = "LessOrEqual",
    Minimum = "minimum",
    Maximum = "maximum",
    SumOf = "sum",
    DifferenceOf = "difference",
    ProductOf = "product",
    QuotientOf = "quotient",
    RemainderOf = "remainder",
}

impl<'s> Elaboration<'s> {
    /// What a name of the library stands for where the walk stands: the
    /// declaration of an earlier statement of the file, where the file
    /// is one of the library that knows, and the member of a module of
    /// the library always in scope otherwise, whatever it exports. None
    /// where the run has no such name. `before` keeps, of the file, the
    /// statements before that one.
    pub(crate) fn library_name(&mut self, name: Name, before: Option<u32>) -> Option<&'s Stands> {
        let names = self.names;
        let spelling = name.spelling();
        if names.header.knows
            && let Some(named) = names.entries.get(spelling)
            && before.is_none_or(|before| named.statement < before)
        {
            return Some(&named.stands);
        }
        names
            .header
            .bare
            .iter()
            .filter(|module| module.knows())
            .find_map(|module| self.known_field(module, spelling))
    }

    /// The block and the member a name of the library is in the module
    /// of a block of the library, `home` its address, whether or not the
    /// module exports it, and where that module has none, where the walk
    /// stands (`library_name`): the names of a number whose type is of a
    /// module that is not always in scope, as `Part`.
    pub(crate) fn library_member_in(
        &mut self,
        name: Name,
        home: usize,
    ) -> Option<(&'s Arc<Block>, Member)> {
        let program: &'s crate::names::Program = self.program;
        let found = program
            .home(home)
            .and_then(|module| self.known_field(module, name.spelling()));
        match found {
            Some(Stands::Member(block, member)) => Some((block, *member)),
            _ => self.library_member(name, None),
        }
    }

    /// The block and the member a name of a module of the library not
    /// always in scope is: of the file itself where the file is one of
    /// the library that knows, or of that module where the file reaches
    /// it, directly or through a module it reaches, whatever it exports.
    pub(crate) fn library_member_of(
        &mut self,
        module: crate::names::LibraryModule,
        name: Name,
        before: Option<u32>,
    ) -> Option<(&'s Arc<Block>, Member)> {
        if let Some(found) = self.library_member(name, before) {
            return Some(found);
        }
        let names: &'s crate::names::Names = self.names;
        match names
            .library_below(module)
            .and_then(|module| self.known_field(module, name.spelling()))
        {
            Some(Stands::Member(block, member)) => Some((block, *member)),
            _ => None,
        }
    }

    /// The block and the member a name of the library is, where it is
    /// one.
    pub(crate) fn library_member(
        &mut self,
        name: Name,
        before: Option<u32>,
    ) -> Option<(&'s Arc<Block>, Member)> {
        match self.library_name(name, before)? {
            Stands::Member(block, member) => Some((block, *member)),
            _ => None,
        }
    }
}
