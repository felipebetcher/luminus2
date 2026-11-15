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
//! Time: O(1) for a lookup. `declared` is O(the attributes of a file).

use std::collections::HashMap;
use std::sync::Arc;

use luminus_syntax::{Expression, Statement, StatementForm};
use luminus_terms::{Block, Member, Stating};

use crate::elaboration::Elaboration;
use crate::names::Stands;

macro_rules! roles {
    ($($variant:ident = $name:literal,)*) => {
        /// A role the compiler reads.
        #[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
        pub enum Role {
            $($variant,)*
        }

        impl Role {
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
    AtOffset = "at_offset",
    Outer = "outer",
    Retype = "retype",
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
    ContentsOfSolidTypeAreFilled = "contents_of_solid_type_are_filled",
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
        block: &Arc<Block>,
        member: Member,
    ) -> Option<Role> {
        let key = (stating, Arc::as_ptr(block) as usize, member);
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
