//! The codes: each error and each warning the compiler gives, once.
//!
//! A code never changes and is never used again. Its first digit is the
//! phase: 0 syntax, 1 names and modules, 2 types, 3 holes, 4 usage,
//! 5 recursion, 6 layout, 7 the kernel, 9 a limit or a fault of the
//! compiler. A row of the table below is a code: its name here, its number,
//! whether it is an error or a warning, what it names, and the sections of
//! `language/` that state its rule. Nothing else writes a code down.
//!
//! What a code is, is found by a binary search of the table, O(log codes).

use std::fmt;
use std::str::FromStr;

/// Whether a code refuses the program. A code is one of the two in every
/// case, so a diagnostic holds no severity of its own.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Severity {
    /// The program is refused.
    Error,
    /// The program is checked, built and run as written.
    Warning,
}

impl Severity {
    /// The word the text form and the JSON form write.
    #[must_use]
    pub fn word(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
        }
    }
}

/// What the table holds of one code.
struct Row {
    code: Code,
    severity: Severity,
    title: &'static str,
    rules: &'static [&'static str],
}

macro_rules! codes {
    ($($name:ident = $number:literal, $severity:ident, $title:literal, [$($rule:literal),*];)*) => {
        /// A code of the language. Its number is its discriminant.
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        #[repr(u16)]
        pub enum Code {
            $($name = $number,)*
        }

        /// The rows, in the order of their numbers.
        const TABLE: &[Row] = &[
            $(Row {
                code: Code::$name,
                severity: Severity::$severity,
                title: $title,
                rules: &[$($rule),*],
            },)*
        ];
    };
}

codes! {
    SyntaxError = 1, Error, "syntax error", ["syntax.md#grammar", "syntax.md#definitions", "syntax.md#inductive-types"];
    CharacterStartsNoToken = 2, Error, "a character that starts no token", ["syntax.md#grammar"];
    StringNotClosed = 3, Error, "a string not closed on the line it starts on", ["syntax.md#grammar"];
    UnknownEscape = 4, Error, "an unknown escape in a string", ["syntax.md#grammar"];
    StatementNotAllowedHere = 5, Error, "a statement that is not allowed here", ["syntax.md#grammar", "syntax.md#modules-and-visibility", "syntax.md#inductive-types"];
    PathReachesNoFile = 1002, Error, "a path from a root reaches no file", ["syntax.md#modules-and-visibility"];
    ModuleCycle = 1003, Error, "modules form a cycle", ["syntax.md#modules-and-visibility", "errors.md#what-a-run-reports", "tokens.md#traits-and-instances"];
    UnknownName = 1004, Error, "unknown name", ["syntax.md#modules-and-visibility", "library.md#roles"];
    NameNotPublic = 1005, Error, "a name is not `public`", ["syntax.md#modules-and-visibility", "tokens.md#private-constructors"];
    DeclarationWithoutDefinition = 1006, Error, "a forward declaration has no definition", ["syntax.md#definitions"];
    NameDefinedTwice = 1007, Error, "a name is defined twice, or bound twice by one pattern", ["syntax.md#definitions", "syntax.md#match", "syntax.md#modules-and-visibility", "tokens.md#traits-and-instances", "library.md#roles"];
    ModuleWhereValueIsAsked = 1010, Error, "a module or a root where a type or a value is asked", ["syntax.md#modules-and-visibility"];
    RootsClash = 1013, Error, "a root that is not a directory, two roots with one name, one directory under two names, or a name that is a file and a folder", ["syntax.md#modules-and-visibility", "errors.md#what-a-run-reports"];
    UnknownAttribute = 1014, Error, "an unknown attribute", ["syntax.md#definitions"];
    AttributeDoesNotFit = 1015, Error, "an attribute that does not fit where it stands", ["syntax.md#definitions", "library.md#roles", "tokens.md#traits-and-instances"];
    TypeMismatch = 2001, Error, "type mismatch", ["theory.md#conversion-and-equality", "proofs.md#equal-types", "memory.md#vectors", "syntax.md#definitions", "syntax.md#application", "syntax.md#blocks", "syntax.md#where-paths-meet", "theory.md#where-marks-are-written", "values.md#literals", "values.md#operators", "values.md#loop", "tokens.md#traits-and-instances"];
    CannotInfer = 2002, Error, "cannot infer", ["syntax.md#application", "syntax.md#tuple-types", "tokens.md#the-search-for-tokens", "values.md#literals", "values.md#operators"];
    UniverseCycle = 2006, Error, "universe levels form a cycle", ["theory.md#universes", "concurrency.md#invariants"];
    WrongNumberOfArguments = 2008, Error, "wrong number of arguments", ["syntax.md#application"];
    NoBinderOfThatName = 2009, Error, "no binder or field of that name", ["syntax.md#application", "syntax.md#match"];
    CallOfWhatIsNoFunction = 2010, Error, "a value that is not a function is called", ["syntax.md#application"];
    NoSuchField = 2011, Error, "a value has no such field", ["syntax.md#modules-and-visibility", "memory.md", "syntax.md#tuple-types", "values.md#loop", "syntax.md#grammar"];
    BlockHasNoValue = 2012, Error, "a block has no value, and one is expected here", ["syntax.md#blocks", "values.md#loop"];
    MatchOnTypeWithoutConstructors = 2013, Error, "a match on a value whose type has no constructors to look at", ["syntax.md#match"];
    ConstructorHasNoBranch = 2014, Error, "a constructor has no branch", ["syntax.md#match", "syntax.md#functions", "syntax.md#blocks"];
    IntegerLiteralDoesNotFit = 2015, Error, "an integer literal does not fit", ["values.md#literals"];
    OperatorCannotBeUsed = 2016, Error, "an operator cannot be used here", ["values.md#operators", "tokens.md#traits-and-instances"];
    BareType = 2017, Error, "a declaration writes bare `Type`", ["syntax.md#definitions"];
    MarkDoesNotFit = 2018, Error, "a mark that does not fit, or that changes a class where it cannot stand, or `constant` out of its place", ["theory.md#where-marks-are-written", "syntax.md#inductive-types", "values.md#constants-and-keys"];
    ClassArgumentDoesNotFit = 2019, Error, "a class argument does not fit", ["theory.md#where-marks-are-written", "theory.md#rules", "theory.md#the-class"];
    HoleInRuntimePosition = 2021, Error, "a hole in a runtime position", ["syntax.md#application"];
    DefaultDoesNotFit = 2022, Error, "a default on a binder the call cannot leave out, or an invariant of a loop that runs", ["syntax.md#application", "values.md#loop"];
    TupleTypeWhereValueIsExpected = 2023, Error, "a tuple type where a value is expected", ["syntax.md#tuple-types"];
    UnknownConstructor = 2024, Error, "an unknown constructor", ["syntax.md#application", "memory.md#a-cell-and-its-content"];
    ConstructorWithoutType = 2025, Error, "a constructor with nothing to give its type", ["syntax.md#application"];
    BlockHasValue = 2027, Error, "a block has a value, and none is expected here", ["syntax.md#blocks", "values.md#loop"];
    ConstantIsStuck = 2029, Error, "a `constant` is stuck", ["values.md#constants-and-keys", "memory.md#floats", "proofs.md#the-classical-module"];
    TermNotClosed = 2030, Error, "a key or a constant given a term that is not closed", ["values.md#constants-and-keys"];
    DeclaredValueNothingGives = 2031, Error, "a declared value that nothing can give", ["syntax.md#definitions"];
    ConstantWrittenOnUndecidedPath = 2034, Error, "a write to a constant on a path the checker does not decide", ["values.md#constants-and-keys"];
    ComputedValueCannotReachRuntime = 2035, Error, "a computed value that cannot reach runtime code", ["values.md#constants-and-keys"];
    TupleValueWhereTypeIsExpected = 2036, Error, "a tuple value where a type is expected", ["syntax.md#grammar", "syntax.md#tuple-types", "syntax.md#functions"];
    ParameterAndFieldShareName = 2037, Error, "a value parameter or an index and a field of a type share a name", ["syntax.md#inductive-types"];
    NotAPlace = 2038, Error, "`.pointer` or an index on what is no place", ["memory.md"];
    PartWrittenWithZero = 2039, Error, "a part written with a zero", ["values.md#literals"];
    WriteToTopLevelDefinition = 2040, Error, "a write to a top-level definition", ["syntax.md#blocks"];
    MainUsedAsValue = 2041, Error, "a call of `main`, `self` inside it, or its name as a value in code that runs", ["library.md#main"];
    DataTakenOutOfProof = 2045, Error, "data taken out of a proof", ["theory.md#rules"];
    FieldNotObjective = 2047, Error, "a field of a proposition is not objective", ["theory.md#rules"];
    LemmaIsNoRuleOfComputation = 2051, Error, "a lemma that states a rule is no rule of computation", ["theory.md#conversion-and-equality"];
    DefaultNoCallCanFind = 2053, Warning, "`= _` on a binder that no call can find", ["syntax.md#application"];
    EntryMissingOrGivenTwice = 2055, Error, "an entry is missing or given twice", ["syntax.md#application"];
    NamesOfPathsDisagree = 2056, Error, "the names of an or-pattern or of a row reached on two paths do not agree", ["syntax.md#match"];
    GhostBinderReadsAsCounted = 2057, Warning, "a binder held `ghost` that reads as counted: write `ghost`", ["theory.md#where-marks-are-written"];
    EntryOutOfOrder = 2058, Error, "an entry stands before one for a binder declared earlier", ["syntax.md#application", "syntax.md#match"];
    EntryWithoutName = 2059, Error, "an entry with no name where the callee runs", ["syntax.md#application", "syntax.md#match", "syntax.md#tuple-types"];
    ClassTakenApartWithoutBranch = 2060, Error, "a class of a quotient is taken apart into data where no branch shows it gives one value for related values", ["syntax.md#match"];
    ArithmeticHoleFails = 3001, Error, "an arithmetic hole fails", ["proofs.md#decided-arithmetic", "concurrency.md#atomics", "memory.md#the-length-of-a-content", "proofs.md#valid"];
    EqualityHoleFails = 3002, Error, "an equality hole fails", ["proofs.md#decided-equality", "memory.md#a-variant-in-a-cell", "proofs.md#valid", "tokens.md#the-search-for-tokens"];
    NoSizeFails = 3003, Error, "`NoSize` fails", ["proofs.md#no-size"];
    ValidFails = 3005, Error, "`Valid` or `Kept` fails", ["proofs.md#valid", "tokens.md#the-search-for-tokens"];
    DepthNotBelowLevel = 3006, Error, "the depth of a type is not below a level", ["proofs.md#depth"];
    ObjectiveFails = 3007, Error, "`Objective` fails", ["proofs.md#objective"];
    ArithmeticHoleNotDecided = 3008, Error, "an arithmetic hole is not decided", ["proofs.md#decided-arithmetic"];
    UsageDoesNotMatchClass = 4001, Error, "usage of a binder does not match its class", ["theory.md#classes", "values.md#loop", "library.md#main", "syntax.md#functions", "syntax.md#match", "syntax.md#where-paths-meet", "theory.md#where-marks-are-written", "theory.md#rules", "values.md#literals"];
    ErasedDefinitionUsedAtRuntime = 4002, Error, "an erased definition is used at runtime", ["theory.md#where-marks-are-written"];
    MatchWithNothingToLookAt = 4003, Error, "a match that runs has nothing to look at", ["theory.md#rules", "proofs.md#the-classical-module"];
    CaptureOfRuntimeVariable = 4004, Error, "a lambda or a local function captures a runtime variable", ["syntax.md#functions"];
    ReadOfCellNotFull = 4005, Error, "a read of a cell that is not full", ["memory.md", "proofs.md#contents", "tokens.md#the-search-for-tokens"];
    CellCannotDie = 4006, Error, "a cell that cannot die", ["memory.md", "library.md#main", "library.md#the-stack"];
    AddressesNeitherSameNorApart = 4008, Error, "two addresses neither the same nor apart", ["tokens.md#the-search-for-tokens"];
    NoAccessHere = 4018, Error, "there is no access here", ["memory.md", "tokens.md#the-search-for-tokens"];
    AccessNotWhole = 4019, Error, "an access is not whole", ["memory.md", "tokens.md#the-search-for-tokens", "library.md#the-stack", "proofs.md#splits"];
    SeveralTokensAnswer = 4020, Error, "several tokens answer a request", ["tokens.md#the-search-for-tokens"];
    CallIsNoTerm = 4021, Error, "a call that is no term stands where nothing runs", ["theory.md#rules", "values.md#constants-and-keys"];
    TokensOpenedOutsideModule = 4022, Error, "a value that holds tokens is opened outside its module", ["tokens.md#the-search-for-tokens", "memory.md#the-cut", "syntax.md#modules-and-visibility"];
    TokensDifferWherePathsMeet = 4023, Error, "tokens differ where paths meet, or a loop cannot tell which token comes back", ["syntax.md#match", "values.md#loop", "tokens.md#the-search-for-tokens", "syntax.md#where-paths-meet"];
    StepInvariantDoesNotAdmit = 4024, Error, "a step that an open atomic invariant does not admit", ["concurrency.md#invariants"];
    OfItsThreadStored = 4025, Error, "a value of its thread is stored", ["concurrency.md#invariants"];
    CaptureOfFactNotObjective = 4028, Error, "a lambda captures a fact that is not objective", ["syntax.md#functions"];
    InstructionInvariantDoesNotAdmit = 4029, Error, "an instruction that a sequential invariant does not admit", ["concurrency.md#invariants"];
    ErasedWriteToOuterLocal = 4030, Error, "a write in an erased position to a local bound outside it", ["syntax.md#blocks"];
    FrameMarkOutOfPlace = 4031, Error, "the mark of a cell in the frame is taken where its cell does not end", ["memory.md"];
    RecursionNotStructural = 5001, Error, "recursion is not structural", ["syntax.md#termination"];
    LoopCallNotInTailPosition = 5002, Error, "a jump of a loop stands where it does not end a path", ["values.md#loop", "syntax.md#functions"];
    MayNotEndInErasedPosition = 5003, Error, "something that may not end is in an erased position", ["syntax.md#termination", "theory.md#rules"];
    NotStrictlyPositive = 5004, Error, "a type mentions itself where it is not strictly positive", ["syntax.md#inductive-types"];
    CannotProveItEnds = 5005, Error, "cannot prove that it ends", ["values.md#loop", "syntax.md#termination"];
    NoLayout = 6002, Error, "a runtime binder, or a call that needs a size, has no layout", ["compilation.md", "memory.md#arrays"];
    InstanceGrows = 6004, Error, "a definition of a cycle gives an instance binder an argument that grows from a binder it reaches again", ["values.md#constants-and-keys"];
    WrongMain = 6005, Error, "`main` has the wrong type, or the file has no `main`", ["library.md#main"];
    SymbolWithTwoTypes = 6006, Error, "an `external` symbol has two C types", ["compilation.md"];
    InstanceErasesBinderRead = 6008, Error, "an instance erases a binder the generic body reads", ["compilation.md"];
    ArrayCrossesByValue = 6010, Error, "an array crosses to C by value", ["compilation.md"];
    CodeAddressCrosses = 6011, Error, "a code address crosses to C", ["compilation.md"];
    PromotedArgument = 6013, Error, "a C function with `...` is given what C promotes there", ["compilation.md"];
    DeclaredFunctionAsValue = 6014, Error, "a declared C function is used as a function value", ["compilation.md"];
    VectorCrosses = 6015, Error, "a vector of other than 8 or 16 bytes crosses to C", ["compilation.md"];
    KernelRefuses = 7001, Error, "the kernel refuses a definition the checker accepted, a defect of the compiler", ["README.md#principle", "README.md#what-is-trusted", "errors.md#limits"];
    BudgetPassed = 9002, Error, "a budget of the run is passed", ["errors.md#limits", "errors.md"];
    CompilerFault = 9003, Error, "a fault of the compiler", ["errors.md#errors"];
    NotBuiltYet = 9004, Error, "a form the compiler does not build yet", ["errors.md#errors"];
    ConstantCutShort = 9005, Error, "the evaluation of a `constant` was cut short", ["values.md#constants-and-keys"];
}

impl Code {
    /// Every code, in the order of their numbers.
    pub fn all() -> impl ExactSizeIterator<Item = Self> {
        TABLE.iter().map(|row| row.code)
    }

    /// The number of the code: 1 for LUS0001.
    #[must_use]
    pub fn number(self) -> u16 {
        self as u16
    }

    /// The code of a number, where there is one.
    #[must_use]
    pub fn from_number(number: u16) -> Option<Self> {
        TABLE
            .binary_search_by_key(&number, |row| row.code.number())
            .ok()
            .map(|index| TABLE[index].code)
    }

    fn row(self) -> &'static Row {
        let index = TABLE
            .binary_search_by_key(&self.number(), |row| row.code.number())
            .expect("the table holds every code");
        &TABLE[index]
    }

    /// Whether the code is an error or a warning.
    #[must_use]
    pub fn severity(self) -> Severity {
        self.row().severity
    }

    /// What the code names, in a few words.
    #[must_use]
    pub fn title(self) -> &'static str {
        self.row().title
    }

    /// The sections that state the rule, each a file of `language/` and
    /// the heading in it: `syntax.md#grammar`.
    #[must_use]
    pub fn rules(self) -> &'static [&'static str] {
        self.row().rules
    }
}

/// `LUS0001`.
impl fmt::Display for Code {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "LUS{:04}", self.number())
    }
}

/// A text that is no code: not `LUS` and four digits, or a number no code
/// has.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NoSuchCode;

/// A code is written as its number.
impl luminus_structures::OnDisk for Code {
    fn write(&self, out: &mut luminus_structures::ByteWriter) {
        self.number().write(out);
    }
    fn read(
        input: &mut luminus_structures::ByteReader<'_>,
    ) -> Result<Self, luminus_structures::Damaged> {
        Code::from_number(u16::read(input)?)
            .ok_or(luminus_structures::Damaged("a code no table has"))
    }
}

impl FromStr for Code {
    type Err = NoSuchCode;

    fn from_str(text: &str) -> Result<Self, NoSuchCode> {
        let digits = text.strip_prefix("LUS").ok_or(NoSuchCode)?;
        if digits.len() != 4 || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(NoSuchCode);
        }
        let number = digits.parse().map_err(|_| NoSuchCode)?;
        Self::from_number(number).ok_or(NoSuchCode)
    }
}
