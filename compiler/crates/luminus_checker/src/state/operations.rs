//! The operations of numbers the language reads by the traits of the
//! prelude: what a field of an instance holds (`Held`, `HELD`), what an
//! operator stands for (`Operation`, `Relation`) and the function of the
//! prelude that is each operation (`FUNCTIONS`), the numbers an operation
//! is at (`Domain`) and how the source spells it (`Spelling`). Data the walk writes
//! operators by, the search reads decisions by and a message prints
//! operators by (`report/printer.rs`). Each lookup is O(the rows).

use luminus_names::role_table::Role;

use crate::state::checker::CheckerState;
use luminus_rules::Numeric;
use luminus_syntax::TokenKind;

/// What a field of an instance holds that the language reads: an
/// operation, which an operator and the function of the operation are
/// written as; the decision of a comparison that runs, a field of
/// `DecidableOrder` or `DecidableEquality`; or the `ghost` decision of an
/// `Order`, for a type that has no decision that runs
/// (`language/tokens.md`, Operators).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Held {
    Operation(Operation),
    Decision(Relation),
    Ghost(Relation),
}

/// The trait whose field holds each: its role and the name of the field.
pub(crate) const HELD: [(Role, &str, Held); 16] = [
    (Role::Addition, "sum", Held::Operation(Operation::Sum)),
    (
        Role::Subtraction,
        "difference",
        Held::Operation(Operation::Difference),
    ),
    (
        Role::Multiplication,
        "product",
        Held::Operation(Operation::Product),
    ),
    (
        Role::Division,
        "quotient",
        Held::Operation(Operation::Quotient),
    ),
    (
        Role::Remainder,
        "remainder",
        Held::Operation(Operation::Remainder),
    ),
    (Role::Order, "Less", Held::Operation(Operation::Less)),
    (
        Role::Order,
        "LessOrEqual",
        Held::Operation(Operation::LessOrEqual),
    ),
    (Role::Order, "decide_less", Held::Ghost(Relation::Less)),
    (
        Role::Order,
        "decide_less_or_equal",
        Held::Ghost(Relation::LessOrEqual),
    ),
    (Role::Order, "decide_equal", Held::Ghost(Relation::Equal)),
    (Role::DecidableOrder, "less", Held::Decision(Relation::Less)),
    (
        Role::DecidableOrder,
        "less_or_equal",
        Held::Decision(Relation::LessOrEqual),
    ),
    (
        Role::DecidableOrder,
        "minimum",
        Held::Operation(Operation::Minimum),
    ),
    (
        Role::DecidableOrder,
        "maximum",
        Held::Operation(Operation::Maximum),
    ),
    (
        Role::DecidableEquality,
        "decide",
        Held::Decision(Relation::Equal),
    ),
    (
        Role::DecidableEquality,
        "differ",
        Held::Decision(Relation::NotEqual),
    ),
];

/// What a comparison says, once `>` and `>=` have swapped its operands.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Relation {
    Less,
    LessOrEqual,
    Equal,
    NotEqual,
}

/// An operation of a trait of the prelude: what an operator stands for,
/// and what the function of the prelude that reads an instance of the
/// trait is at a number of the table (`language/tokens.md`, A function
/// of a trait).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Operation {
    Sum,
    Difference,
    Product,
    Quotient,
    Remainder,
    Less,
    LessOrEqual,
    Minimum,
    Maximum,
}

/// The function of the prelude that is each operation over any
/// instance of its trait. One list, read both ways.
pub(crate) const FUNCTIONS: [(Operation, Role); 9] = [
    (Operation::Sum, Role::SumOf),
    (Operation::Difference, Role::DifferenceOf),
    (Operation::Product, Role::ProductOf),
    (Operation::Quotient, Role::QuotientOf),
    (Operation::Remainder, Role::RemainderOf),
    (Operation::Less, Role::Less),
    (Operation::LessOrEqual, Role::LessOrEqual),
    (Operation::Minimum, Role::Minimum),
    (Operation::Maximum, Role::Maximum),
];

impl Operation {
    /// The operation an operator of arithmetic stands for.
    pub(crate) fn of_arithmetic(operator: luminus_syntax::TokenKind) -> Option<Self> {
        Some(match operator {
            luminus_syntax::TokenKind::Plus => Self::Sum,
            luminus_syntax::TokenKind::Minus => Self::Difference,
            luminus_syntax::TokenKind::Star => Self::Product,
            luminus_syntax::TokenKind::Slash => Self::Quotient,
            luminus_syntax::TokenKind::Percent => Self::Remainder,
            _ => return None,
        })
    }

    /// Whether it is a comparison, whose value is a proposition.
    pub(crate) fn relation(self) -> Option<Relation> {
        match self {
            Self::Less => Some(Relation::Less),
            Self::LessOrEqual => Some(Relation::LessOrEqual),
            Self::Sum
            | Self::Difference
            | Self::Product
            | Self::Quotient
            | Self::Remainder
            | Self::Minimum
            | Self::Maximum => None,
        }
    }

    /// The trait of the table whose instance holds it, and the field
    /// that is the operation: one of arithmetic, whose operator stands
    /// for it at a type the table gives an instance (`language/tokens.md`,
    /// Operators). A comparison is the trait's order.
    pub(crate) fn trait_and_field(self) -> (Role, &'static str) {
        match self {
            Self::Sum => (Role::Addition, "sum"),
            Self::Difference => (Role::Subtraction, "difference"),
            Self::Product => (Role::Multiplication, "product"),
            Self::Quotient => (Role::Division, "quotient"),
            Self::Remainder => (Role::Remainder, "remainder"),
            Self::Less | Self::LessOrEqual | Self::Minimum | Self::Maximum => {
                (Role::DecidableOrder, "decide")
            }
        }
    }

    /// The operator written for it, where it has one.
    pub(crate) fn symbol(self) -> Option<&'static str> {
        match self {
            Self::Sum => Some("+"),
            Self::Difference => Some("-"),
            Self::Product => Some("*"),
            Self::Quotient => Some("/"),
            Self::Remainder => Some("%"),
            Self::Less => Some("<"),
            Self::LessOrEqual => Some("<="),
            Self::Minimum | Self::Maximum => None,
        }
    }

    /// The operation a member of the library is the function of, where
    /// it is one: the member `name` stands for in this file.
    pub(crate) fn of_member(
        run: &mut CheckerState<'_>,
        block: &std::sync::Arc<luminus_rules::terms::Block>,
        member: luminus_rules::terms::Member,
    ) -> Option<Self> {
        FUNCTIONS.iter().find_map(|(operation, name)| {
            let (found, its) = run.role(*name)?;
            (std::sync::Arc::ptr_eq(found, block) && its == member).then_some(*operation)
        })
    }
}

/// What the operands of an operation are: a number of the table. A
/// number added to the language is one more variant, and each table
/// below says what it gives there, matched with no catch-all.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Domain {
    Natural,
    Integer,
    /// Two integers of one fixed type.
    Machine,
    /// Two parts.
    Part,
    /// Two rationals.
    Rational,
    /// Two floats of one type.
    Float,
}

impl Domain {
    /// Whether an operator here is an external of the machine, which
    /// gives a tuple of its result and its equation.
    pub(crate) fn gives_tuple(self) -> bool {
        matches!(self, Self::Machine | Self::Float)
    }
}

impl Domain {
    /// The former of the numbers of the domain, the head of their type.
    pub(crate) fn former(self) -> Role {
        match self {
            Self::Natural => Role::Natural,
            Self::Integer => Role::Integer,
            Self::Machine => Role::FixedInteger,
            Self::Part => Role::Part,
            Self::Rational => Role::Rational,
            Self::Float => Role::Float,
        }
    }

    /// The domain of a number of a type, where the type is one of the
    /// table: `numeric` is what the type is to a number.
    pub(crate) fn of(numeric: Numeric) -> Option<Self> {
        match numeric {
            Numeric::Natural => Some(Self::Natural),
            Numeric::Integer => Some(Self::Integer),
            Numeric::Fixed { .. } => Some(Self::Machine),
            Numeric::Part => Some(Self::Part),
            Numeric::Rational => Some(Self::Rational),
            Numeric::Float { .. } => Some(Self::Float),
            Numeric::Other => None,
        }
    }
}

/// How an operator is said in an error.
pub(crate) fn form(operator: TokenKind) -> &'static str {
    match operator {
        TokenKind::Plus => "the operator `+`",
        TokenKind::Minus => "the operator `-`",
        TokenKind::Star => "the operator `*`",
        TokenKind::Slash => "the operator `/`",
        TokenKind::Percent => "the operator `%`",
        TokenKind::Less | TokenKind::Greater => "the comparison `<`",
        TokenKind::LessEqual | TokenKind::GreaterEqual => "the comparison `<=`",
        TokenKind::EqualEqual => "the comparison `==`",
        _ => "the comparison `!=`",
    }
}

/// How an operation is written in the source: by its operator, or by the
/// function of the prelude that reads an instance of its trait, a
/// member of the library.
#[derive(Clone, Copy)]
pub(crate) enum Spelling<'s> {
    Operator(TokenKind),
    Function(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
    ),
}

impl Spelling<'_> {
    /// How it is said in an error.
    pub(crate) fn form(self) -> &'static str {
        match self {
            Self::Operator(operator) => form(operator),
            Self::Function(..) => "the function of an operation",
        }
    }
}
