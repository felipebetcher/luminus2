//! The operations of numbers the language reads by the traits of the
//! prelude: what a field of an instance holds (`Held`, `HELD`), what an
//! operator stands for (`Operation`, `Relation`) and the function of the
//! prelude that is each operation (`FUNCTIONS`). Which member of the run
//! is an operation is a fact of the run, read where the block of each
//! instance ends (`CheckedBlock::operations`, `Program::operation_of`),
//! which a message writes as its operator. Each lookup is O(the rows).

use crate::role_table::Role;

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
pub const HELD: [(Role, &str, Held); 16] = [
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
pub const FUNCTIONS: [(Operation, Role); 9] = [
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
    pub fn of_arithmetic(operator: luminus_abstract_syntax::Operator) -> Option<Self> {
        Some(match operator {
            luminus_abstract_syntax::Operator::Plus => Self::Sum,
            luminus_abstract_syntax::Operator::Minus => Self::Difference,
            luminus_abstract_syntax::Operator::Star => Self::Product,
            luminus_abstract_syntax::Operator::Slash => Self::Quotient,
            luminus_abstract_syntax::Operator::Percent => Self::Remainder,
            luminus_abstract_syntax::Operator::Less
            | luminus_abstract_syntax::Operator::LessEqual
            | luminus_abstract_syntax::Operator::Greater
            | luminus_abstract_syntax::Operator::GreaterEqual
            | luminus_abstract_syntax::Operator::EqualEqual
            | luminus_abstract_syntax::Operator::NotEqual => return None,
        })
    }

    /// Whether it is a comparison, whose value is a proposition.
    pub fn relation(self) -> Option<Relation> {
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
    pub fn trait_and_field(self) -> (Role, &'static str) {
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
    pub fn symbol(self) -> Option<&'static str> {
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
}
