//! What the checker reads of the operations of numbers
//! (`luminus_names`, `operations.rs`): the operation a function of the
//! prelude is (`operation_of_member`), the numbers an operation is at
//! (`Domain`) and how the source spells it (`Spelling`). Each lookup is
//! O(the rows).

use luminus_names::operations::{FUNCTIONS, Operation};
use luminus_names::role_table::Role;

use crate::state::checker::CheckerState;
use luminus_rules::Numeric;
use luminus_syntax::TokenKind;

/// The operation a member of the library is the function of, where it
/// is one: the member `name` stands for in this file.
pub(crate) fn operation_of_member(
    run: &mut CheckerState<'_>,
    block: &std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
) -> Option<Operation> {
    FUNCTIONS.iter().find_map(|(operation, name)| {
        let (found, its) = run.role(*name)?;
        (std::sync::Arc::ptr_eq(found, block) && its == member).then_some(*operation)
    })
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
