//! Operators and the table of instances (`language/values.md`,
//! Operators; `language/tokens.md`, Traits and instances): each operator
//! is sugar for a name of the library, and so is each operation of a
//! trait of the prelude at a number. This module is the one place that
//! says which.
//!
//! **The tables.** An operator is an `Operation`, and so is the function
//! of the prelude that reads an instance of its trait (`Less`,
//! `minimum`, `sum`, …). `row` gives the definition an operation is at a
//! `Domain`, a number of the table: what the instance the table gives
//! there holds. `instance` gives that instance, a member of the library
//! applied to the keys of the type of the number. `decision` gives the
//! function that decides a comparison where it is no proposition. Each
//! is matched on the domain with no catch-all, so a number added to the
//! language is one row in each. A name is a variant of `Name`
//! (`library.rs`), looked up among the modules of the library always in
//! scope, whatever they export, and LUS1004, naming the form, where the
//! run has none. The call is then written as any call (`expression.rs`,
//! `call_written`): what the function owes is a binder the call leaves
//! out, which the end of the statement fills.
//!
//! **A function of an operation.** A call of `Less`, `minimum` or another
//! function of an operation whose entries are its two operands alone is
//! read as its operator is, and is the row at the number of its operands
//! (`operation_called`): `Less(i, count)` is `i < count`, and
//! `minimum(a, b)` at an integer type is the instruction, with its
//! equation. At a type the table gives no instance, it is the call of the
//! function, its instance given or filled at the end of its statement.
//! Standing unapplied, the name is the row too (`expression.rs`,
//! `unapplied`).
//!
//! **The stage of instances.** At the end of a statement, an unknown for
//! a binder whose type is a trait of the table at a number of it is
//! solved with the instance (`from_table`, from `unify.rs`), and again at
//! the end of the definition where the number was open then. The table
//! is a function of the trait and of the head of the number, so two
//! fillings at one type give one term, and one copy of what reads it.
//! There is no search and no coherence to check: two instances at one
//! type are two values, and the call says which. The kernel is shown the
//! instance as the argument it is, and checks it as any argument; a
//! trait a program declares is never filled.
//!
//! **What an operator is.** An operator of arithmetic is the function
//! of the `Natural` or of the `Integer` where that type is expected, or
//! where nothing is expected and an operand is of one; anywhere else it
//! is the machine's, on two integers of one fixed type. Where no
//! operand has a type of its own and nothing is expected, the numbers
//! are of the `Natural` where nothing runs. A comparison is a
//! proposition where a sort is expected, and decides it anywhere else.
//! The operands of a proposition over numbers meet in the `Integer`
//! where one is an `Integer` or a signed word among numbers, and in the
//! `Natural` otherwise: a word is read by `natural` or `integer`, and a
//! `Natural` beside an `Integer` by `.NonNegative`.
//!
//! **The machine's.** The external of an operator of the machine gives a
//! tuple, the result and its equation. The call is bound in front of
//! its statement and the operator is the first field of that name, so
//! the equation is a field of a name in scope (Hoisting); where nothing
//! runs, and in what the checker computes, the top level among it, it
//! stands in place, and where code runs and no statement stands to take
//! it, it is LUS2016. A tuple pattern on the operator names
//! both fields.
//!
//! Not read yet: the operators on floats and on addresses, the rows and
//! the instances at a `Part` and at the floats, whose domains come with
//! `memory.lus` and `floats.lus`, and `!=` deciding two numbers, which
//! goes through `decide_not`.
//!
//! Time: O(1) beside the walk of the operands and the rule of the call;
//! a row and an instance are each one match and one lookup of a name,
//! whatever the program holds.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Expected, Numeric, Shape, Standing, Typed, Value};
use luminus_syntax::{Expression, Node, Operands, TokenKind};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{
    Operand, call_written, check_against, checked, construct_numbered, field_written, not_read,
    walked,
};
use crate::library::Name;
use crate::literals::library;

/// What the operands of an operation are: a number of the table. A
/// number added to the language is one more variant, and each table
/// below says what it gives there, matched with no catch-all.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Domain {
    Natural,
    Integer,
    /// Two integers of one fixed type.
    Machine,
}

impl Domain {
    /// The domain of a number, where its type is one of the table.
    pub(crate) fn of(numeric: Numeric) -> Option<Self> {
        match numeric {
            Numeric::Natural => Some(Self::Natural),
            Numeric::Integer => Some(Self::Integer),
            Numeric::Fixed { .. } => Some(Self::Machine),
            Numeric::Other => None,
        }
    }
}

/// How an operation is read where nothing is expected of it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Read {
    /// As a value.
    Value,
    /// Where a type is written: a comparison is its proposition.
    Type,
    /// By a tuple pattern: an operator of the machine is its result and
    /// its equation, the whole tuple its external gives.
    Whole,
}

/// What a comparison says, once `>` and `>=` have swapped its operands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Relation {
    Less,
    LessOrEqual,
    Equal,
    NotEqual,
}

/// An operation of a trait of the prelude: what an operator stands for,
/// and what the function of the prelude that reads an instance of the
/// trait is at a number of the table (`language/tokens.md`, A function
/// of a trait).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Operation {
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
const FUNCTIONS: [(Operation, Name); 9] = [
    (Operation::Sum, Name::SumOf),
    (Operation::Difference, Name::DifferenceOf),
    (Operation::Product, Name::ProductOf),
    (Operation::Quotient, Name::QuotientOf),
    (Operation::Remainder, Name::RemainderOf),
    (Operation::Less, Name::Less),
    (Operation::LessOrEqual, Name::LessOrEqual),
    (Operation::Minimum, Name::Minimum),
    (Operation::Maximum, Name::Maximum),
];

impl Operation {
    /// The operation an operator of arithmetic stands for.
    fn of_arithmetic(operator: TokenKind) -> Option<Self> {
        Some(match operator {
            TokenKind::Plus => Self::Sum,
            TokenKind::Minus => Self::Difference,
            TokenKind::Star => Self::Product,
            TokenKind::Slash => Self::Quotient,
            TokenKind::Percent => Self::Remainder,
            _ => return None,
        })
    }

    /// Whether it is a comparison, whose value is a proposition.
    fn relation(self) -> Option<Relation> {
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

    /// The operation a member of the library is the function of, where
    /// it is one: the member `name` stands for in this file.
    pub(crate) fn of_member(
        check: &mut Ck<'_>,
        block: &std::sync::Arc<luminus_terms::Block>,
        member: luminus_terms::Member,
    ) -> Option<Self> {
        FUNCTIONS.iter().find_map(|(operation, name)| {
            let (found, its) = check.run_mut().library_member(*name, None)?;
            (std::sync::Arc::ptr_eq(found, block) && its == member).then_some(*operation)
        })
    }
}

/// The definition an operation is at a number: what the instance of its
/// trait that the table gives holds there (`language/tokens.md`, The
/// table). None where the table gives that number no such instance.
fn row(operation: Operation, domain: Domain) -> Option<Name> {
    match domain {
        Domain::Natural => match operation {
            Operation::Sum => Some(Name::NaturalSum),
            Operation::Difference => Some(Name::NaturalDifference),
            Operation::Product => Some(Name::NaturalProduct),
            Operation::Quotient => Some(Name::NaturalQuotient),
            Operation::Remainder => Some(Name::NaturalRemainder),
            Operation::Less => Some(Name::NaturalLess),
            Operation::LessOrEqual => Some(Name::NaturalLessOrEqual),
            Operation::Minimum | Operation::Maximum => None,
        },
        Domain::Integer => match operation {
            Operation::Sum => Some(Name::IntegerSum),
            Operation::Difference => Some(Name::IntegerDifference),
            Operation::Product => Some(Name::IntegerProduct),
            Operation::Quotient => Some(Name::IntegerQuotient),
            Operation::Remainder => Some(Name::IntegerRemainder),
            Operation::Less => Some(Name::IntegerLess),
            Operation::LessOrEqual => Some(Name::IntegerLessOrEqual),
            Operation::Minimum | Operation::Maximum => None,
        },
        Domain::Machine => Some(match operation {
            Operation::Sum => Name::FixedIntegerSum,
            Operation::Difference => Name::FixedIntegerDifference,
            Operation::Product => Name::FixedIntegerProduct,
            Operation::Quotient => Name::FixedIntegerQuotient,
            Operation::Remainder => Name::FixedIntegerRemainder,
            Operation::Less => Name::FixedIntegerLess,
            Operation::LessOrEqual => Name::FixedIntegerLessOrEqual,
            Operation::Minimum => Name::FixedIntegerMinimum,
            Operation::Maximum => Name::FixedIntegerMaximum,
        }),
    }
}

/// The definition an operation is where its operands are of a type,
/// where the table gives that type the operation; none for any other
/// type.
pub(crate) fn at_number(
    check: &mut Ck<'_>,
    operation: Operation,
    operand: Value<Unknown>,
) -> Elab<Option<Name>> {
    Ok(Domain::of(check.numeric(operand)?).and_then(|domain| row(operation, domain)))
}

/// A trait of the table of instances (`language/tokens.md`, The table).
/// A trait a program declares is none of these.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Trait {
    Order,
    DecidableOrder,
    DecidableEquality,
    Addition,
    Subtraction,
    Multiplication,
    Division,
    Remainder,
}

/// The type of the library each trait is. One list, read both ways.
const TRAITS: [(Trait, Name); 8] = [
    (Trait::Order, Name::Order),
    (Trait::DecidableOrder, Name::DecidableOrder),
    (Trait::DecidableEquality, Name::DecidableEquality),
    (Trait::Addition, Name::Addition),
    (Trait::Subtraction, Name::Subtraction),
    (Trait::Multiplication, Name::Multiplication),
    (Trait::Division, Name::Division),
    (Trait::Remainder, Name::Remainder),
];

impl Trait {
    /// The trait a former of the library is, where it is one.
    pub(crate) fn of_former(
        check: &mut Ck<'_>,
        block: &std::sync::Arc<luminus_terms::Block>,
        member: luminus_terms::Member,
    ) -> Option<Self> {
        TRAITS.iter().find_map(|(trait_, name)| {
            let (found, its) = check.run_mut().library_member(*name, None)?;
            (std::sync::Arc::ptr_eq(found, block) && its == member).then_some(*trait_)
        })
    }
}

/// The instance the table gives a trait at a number, a member of the
/// library: a value at the `Natural` and the `Integer`, and a function
/// of the keys of the type at the integer types, which the table applies
/// to them. None where it gives none.
pub(crate) fn instance(trait_: Trait, domain: Domain) -> Option<Name> {
    match domain {
        Domain::Natural => match trait_ {
            Trait::Order => Some(Name::OrderOfNatural),
            Trait::Addition => Some(Name::AdditionOfNatural),
            Trait::Subtraction => Some(Name::SubtractionOfNatural),
            Trait::Multiplication => Some(Name::MultiplicationOfNatural),
            Trait::Division => Some(Name::DivisionOfNatural),
            Trait::Remainder => Some(Name::RemainderOfNatural),
            Trait::DecidableOrder | Trait::DecidableEquality => None,
        },
        Domain::Integer => match trait_ {
            Trait::Order => Some(Name::OrderOfInteger),
            Trait::Addition => Some(Name::AdditionOfInteger),
            Trait::Subtraction => Some(Name::SubtractionOfInteger),
            Trait::Multiplication => Some(Name::MultiplicationOfInteger),
            Trait::Division => Some(Name::DivisionOfInteger),
            Trait::Remainder => Some(Name::RemainderOfInteger),
            Trait::DecidableOrder | Trait::DecidableEquality => None,
        },
        Domain::Machine => Some(match trait_ {
            Trait::Order => Name::OrderOfFixedInteger,
            Trait::DecidableOrder => Name::DecidableOrderOfFixedInteger,
            Trait::DecidableEquality => Name::DecidableEqualityOfFixedInteger,
            Trait::Addition => Name::AdditionOfFixedInteger,
            Trait::Subtraction => Name::SubtractionOfFixedInteger,
            Trait::Multiplication => Name::MultiplicationOfFixedInteger,
            Trait::Division => Name::DivisionOfFixedInteger,
            Trait::Remainder => Name::RemainderOfFixedInteger,
        }),
    }
}

/// Whether a type is a trait of the table, which the table fills at a
/// number of it: a binder of it that writes `= _` is found there.
pub(crate) fn of_the_table(check: &mut Ck<'_>, type_: Value<Unknown>) -> bool {
    let Ok(weak) = check.weak_head(type_) else {
        return false;
    };
    match check.shape(weak) {
        Ok((Shape::Rigid(mentioned, Some(_)), _)) => mentioned
            .block
            .is_some_and(|block| Trait::of_former(check, block, mentioned.member).is_some()),
        _ => false,
    }
}

/// The stage of the table of instances (`language/tokens.md`, The
/// table): an unknown whose type is a trait of the table at a number the
/// table gives it at is solved with that instance, applied to the
/// arguments of the type of the number, the keys of an integer type.
/// False where its type is no such trait, or its number is still open.
/// The instance is a term of the block like any argument, which the
/// kernel types and asks to be closed where it is a key; nothing of the
/// table is the kernel's.
///
/// Time: O(1): a former, one row of each table, and the arguments of the
/// number.
pub(crate) fn from_table(
    check: &mut Ck<'_>,
    unknown: Unknown,
    type_: Value<Unknown>,
) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(mentioned, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(false);
    };
    let Some(block) = mentioned.block else {
        return Ok(false);
    };
    let Some(trait_) = Trait::of_former(check, block, mentioned.member) else {
        return Ok(false);
    };
    if arguments.count() != 1 {
        return Ok(false);
    }
    let number = check.argument_at(arguments, 0)?;
    let numeric = match check.numeric(number) {
        Ok(numeric) => numeric,
        Err(luminus_kernel::Refusal::Stuck(_)) => return Ok(false),
        Err(luminus_kernel::Refusal::Wrong(wrong)) => return Err(wrong.into()),
    };
    let Some(name) = Domain::of(numeric).and_then(|domain| instance(trait_, domain)) else {
        return Ok(false);
    };
    let Some((block, member)) = check.run_mut().library_member(name, None) else {
        return Ok(false);
    };
    // The arguments of the type of the number: the keys of an integer
    // type, none of the `Natural` and the `Integer`.
    let weak = check.weak_head(number)?;
    let keys = match check.shape(weak)? {
        (Shape::Rigid(_, Some(arguments)), _) => (0..arguments.count())
            .map(|position| check.argument_at(arguments, position))
            .collect::<Result<Vec<_>, _>>()?,
        _ => Vec::new(),
    };
    let target = check.run_mut().import(block, member);
    let offered = check.member_at(target, &keys)?;
    Ok(check.solve_to(unknown, offered, None)?.is_ok())
}

/// The function that decides a comparison of two numbers where it is no
/// proposition.
fn decision(relation: Relation, domain: Domain) -> Option<Name> {
    match domain {
        Domain::Natural => match relation {
            Relation::Less => Some(Name::DecideNaturalLess),
            Relation::LessOrEqual => Some(Name::DecideNaturalLessOrEqual),
            Relation::Equal => Some(Name::DecideNaturalEqual),
            // `!=` deciding two numbers goes through `decide_not`.
            Relation::NotEqual => None,
        },
        Domain::Integer => match relation {
            Relation::Less => Some(Name::DecideIntegerLess),
            Relation::LessOrEqual => Some(Name::DecideIntegerLessOrEqual),
            Relation::Equal => Some(Name::DecideIntegerEqual),
            Relation::NotEqual => None,
        },
        Domain::Machine => Some(match relation {
            Relation::Less => Name::DecideFixedIntegerLess,
            Relation::LessOrEqual => Name::DecideFixedIntegerLessOrEqual,
            Relation::Equal => Name::DecideFixedIntegerEqual,
            Relation::NotEqual => Name::DecideFixedIntegerNotEqual,
        }),
    }
}

/// The name of the library a comparison stands for: the proposition
/// where a sort is expected, and the function that decides it anywhere
/// else. `Equal` is the equality of any type; an order is the operation
/// of the table at that number.
fn related(relation: Relation, domain: Option<Domain>, proposition: bool) -> Option<Name> {
    match (proposition, relation) {
        (true, Relation::Equal | Relation::NotEqual) => Some(Name::Equal),
        (true, Relation::Less) => row(Operation::Less, domain?),
        (true, Relation::LessOrEqual) => row(Operation::LessOrEqual, domain?),
        (false, relation) => decision(relation, domain?),
    }
}

/// How an operator is said in an error.
fn form(operator: TokenKind) -> &'static str {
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
        &'s std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
    ),
}

impl Spelling<'_> {
    /// How it is said in an error.
    fn form(self) -> &'static str {
        match self {
            Self::Operator(operator) => form(operator),
            Self::Function(..) => "the function of an operation",
        }
    }
}

/// Whether a part has no type of its own, a number as written or a
/// constructor with no type before its dot, and whether it is a number
/// below zero: it takes the type of the other operand.
fn is_literal(check: &Ck<'_>, operand: &Operand) -> Option<bool> {
    let Operand::Node(node) = operand else {
        return None;
    };
    let statement = check.run().statement;
    match statement.expression(*node) {
        Expression::Number(token) => Some(statement.token_text(token).starts_with('-')),
        Expression::Constructor { .. } | Expression::UnnamedConstructor { .. } => Some(false),
        Expression::Operand { primary, .. }
            if matches!(
                statement.expression(primary),
                Expression::Constructor { .. }
            ) =>
        {
            Some(false)
        }
        _ => None,
    }
}

/// Whether a part is an operator of arithmetic.
fn is_arithmetic(check: &Ck<'_>, node: Node) -> bool {
    matches!(
        check.run().statement.expression(node),
        Expression::Operation { level, .. } if level != luminus_syntax::Level::Comparison
    )
}

/// An operand walked, where it has a type of its own.
fn typed(check: &mut Ck<'_>, operand: Operand) -> Elab<Operand> {
    match operand {
        Operand::Node(node) if is_literal(check, &operand).is_none() => walked(check, node),
        other => Ok(other),
    }
}

/// What the type of a walked operand is to a number; none for an
/// operand not walked, and for one whose type is not known yet.
fn numeric_of(check: &mut Ck<'_>, operand: &Operand) -> Elab<Option<Numeric>> {
    let Operand::Walked { typed, .. } = operand else {
        return Ok(None);
    };
    let type_ = typed.type_();
    if check.waits_on(type_)?.is_some() {
        return Ok(None);
    }
    Ok(Some(check.numeric(type_)?))
}

/// The operands of one level, read from the left, against the type
/// expected of the whole: a comparison, or a chain of arithmetic.
pub(crate) fn operation<'s>(
    check: &mut Ck<'s>,
    node: Node,
    operands: Operands<'s>,
    asked: Option<Expected<Unknown>>,
    read: Read,
) -> Elab<Typed<Unknown>> {
    let expected = asked.map(|asked| asked.type_());
    let mut operands = operands.peekable();
    let Some((_, first)) = operands.next() else {
        return Err(not_read(check, node, "an operation with no operand"));
    };
    let mut left = Operand::Node(first);
    while let Some((operator, right)) = operands.next() {
        let operator = operator.unwrap_or(TokenKind::Plus);
        let right = Operand::Node(right);
        let last = operands.peek().is_none();
        let spelling = Spelling::Operator(operator);
        // An operation that is the left operand of the next is a part of
        // it: its events stand where that call takes it.
        let typed = match Operation::of_arithmetic(operator) {
            Some(operation) if !last => check.walked_apart(|check| {
                arithmetic(
                    check,
                    node,
                    operation,
                    spelling,
                    [left, right],
                    expected,
                    false,
                )
            })?,
            Some(operation) => {
                let whole = read == Read::Whole;
                arithmetic(
                    check,
                    node,
                    operation,
                    spelling,
                    [left, right],
                    expected,
                    whole,
                )?
            }
            None => {
                let proposition = read == Read::Type
                    || match expected {
                        Some(expected) => {
                            let weak = check.weak_head(expected)?;
                            matches!(check.shape(weak)?.0, Shape::Sort(..))
                        }
                        None => false,
                    };
                let (relation, left, right) = match operator {
                    TokenKind::Less => (Relation::Less, left, right),
                    TokenKind::LessEqual => (Relation::LessOrEqual, left, right),
                    TokenKind::Greater => (Relation::Less, right, left),
                    TokenKind::GreaterEqual => (Relation::LessOrEqual, right, left),
                    TokenKind::EqualEqual => (Relation::Equal, left, right),
                    _ => (Relation::NotEqual, left, right),
                };
                let compared = |check: &mut Ck<'s>| {
                    comparison(check, node, relation, spelling, left, right, proposition)
                };
                if last {
                    compared(check)?
                } else {
                    check.walked_apart(compared)?
                }
            }
        };
        left = Operand::Walked { node, typed };
    }
    let Operand::Walked { typed, .. } = left else {
        return Err(not_read(check, node, "an operation of one operand"));
    };
    match asked {
        Some(asked) => checked(check, node, typed, asked),
        None => Ok(typed),
    }
}

/// An operator of arithmetic on two operands, the left first.
fn arithmetic<'s>(
    check: &mut Ck<'s>,
    node: Node,
    operation: Operation,
    spelling: Spelling<'s>,
    [left, right]: [Operand; 2],
    expected: Option<Value<Unknown>>,
    whole: bool,
) -> Elab<Typed<Unknown>> {
    let began = check.began();
    // The type expected says which operation it is.
    let mut domain = None;
    let mut tuple_expected = whole;
    if let Some(expected) = expected
        && check.waits_on(expected)?.is_none()
    {
        let weak = check.weak_head(expected)?;
        tuple_expected = matches!(check.shape(weak)?.0, Shape::TupleType);
        domain = Domain::of(check.numeric(expected)?);
    }
    let (mut left, mut right) = (left, right);
    if domain.is_none() {
        // Else the operand that has a type of its own, read first.
        left = typed(check, left)?;
        right = typed(check, right)?;
        let mut other = false;
        for operand in [&left, &right] {
            match numeric_of(check, operand)? {
                Some(numeric) => {
                    domain = Domain::of(numeric);
                    other = domain.is_none();
                    break;
                }
                None => continue,
            }
        }
        if other {
            if let Spelling::Function(block, member) = spelling {
                // The function over any instance of its trait.
                return function_called(check, node, block, member, left, right);
            }
            return Err(check.run_mut().error(
                Code::TypeMismatch,
                at_node(node),
                Message::new("{operator} takes two numbers: no other type can use it")
                    .with("operator", Named::Text(spelling.form().to_owned())),
            ));
        }
    }
    let domain = match domain {
        Some(domain) => domain,
        // Numbers that nothing gives a type are of the numbers the
        // checker reasons with, where nothing runs.
        None if matches!(check.standing(), Standing::Erased) => {
            let negative = [&left, &right]
                .iter()
                .any(|operand| is_literal(check, operand) == Some(true));
            if negative {
                Domain::Integer
            } else {
                Domain::Natural
            }
        }
        None => {
            return Err(check.run_mut().error(
                Code::CannotInfer,
                at_node(node),
                Message::new(
                    "nothing gives the type of the operands of {operator}: no integer type is the default",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            ));
        }
    };
    let name = match (row(operation, domain), spelling) {
        (Some(name), _) => name,
        // The table gives the number no instance of the trait: the
        // function over the instance its call is given.
        (None, Spelling::Function(block, member)) => {
            return function_called(check, node, block, member, left, right);
        }
        (None, Spelling::Operator(_)) => return Err(luminus_kernel::Wrong::Malformed.into()),
    };
    let function = library(check, node, name, spelling.form())?;
    let typed = call_written(
        check,
        node,
        function,
        vec![(Some("a"), left), (Some("b"), right)],
    )?;
    if domain != Domain::Machine || tuple_expected {
        return Ok(typed);
    }
    machine_result(check, node, &began, typed)
}

/// The result of an operator of the machine: the first field of its
/// call, which is bound in front of its statement where code runs.
fn machine_result(
    check: &mut Ck<'_>,
    node: Node,
    began: &luminus_kernel::Began,
    typed: Typed<Unknown>,
) -> Elab<Typed<Unknown>> {
    // Where nothing runs, and in what the checker computes, the top
    // level among it, the call stands in place.
    let in_place = matches!(
        check.standing(),
        Standing::Erased | Standing::Constant { .. }
    ) || check.run().fronts.is_empty();
    let typed = if in_place {
        typed
    } else {
        match crate::front::bound(check, node, began, typed)? {
            Ok(name) => name,
            Err(_) => {
                return Err(check.run_mut().error(
                    Code::OperatorCannotBeUsed,
                    at_node(node),
                    Message::new(
                        "an operator of the machine runs, and no statement stands here to bind it in front: write it in the body of a function",
                    ),
                ));
            }
        }
    };
    field_written(check, typed, 0)
}

/// An operator of arithmetic in a proposition, before it is written:
/// its leaves, each walked where it has a type of its own, under the
/// operators that hold them.
enum Sum {
    Leaf(Operand),
    /// The operands of one level, each after its operator, of the node
    /// of the operation.
    Chain(Node, Vec<(Option<TokenKind>, Sum)>),
}

/// The leaves of an operator of arithmetic, walked. A recursion as deep
/// as the operators nest, on the stack that grows.
fn leaves(check: &mut Ck<'_>, node: Node) -> Elab<Sum> {
    let statement = check.run().statement;
    match statement.expression(node) {
        Expression::Operation { operands, level } if level != luminus_syntax::Level::Comparison => {
            let mut parts = Vec::new();
            for (operator, part) in operands {
                parts.push((operator, check.nested(|check| leaves(check, part))?));
            }
            Ok(Sum::Chain(node, parts))
        }
        _ => Ok(Sum::Leaf(typed(check, Operand::Node(node))?)),
    }
}

/// An operator of arithmetic written at the type its comparison meets
/// in: each leaf read at that type, then each operator from the left.
fn folded(check: &mut Ck<'_>, sum: Sum, meet: Domain, of: Expected<Unknown>) -> Elab<Operand> {
    match sum {
        Sum::Leaf(leaf) => {
            let node = leaf.node();
            met(check, node, form(TokenKind::Plus), leaf, meet, of)
        }
        Sum::Chain(node, parts) => {
            let mut parts = parts.into_iter();
            let Some((_, first)) = parts.next() else {
                return Err(not_read(check, node, "an operation with no operand"));
            };
            let mut left = check.nested(|check| folded(check, first, meet, of))?;
            for (operator, right) in parts {
                let right = check.nested(|check| folded(check, right, meet, of))?;
                let operator = operator.unwrap_or(TokenKind::Plus);
                let operation = Operation::of_arithmetic(operator)
                    .ok_or_else(|| Stop::from(luminus_kernel::Wrong::Malformed))?;
                let spelling = Spelling::Operator(operator);
                let typed = check.walked_apart(|check| {
                    arithmetic(
                        check,
                        node,
                        operation,
                        spelling,
                        [left, right],
                        Some(of.type_()),
                        false,
                    )
                })?;
                left = Operand::Walked { node, typed };
            }
            Ok(left)
        }
    }
}

/// An operand of a proposition over numbers read at the type the
/// operands meet in: a word by `natural` or `integer`, a `Natural`
/// beside an `Integer` by `.NonNegative`, a part with no type of its
/// own against that type, and any other as it is.
fn met(
    check: &mut Ck<'_>,
    node: Node,
    form: &'static str,
    operand: Operand,
    meet: Domain,
    of: Expected<Unknown>,
) -> Elab<Operand> {
    let kind = numeric_of(check, &operand)?;
    let reading = match meet {
        Domain::Natural => Name::NaturalOf,
        Domain::Integer | Domain::Machine => Name::IntegerOf,
    };
    Ok(match (operand, kind) {
        (operand, Some(Numeric::Fixed { signed, .. })) => {
            let signed = signed != Some(false);
            if signed && meet == Domain::Natural {
                return Err(check.run_mut().error(
                    Code::TypeMismatch,
                    at_node(node),
                    Message::new("a signed integer is no `Natural`: its number is an `Integer`"),
                ));
            }
            let function = library(check, node, reading, form)?;
            let typed = call_written(check, node, function, vec![(Some("x"), operand)])?;
            Operand::Walked { node, typed }
        }
        (Operand::Walked { typed, .. }, Some(Numeric::Natural)) if meet == Domain::Integer => {
            let typed = construct_numbered(check, node, of, 0, |check, asked| {
                checked(check, node, typed, asked)
            })?;
            Operand::Walked { node, typed }
        }
        (Operand::Node(part), _) => {
            let typed = check_against(check, part, of)?;
            Operand::Walked { node: part, typed }
        }
        (operand, _) => operand,
    })
}

/// A comparison of two operands: its proposition where a sort is
/// expected, and the call that decides it anywhere else.
fn comparison<'s>(
    check: &mut Ck<'s>,
    node: Node,
    relation: Relation,
    spelling: Spelling<'s>,
    left: Operand,
    right: Operand,
    proposition: bool,
) -> Elab<Typed<Unknown>> {
    // What each operand is, before either is walked against a type. In
    // a proposition an operator of arithmetic is a number, whatever its
    // leaves are: they are walked, and the operator is written once the
    // type the operands meet in is known. Where the comparison decides,
    // it is walked as any operand, and is the machine's on two words.
    let arithmetic = [&left, &right].map(|operand| match operand {
        Operand::Node(node) => proposition && is_arithmetic(check, *node),
        Operand::Walked { .. } => false,
    });
    let mut negative = [&left, &right]
        .iter()
        .any(|operand| is_literal(check, operand) == Some(true));
    let mut sums = [None, None];
    let mut operands = [left, right];
    for position in 0..2 {
        if let (true, Operand::Node(node)) = (arithmetic[position], &operands[position]) {
            sums[position] = Some(leaves(check, *node)?);
            continue;
        }
        let operand = taken(&mut operands[position]);
        operands[position] = typed(check, operand)?;
    }
    let kinds = [
        numeric_of(check, &operands[0])?,
        numeric_of(check, &operands[1])?,
    ];
    // An operator of arithmetic is of the `Integer` where a leaf of it
    // is one, is a word of a signed type or of a sign not known, or is
    // a number below zero.
    let mut integer_inside = false;
    for sum in sums.iter().flatten() {
        let mut work = vec![sum];
        while let Some(sum) = work.pop() {
            match sum {
                Sum::Chain(_, parts) => work.extend(parts.iter().map(|(_, part)| part)),
                Sum::Leaf(leaf) => {
                    negative |= is_literal(check, leaf) == Some(true);
                    integer_inside |= match numeric_of(check, leaf)? {
                        Some(Numeric::Integer) => true,
                        Some(Numeric::Fixed { signed, .. }) => signed != Some(false),
                        _ => false,
                    };
                }
            }
        }
    }
    let is = |kind: fn(&Numeric) -> bool| kinds.iter().flatten().any(kind);
    // The sign and the width of each word, where they are closed: a
    // sign that is not known is read as a signed one.
    let words: Vec<(Option<bool>, Option<u32>)> = kinds
        .iter()
        .flatten()
        .filter_map(|kind| match kind {
            Numeric::Fixed { signed, bits } => Some((*signed, *bits)),
            _ => None,
        })
        .collect();
    let two_types = matches!(
        words[..],
        [(Some(one), Some(width)), (Some(other), Some(other_width))]
            if (one, width) != (other, other_width)
    );
    let numbers = is(|kind| matches!(kind, Numeric::Natural | Numeric::Integer))
        || arithmetic.contains(&true)
        || two_types;
    let untyped = kinds.iter().all(Option::is_none);
    let domain = if numbers || (untyped && proposition) {
        let signed = words.iter().any(|(signed, _)| *signed != Some(false));
        if is(|kind| *kind == Numeric::Integer) || signed || negative || integer_inside {
            Some(Domain::Integer)
        } else {
            Some(Domain::Natural)
        }
    } else if !words.is_empty() {
        Some(Domain::Machine)
    } else {
        None
    };
    let Some(name) = related(relation, domain, proposition) else {
        if let Spelling::Function(block, member) = spelling {
            // The table gives the operands no order: the function over
            // the instance its call is given.
            let [left, right] = operands;
            return function_called(check, node, block, member, left, right);
        }
        return Err(if untyped {
            check.run_mut().error(
                Code::CannotInfer,
                at_node(node),
                Message::new(
                    "{operator} says nothing of its operands, and neither has a type of its own",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            )
        } else if proposition || domain.is_none() {
            check.run_mut().error(
                Code::TypeMismatch,
                at_node(node),
                Message::new("{operator} is of a type that has no order")
                    .with("operator", Named::Text(spelling.form().to_owned())),
            )
        } else {
            not_read(check, node, "`!=` deciding two numbers")
        });
    };
    // The operands of a proposition over numbers meet in one of them.
    if let Some(meet @ (Domain::Natural | Domain::Integer)) = domain {
        let written = match meet {
            Domain::Natural => Name::Natural,
            Domain::Integer | Domain::Machine => Name::Integer,
        };
        let of = library(check, node, written, spelling.form())?;
        let of = check.as_expected(&of)?;
        for position in 0..2 {
            operands[position] = match sums[position].take() {
                Some(sum) => folded(check, sum, meet, of)?,
                None => {
                    let operand = taken(&mut operands[position]);
                    met(check, node, spelling.form(), operand, meet, of)?
                }
            };
        }
    }
    let [left, right] = operands;
    let function = library(check, node, name, spelling.form())?;
    // An operand that waits on the type the other fixes is taken up
    // once that one is read.
    let given = if name == Name::Equal {
        vec![(Some("left"), left), (Some("right"), right)]
    } else {
        vec![(Some("a"), left), (Some("b"), right)]
    };
    if relation != Relation::NotEqual || name != Name::Equal {
        return call_written(check, node, function, given);
    }
    // The `Equal` is a part of the `Not`: its events stand there.
    let typed = check.walked_apart(|check| call_written(check, node, function, given))?;
    // `a != b` is `Not(Equal(a, b))`.
    let function = library(check, node, Name::Not, spelling.form())?;
    let equal = Operand::Walked { node, typed };
    call_written(check, node, function, vec![(Some("P"), equal)])
}

/// An operand taken out of its place, which holds its node until it is
/// put back.
fn taken(place: &mut Operand) -> Operand {
    let node = place.node();
    std::mem::replace(place, Operand::Node(node))
}

/// A word where a `Natural` or an `Integer` is expected is read by
/// `natural` or `integer`, wherever it stands; none for any other pair
/// of types. A signed word where a `Natural` is expected is LUS2001.
pub(crate) fn read_as_number(
    check: &mut Ck<'_>,
    node: Node,
    typed: Typed<Unknown>,
    expected: Expected<Unknown>,
) -> Elab<Result<Typed<Unknown>, Typed<Unknown>>> {
    let found = typed.type_();
    if check.waits_on(expected.type_())?.is_some() || check.waits_on(found)?.is_some() {
        return Ok(Err(typed));
    }
    let Numeric::Fixed { signed, .. } = check.numeric(found)? else {
        return Ok(Err(typed));
    };
    let reading = match check.numeric(expected.type_())? {
        Numeric::Natural if signed != Some(false) => {
            return Err(check.run_mut().error(
                Code::TypeMismatch,
                at_node(node),
                Message::new("a signed integer is no `Natural`: its number is an `Integer`"),
            ));
        }
        Numeric::Natural => Name::NaturalOf,
        Numeric::Integer => Name::IntegerOf,
        _ => return Ok(Err(typed)),
    };
    let form = "an integer where a number is expected";
    let function = library(check, node, reading, form)?;
    let word = Operand::Walked { node, typed };
    let read = call_written(check, node, function, vec![(Some("x"), word)])?;
    checked(check, node, read, expected).map(Ok)
}

/// The function of an operation called on its two operands where the
/// table gives their type no instance of its trait: a call as any
/// other, its instance binder left out, given by its default or filled
/// at the end of the statement (`unify.rs`, the stage of instances).
fn function_called<'s>(
    check: &mut Ck<'s>,
    node: Node,
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
    left: Operand,
    right: Operand,
) -> Elab<Typed<Unknown>> {
    let function = crate::resolve::member(check, block, member)?;
    call_written(
        check,
        node,
        function,
        vec![(Some("a"), left), (Some("b"), right)],
    )
}

/// A call of the function of an operation of the prelude, `Less(i,
/// count)` or `minimum(a = x, b = y)`, whose entries are its two
/// operands alone, by position or by the names `a` and `b`: it is the
/// operation, read as its operator is, and so the definition the table
/// gives at the number of its operands (`language/tokens.md`, A function
/// of a trait). None where the call gives anything else, an instance by
/// name among it: it is then a call as any other.
pub(crate) fn operation_called<'s>(
    check: &mut Ck<'s>,
    node: Node,
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
    entries: luminus_syntax::Children<'s>,
    read: Read,
) -> Elab<Option<Typed<Unknown>>> {
    let statement = check.run().statement;
    let entries: Vec<Node> = entries.collect();
    let [first, second] = entries[..] else {
        return Ok(None);
    };
    let mut operands = [None, None];
    for (position, entry) in [first, second].into_iter().enumerate() {
        let form = statement.entry(entry);
        let place = match form.name.map(|name| statement.token_text(name)) {
            None => position,
            Some("a") => 0,
            Some("b") => 1,
            Some(_) => return Ok(None),
        };
        if operands[place].replace(form.value).is_some() {
            return Ok(None);
        }
    }
    let [Some(left), Some(right)] = operands else {
        return Ok(None);
    };
    let Some(operation) = Operation::of_member(check, block, member) else {
        return Ok(None);
    };
    let spelling = Spelling::Function(block, member);
    let (left, right) = (Operand::Node(left), Operand::Node(right));
    let typed = match operation.relation() {
        Some(relation) => comparison(check, node, relation, spelling, left, right, true)?,
        None => {
            let whole = read == Read::Whole;
            arithmetic(check, node, operation, spelling, [left, right], None, whole)?
        }
    };
    Ok(Some(typed))
}
