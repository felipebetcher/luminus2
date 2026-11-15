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
//! **Parts and rationals.** A `Part` (`Known::Part`) and a `Rational`
//! (`Known::Rational`) are numbers of the table: `+`, `*` and the exact
//! `/` at a part, and `+`, `-`, `*` and the exact `/` at a rational, which
//! owes a divisor not zero, the orders, the decisions of parts, and the
//! instances, each a member of the module of the former of the type, read
//! whether or not it exports it (`member_for`).
//!
//! `!=` deciding two numbers is `decide_not` of the decision of `==`,
//! whose `Objective` of the proposition is a hole the checker decides
//! (`judgment.rs`).
//!
//! **Floats.** Two floats of one type (`Numeric::Float`) are a number of
//! the table: `+`, `-`, `*` and `/` are externals of `floats.lus` that
//! give their result and its `Gives`, as an operator of the machine
//! does, and `<`, `<=` and `==` are `Before`, `BeforeOrSame` and `Same`,
//! IEEE 754's, decided by the externals of the module of `Float`.
//! Floats have no order trait.
//!
//! **Addresses.** `==` and `!=` on two `Pointer(T)` compare their
//! numbers: `Equal(address(at = a), address(at = b))` where a sort is
//! expected and `decide_address_equal` elsewhere (`addresses`).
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
    Operand, call_written, check_against, checked, construct_numbered, field_written, not_built,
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
    /// Two parts. Their names are those of the module of the former of
    /// `Part`: the address of its block, none for the block in work,
    /// whose file is the module.
    Part(Option<usize>),
    /// Two rationals, their names those of the module of `Rational`.
    Rational(Option<usize>),
    /// Two floats of one type, their names those of the module of
    /// `Float`.
    Float(Option<usize>),
}

impl Domain {
    /// Whether an operator here is an external of the machine, which
    /// gives a tuple of its result and its equation.
    fn gives_tuple(self) -> bool {
        matches!(self, Self::Machine | Self::Float(_))
    }
}

impl Domain {
    /// The domain of a number of a type, where the type is one of the
    /// table: `numeric` is what the type is to a number.
    pub(crate) fn of(
        check: &mut Ck<'_>,
        numeric: Numeric,
        type_: Value<Unknown>,
    ) -> Elab<Option<Self>> {
        Ok(match numeric {
            Numeric::Natural => Some(Self::Natural),
            Numeric::Integer => Some(Self::Integer),
            Numeric::Fixed { .. } => Some(Self::Machine),
            Numeric::Part | Numeric::Rational | Numeric::Float { .. } => {
                let weak = check.weak_head(type_)?;
                let home = match check.shape(weak)?.0 {
                    Shape::Rigid(mentioned, _) => crate::expression::address(mentioned.block),
                    _ => None,
                };
                Some(match numeric {
                    Numeric::Part => Self::Part(home),
                    Numeric::Rational => Self::Rational(home),
                    _ => Self::Float(home),
                })
            }
            Numeric::Other => None,
        })
    }
}

/// The member a name of the library is for the numbers of a domain: of
/// the module of the former of `Part` for parts where it has one, and of
/// the library in scope otherwise (`library.rs`).
pub(crate) fn member_for<'s>(
    check: &mut Ck<'s>,
    name: Name,
    domain: Domain,
) -> Option<(
    &'s std::sync::Arc<luminus_terms::Block>,
    luminus_terms::Member,
)> {
    let run = check.run_mut();
    match domain {
        Domain::Part(Some(home)) | Domain::Rational(Some(home)) | Domain::Float(Some(home)) => {
            run.library_member_in(name, home)
        }
        _ => run.library_member(name, None),
    }
}

/// A name of the library for the numbers of a domain, with its type
/// (`member_for`): LUS1004, naming the form, where the run has none.
pub(crate) fn library_in(
    check: &mut Ck<'_>,
    node: Node,
    name: Name,
    form: &'static str,
    domain: Domain,
) -> Elab<Typed<Unknown>> {
    if !matches!(
        domain,
        Domain::Part(Some(_)) | Domain::Rational(Some(_)) | Domain::Float(Some(_))
    ) {
        return library(check, node, name, form);
    }
    match member_for(check, name, domain) {
        Some((block, member)) => crate::resolve::member(check, block, member),
        None => Err(crate::literals::missing(check, node, name, form)),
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

    /// The operator written for it, where it has one.
    fn symbol(self) -> Option<&'static str> {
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

/// The members of the library that an operator stands for a call of,
/// each with its operator, by the address of its block: the function of
/// each operation over any instance of its trait, and its row at the
/// `Natural`, the `Integer`, a part and a rational where the file
/// reaches them, and the comparisons of the machine (`printer.rs`). The
/// arithmetic of the machine gives a tuple and is not among them. O(the rows), each a lookup.
pub(crate) fn operator_members(
    run: &mut crate::elaboration::Elaboration<'_>,
) -> Vec<((usize, luminus_terms::Member), &'static str)> {
    let mut found = Vec::new();
    for (operation, function) in FUNCTIONS {
        let Some(symbol) = operation.symbol() else {
            continue;
        };
        let rows = [
            Domain::Natural,
            Domain::Integer,
            Domain::Part(None),
            Domain::Rational(None),
        ]
        .map(|domain| row(operation, domain));
        // A comparison of the machine is a proposition; its arithmetic
        // gives a tuple, of which the operator is a field.
        let machine = operation
            .relation()
            .and_then(|_| row(operation, Domain::Machine));
        for name in std::iter::once(Some(function))
            .chain(rows)
            .chain(std::iter::once(machine))
            .flatten()
        {
            if let Some((block, member)) = run.library_member(name, None) {
                found.push(((std::sync::Arc::as_ptr(block) as usize, member), symbol));
            }
        }
    }
    found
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
        Domain::Part(_) => match operation {
            Operation::Sum => Some(Name::PartSum),
            Operation::Product => Some(Name::PartProduct),
            Operation::Quotient => Some(Name::PartQuotient),
            Operation::Less => Some(Name::PartLess),
            Operation::LessOrEqual => Some(Name::PartLessOrEqual),
            Operation::Difference
            | Operation::Remainder
            | Operation::Minimum
            | Operation::Maximum => None,
        },
        Domain::Rational(_) => match operation {
            Operation::Sum => Some(Name::RationalSum),
            Operation::Difference => Some(Name::RationalDifference),
            Operation::Product => Some(Name::RationalProduct),
            Operation::Quotient => Some(Name::RationalDivided),
            Operation::Less => Some(Name::RationalLess),
            Operation::LessOrEqual => Some(Name::RationalLessOrEqual),
            Operation::Remainder | Operation::Minimum | Operation::Maximum => None,
        },
        Domain::Float(_) => match operation {
            Operation::Sum => Some(Name::FloatSum),
            Operation::Difference => Some(Name::FloatDifference),
            Operation::Product => Some(Name::FloatProduct),
            Operation::Quotient => Some(Name::FloatQuotient),
            Operation::Less => Some(Name::Before),
            Operation::LessOrEqual => Some(Name::BeforeOrSame),
            Operation::Remainder | Operation::Minimum | Operation::Maximum => None,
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
pub(crate) fn at_number<'s>(
    check: &mut Ck<'s>,
    operation: Operation,
    operand: Value<Unknown>,
) -> Elab<Option<(Name, Domain)>> {
    let numeric = check.numeric(operand)?;
    let Some(domain) = Domain::of(check, numeric, operand)? else {
        return Ok(None);
    };
    Ok(row(operation, domain).map(|name| (name, domain)))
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
        Domain::Part(_) => match trait_ {
            Trait::Order => Some(Name::OrderOfPart),
            Trait::Addition => Some(Name::AdditionOfPart),
            Trait::Multiplication => Some(Name::MultiplicationOfPart),
            Trait::Division => Some(Name::DivisionOfPart),
            Trait::DecidableOrder
            | Trait::DecidableEquality
            | Trait::Subtraction
            | Trait::Remainder => None,
        },
        Domain::Rational(_) => match trait_ {
            Trait::Addition => Some(Name::AdditionOfRational),
            Trait::Subtraction => Some(Name::SubtractionOfRational),
            Trait::Multiplication => Some(Name::MultiplicationOfRational),
            Trait::Division => Some(Name::DivisionOfRational),
            Trait::Order | Trait::DecidableOrder | Trait::DecidableEquality | Trait::Remainder => {
                None
            }
        },
        // IEEE 754's `<=` is no order: floats have no order trait.
        Domain::Float(_) => match trait_ {
            Trait::Addition => Some(Name::AdditionOfFloat),
            Trait::Subtraction => Some(Name::SubtractionOfFloat),
            Trait::Multiplication => Some(Name::MultiplicationOfFloat),
            Trait::Division => Some(Name::DivisionOfFloat),
            Trait::Order | Trait::DecidableOrder | Trait::DecidableEquality | Trait::Remainder => {
                None
            }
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
    let Some(domain) = Domain::of(check, numeric, number)? else {
        return Ok(false);
    };
    let Some(name) = instance(trait_, domain) else {
        return Ok(false);
    };
    let Some((block, member)) = member_for(check, name, domain) else {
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
            // `!=` deciding two numbers is `decide_not` of `==`.
            Relation::Equal | Relation::NotEqual => Some(Name::DecideNaturalEqual),
        },
        Domain::Integer => match relation {
            Relation::Less => Some(Name::DecideIntegerLess),
            Relation::LessOrEqual => Some(Name::DecideIntegerLessOrEqual),
            Relation::Equal | Relation::NotEqual => Some(Name::DecideIntegerEqual),
        },
        Domain::Part(_) => match relation {
            Relation::Less => Some(Name::DecidePartLess),
            Relation::LessOrEqual => Some(Name::DecidePartLessOrEqual),
            Relation::Equal | Relation::NotEqual => Some(Name::DecidePartEqual),
        },
        // A rational is decided nowhere: it is never in the program.
        Domain::Rational(_) => None,
        Domain::Float(_) => Some(match relation {
            Relation::Less => Name::DecideBefore,
            Relation::LessOrEqual => Name::DecideBeforeOrSame,
            Relation::Equal => Name::DecideSame,
            Relation::NotEqual => Name::DecideNotSame,
        }),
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
        // IEEE 754's `==` of two floats, where `0.0 == -0.0`.
        (true, Relation::Equal | Relation::NotEqual)
            if matches!(domain, Some(Domain::Float(_))) =>
        {
            Some(Name::Same)
        }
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
        Expression::Number(token) | Expression::Float(token) => {
            Some(statement.token_text(token).starts_with('-'))
        }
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

/// An operand walked, where it has a type of its own. One that takes its
/// type from where it stands is walked once the operation is known.
fn typed(check: &mut Ck<'_>, operand: Operand) -> Elab<Operand> {
    match operand {
        Operand::Node(node) if !takes_its_type(check, node) => walked(check, node),
        other => Ok(other),
    }
}

/// Whether a part has no type of its own but the one where it stands: a
/// number or a constructor written as it stands, an operator of
/// arithmetic over such parts, and a block that is only its value, one
/// of those. A loop over a stack of its own.
fn takes_its_type(check: &Ck<'_>, node: Node) -> bool {
    let statement = check.run().statement;
    let mut work = vec![node];
    while let Some(node) = work.pop() {
        if is_literal(check, &Operand::Node(node)).is_some() {
            continue;
        }
        match statement.expression(node) {
            Expression::Operation { operands, level }
                if level != luminus_syntax::Level::Comparison =>
            {
                work.extend(operands.map(|(_, part)| part));
            }
            Expression::Block {
                mut items,
                has_value: true,
            } => match (items.next(), items.next()) {
                (Some(value), None) => work.push(value),
                _ => return false,
            },
            _ => return false,
        }
    }
    true
}

/// What the type of a walked operand is to a number; none for an
/// operand not walked, and for one whose type is not known yet.
fn numeric_of(check: &mut Ck<'_>, operand: &Operand) -> Elab<Option<Numeric>> {
    let Operand::Walked { part, .. } = operand else {
        return Ok(None);
    };
    let type_ = part.type_();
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
        return Err(not_built(
            check,
            node,
            "an operation with no operand",
            "values.md#operators",
        ));
    };
    let mut left = Operand::Node(first);
    while let Some((operator, right)) = operands.next() {
        let operator = operator.unwrap_or(TokenKind::Plus);
        let right = Operand::Node(right);
        let last = operands.peek().is_none();
        let spelling = Spelling::Operator(operator);
        // An operation that is the left operand of the next is a part of
        // it: its events stand where that call takes it.
        let walk = |check: &mut Ck<'s>| match Operation::of_arithmetic(operator) {
            Some(operation) => {
                let whole = last && read == Read::Whole;
                arithmetic(
                    check,
                    node,
                    operation,
                    spelling,
                    [left, right],
                    expected,
                    whole,
                )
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
                comparison(check, node, relation, spelling, left, right, proposition)
            }
        };
        if last {
            let typed = walk(check)?;
            return match asked {
                Some(asked) => checked(check, node, typed, asked),
                None => Ok(typed),
            };
        }
        left = Operand::Walked {
            node,
            part: check.walked_apart(walk)?,
        };
    }
    Err(not_built(
        check,
        node,
        "an operation of one operand",
        "values.md#operators",
    ))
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
        let numeric = check.numeric(expected)?;
        domain = Domain::of(check, numeric, expected)?;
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
                    let Operand::Walked { part, .. } = operand else {
                        continue;
                    };
                    domain = Domain::of(check, numeric, part.type_())?;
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
        (None, Spelling::Operator(_)) => {
            return Err(check.run_mut().error(
                Code::TypeMismatch,
                at_node(node),
                Message::new(
                    "{operator} is no operation of parts: a part has `+`, `*`, `/` and the orders",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            ));
        }
    };
    let function = library_in(check, node, name, spelling.form(), domain)?;
    let typed = call_written(
        check,
        node,
        function,
        vec![(Some("a"), left), (Some("b"), right)],
    )?;
    if !domain.gives_tuple() || tuple_expected {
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
    ) || !check.run().context.any::<crate::front::Front>();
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
        // A leaf of fractions is one already.
        Sum::Leaf(leaf) if matches!(meet, Domain::Part(_) | Domain::Rational(_)) => Ok(leaf),
        Sum::Leaf(leaf) => {
            let node = leaf.node();
            met(check, node, form(TokenKind::Plus), leaf, meet, of)
        }
        Sum::Chain(node, parts) => {
            let mut parts = parts.into_iter();
            let Some((_, first)) = parts.next() else {
                return Err(not_built(
                    check,
                    node,
                    "an operation with no operand",
                    "values.md#operators",
                ));
            };
            let mut left = check.nested(|check| folded(check, first, meet, of))?;
            for (operator, right) in parts {
                let right = check.nested(|check| folded(check, right, meet, of))?;
                let operator = operator.unwrap_or(TokenKind::Plus);
                let operation = Operation::of_arithmetic(operator)
                    .ok_or_else(|| Stop::from(luminus_kernel::Wrong::Malformed))?;
                let spelling = Spelling::Operator(operator);
                let part = check.walked_apart(|check| {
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
                left = Operand::Walked { node, part };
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
    // The operands meet in the `Natural` or in the `Integer`.
    let reading = if meet == Domain::Natural {
        Name::NaturalOf
    } else {
        Name::IntegerOf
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
            let part = check.walked_apart(|check| {
                let function = library(check, node, reading, form)?;
                call_written(check, node, function, vec![(Some("x"), operand)])
            })?;
            Operand::Walked { node, part }
        }
        (Operand::Walked { part, .. }, Some(Numeric::Natural)) if meet == Domain::Integer => {
            let part = check.walked_apart(|check| {
                construct_numbered(check, node, of, 0, |check, asked| {
                    checked(check, node, part.part(), asked)
                })
            })?;
            Operand::Walked { node, part }
        }
        (Operand::Node(part), _) => {
            let walked = check.walked_apart(|check| check_against(check, part, of))?;
            Operand::Walked {
                node: part,
                part: walked,
            }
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
        Operand::Walked { .. } | Operand::LeftOut(_) => false,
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
    if let Some(home) = address_home(check, &operands)? {
        return addresses(check, node, relation, spelling, operands, proposition, home);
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
    // Two parts are compared as parts, and two floats as floats; neither
    // meets another number. A leaf of an operator of arithmetic says so
    // too.
    let mut part = None;
    let mut work: Vec<&Operand> = operands.iter().collect();
    let mut chains: Vec<&Sum> = sums.iter().flatten().collect();
    while let Some(sum) = chains.pop() {
        match sum {
            Sum::Chain(_, parts) => chains.extend(parts.iter().map(|(_, part)| part)),
            Sum::Leaf(leaf) => work.push(leaf),
        }
    }
    for operand in work {
        if let (
            Some(numeric @ (Numeric::Part | Numeric::Rational | Numeric::Float { .. })),
            Operand::Walked { part: walked, .. },
        ) = (numeric_of(check, operand)?, operand)
        {
            part = Domain::of(check, numeric, walked.type_())?;
            break;
        }
    }
    let domain = if part.is_some() {
        part
    } else if numbers || (untyped && proposition) {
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
            not_built(
                check,
                node,
                "`!=` deciding two numbers",
                "values.md#operators",
            )
        });
    };
    // The operands of a proposition over numbers meet in one of them.
    // Sums of parts are written at the type of parts.
    if let Some(meet @ (Domain::Part(_) | Domain::Rational(_))) = domain
        && sums.iter().any(Option::is_some)
    {
        let former = if matches!(meet, Domain::Part(_)) {
            Name::Part
        } else {
            Name::Rational
        };
        let of = library_in(check, node, former, spelling.form(), meet)?;
        let of = check.as_expected(&of)?;
        for position in 0..2 {
            if let Some(sum) = sums[position].take() {
                operands[position] = folded(check, sum, meet, of)?;
            }
        }
    }
    if let Some(meet @ (Domain::Natural | Domain::Integer)) = domain {
        let written = if meet == Domain::Natural {
            Name::Natural
        } else {
            Name::Integer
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
    // An operand that waits on the type the other fixes is taken up
    // once that one is read.
    let given = if name == Name::Equal {
        vec![(Some("left"), left), (Some("right"), right)]
    } else {
        vec![(Some("a"), left), (Some("b"), right)]
    };
    let form = spelling.form();
    let called = |check: &mut Ck<'_>| {
        let function = match domain {
            Some(domain) => library_in(check, node, name, form, domain)?,
            None => library(check, node, name, form)?,
        };
        call_written(check, node, function, given)
    };
    if relation == Relation::NotEqual
        && matches!(
            name,
            Name::DecideNaturalEqual | Name::DecideIntegerEqual | Name::DecidePartEqual
        )
    {
        // `a != b` deciding two numbers is `decide_not` of the decision
        // of `a == b`, its `Objective` a hole the checker decides.
        let part = check.walked_apart(called)?;
        let function = library(check, node, Name::DecideNot, spelling.form())?;
        let decided = Operand::Walked { node, part };
        return call_written(check, node, function, vec![(Some("decided"), decided)]);
    }
    if relation != Relation::NotEqual || !matches!(name, Name::Equal | Name::Same) {
        return called(check);
    }
    // The `Equal` is a part of the `Not`: its events stand there.
    let part = check.walked_apart(called)?;
    // `a != b` is `Not(Equal(a, b))`, and of two floats `Not(Same(a, b))`.
    let function = library(check, node, Name::Not, spelling.form())?;
    let equal = Operand::Walked { node, part };
    call_written(check, node, function, vec![(Some("P"), equal)])
}

/// The module of `Pointer` where an operand is an address (`pointer_home`).
/// None where neither is an address.
fn address_home(check: &mut Ck<'_>, operands: &[Operand; 2]) -> Elab<Option<usize>> {
    for operand in operands {
        let Operand::Walked { part, .. } = operand else {
            continue;
        };
        if let Some(home) = pointer_home(check, part.type_())? {
            return Ok(Some(home));
        }
    }
    Ok(None)
}

/// The module of `Pointer` where a type is an address, by the address of
/// its block: `Pointer(T)` of the module it is the `Pointer` of. None for
/// any other type, and for one that waits.
pub(crate) fn pointer_home(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<usize>> {
    if check.waits_on(type_)?.is_some() {
        return Ok(None);
    }
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(of, Some(_)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some(home) = crate::expression::address(of.block) else {
        return Ok(None);
    };
    Ok(check
        .run_mut()
        .library_member_in(Name::Pointer, home)
        .filter(|(block, member)| {
            *member == of.member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block))
        })
        .map(|_| home))
}

/// `==` and `!=` on two addresses (`language/values.md`, Operators,
/// Addresses): where a sort is expected, `Equal(address(at = a),
/// address(at = b))` and its `Not`, never `Equal(a, b)`, since two
/// addresses of two allocations are never equal whatever their numbers;
/// anywhere else `decide_address_equal` and `decide_address_not_equal`
/// of the module of `Pointer`. No order takes an address.
fn addresses(
    check: &mut Ck<'_>,
    node: Node,
    relation: Relation,
    spelling: Spelling<'_>,
    operands: [Operand; 2],
    proposition: bool,
    home: usize,
) -> Elab<Typed<Unknown>> {
    let form = spelling.form();
    let named = |check: &mut Ck<'_>, name: Name| match check.run_mut().library_member_in(name, home)
    {
        Some((block, member)) => crate::resolve::member(check, block, member),
        None => Err(crate::literals::missing(check, node, name, form)),
    };
    let [left, right] = operands;
    if matches!(relation, Relation::Less | Relation::LessOrEqual) {
        return Err(check.run_mut().error(
            Code::TypeMismatch,
            at_node(node),
            Message::new("{operator} is of a type that has no order")
                .with("operator", Named::Text(form.to_owned())),
        ));
    }
    if !proposition {
        let name = if relation == Relation::Equal {
            Name::DecideAddressEqual
        } else {
            Name::DecideAddressNotEqual
        };
        let function = named(check, name)?;
        return call_written(
            check,
            node,
            function,
            vec![(Some("a"), left), (Some("b"), right)],
        );
    }
    let mut numbers = Vec::with_capacity(2);
    for operand in [left, right] {
        let at = operand.node();
        let part = check.walked_apart(|check| {
            let function = named(check, Name::AddressOf)?;
            call_written(check, at, function, vec![(Some("at"), operand)])
        })?;
        numbers.push(Operand::Walked { node: at, part });
    }
    let [left, right]: [Operand; 2] = numbers
        .try_into()
        .map_err(|_| Stop::from(luminus_kernel::Wrong::Malformed))?;
    let equal = move |check: &mut Ck<'_>| {
        let function = library(check, node, Name::Equal, form)?;
        call_written(
            check,
            node,
            function,
            vec![(Some("left"), left), (Some("right"), right)],
        )
    };
    if relation == Relation::Equal {
        return equal(check);
    }
    let part = check.walked_apart(equal)?;
    let function = library(check, node, Name::Not, form)?;
    call_written(
        check,
        node,
        function,
        vec![(Some("P"), Operand::Walked { node, part })],
    )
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
    typed: luminus_kernel::Walked<Unknown>,
    expected: Expected<Unknown>,
) -> Elab<Result<Typed<Unknown>, luminus_kernel::Walked<Unknown>>> {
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
    let word = Operand::Walked { node, part: typed };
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
