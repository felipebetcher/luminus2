//! Operators and the table of instances (`language/values.md`,
//! Operators; `language/tokens.md`, Traits and instances): each operator
//! is sugar for a name of the library, and so is each operation of a
//! trait of the prelude at a number. This module is the one place that
//! says which.
//!
//! **The tables.** An operator is an `Operation`, and so is the function
//! of the prelude that reads an instance of its trait (`Less`,
//! `minimum`, `sum`, …). `row` gives the definition an operation is at a
//! `Domain`, a number of the language: what the instance of its trait
//! holds there. `decision` gives the function that decides a comparison
//! where it is no proposition. Each is matched on the domain with no
//! catch-all, so a number added to the language is one row in each. A
//! name is a `Role` (`roles.rs`), and LUS1004, naming the form, where the
//! run has none. The call is then written as any call (`expression.rs`,
//! `call_written`): what the function owes is a binder the call leaves
//! out, which the end of the statement fills.
//!
//! Not read yet: the operation from the field of the instance the table
//! gives (`language/tokens.md`, Operators), in place of `row` and
//! `decision`. The library uses operators before the instances that
//! would give them: an instance is in the table from the statement after
//! it, and the prelude writes `x + 1 <= y` at the `Integer` long before
//! `addition_of_integer`, and `order_of_natural` and
//! `decide_order_of_natural` read each other. And a ghost decision, of
//! the numbers the checker reasons with, cannot fill a field of
//! `DecidableOrder` or `DecidableEquality` that runs. Both are decisions of
//! the language and of the library before the tables can go.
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
//! **The table of instances** (`language/tokens.md`, The table of
//! instances). A declaration written `#[instance]` is at a slot: the
//! trait its type is, and the former at the head of the type the trait is
//! at (`slot_of`). Each module holds the instances its blocks declare by
//! slot (`Names::instances`). Only the module of the trait or of the
//! former may declare one, and modules form no cycle, so only the one of
//! the two that reaches the other can name both: a slot is read in the
//! file and in the modules of the two (`Elaboration::instance`), and two
//! declarations at a slot can only meet in one module, where the second
//! is LUS1007. This is Rust's orphan rule, with a slot keyed by the whole
//! former, so no two instances overlap; Lean's discrimination tree is
//! here its first level, a hash of the head, since a slot has one
//! candidate and there is nothing to backtrack.
//!
//! At the end of a statement, an unknown whose type is at a slot the
//! table fills is solved with the instance, its binders left out
//! (`from_table`, from `unify.rs`), and again at the end of the
//! definition where the head was open then. Each binder the result type
//! does not fix is a premise, filled the same way. Resolution is one path
//! of goals, so a goal met again on it loops for certain and is LUS2001;
//! a path that grows stops at the budget of steps.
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
//! instances, each a role.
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

use crate::constructors::construct_numbered;
use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{
    Operand, call_written, check_against, checked, field_written, not_built, walked,
};
use crate::literals::library;
use crate::names::{Key, Slot};
use crate::roles::Role;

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
    fn gives_tuple(self) -> bool {
        matches!(self, Self::Machine | Self::Float)
    }
}

impl Domain {
    /// The former of the numbers of the domain, the head of their type.
    fn former(self) -> Role {
        match self {
            Self::Natural => Role::Natural,
            Self::Integer => Role::Integer,
            Self::Machine => Role::FixedInteger,
            Self::Part => Role::Part,
            Self::Rational => Role::Rational,
            Self::Float => Role::Float,
        }
    }

    /// What the field of the instance at the domain's former holds.
    fn held<'s>(
        self,
        check: &mut Ck<'s>,
        what: Held,
    ) -> Option<(Option<&'s std::sync::Arc<luminus_terms::Block>>, luminus_terms::Member)> {
        let former = role_key(check, self.former())?;
        held(check, former, what).ok().flatten().map(|(block, member)| (Some(block), member))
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
const FUNCTIONS: [(Operation, Role); 9] = [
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

    /// The trait of the table whose instance holds it, and the field
    /// that is the operation: one of arithmetic, whose operator stands
    /// for it at a type the table gives an instance (`language/tokens.md`,
    /// Operators). A comparison is the trait's order.
    fn trait_and_field(self) -> (Role, &'static str) {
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
            let (found, its) = check.run_mut().role(*name)?;
            (std::sync::Arc::ptr_eq(found, block) && its == member).then_some(*operation)
        })
    }
}

/// The operator a role is written as, where a call of it is one
/// (`printer.rs`): the function of each operation over any instance of its
/// trait, its row at each number, the comparisons of the machine, and the
/// fractions that write a part and a rational. The arithmetic of the
/// machine gives a tuple and is no operator. O(the rows).
pub(crate) fn operator_of(name: Role) -> Option<&'static str> {
    if matches!(name, Role::PartFraction | Role::RationalFraction) {
        return Some("/");
    }
    FUNCTIONS.into_iter().find_map(|(operation, function)| {
        let symbol = operation.symbol()?;
        let domains = [
            Domain::Natural,
            Domain::Integer,
            Domain::Part,
            Domain::Rational,
            Domain::Float,
        ];
        // A comparison of the machine is a proposition; its arithmetic
        // gives a tuple, of which the operator is a field.
        let machine = operation
            .relation()
            .and_then(|_| row(operation, Domain::Machine));
        let found = name == function
            || machine == Some(name)
            || domains
                .into_iter()
                .any(|domain| row(operation, domain) == Some(name));
        found.then_some(symbol)
    })
}

/// The definition an operation is at a number: what the instance of its
/// trait that the table gives holds there (`language/tokens.md`, The
/// table). None where the table gives that number no such instance.
fn row(operation: Operation, domain: Domain) -> Option<Role> {
    match domain {
        Domain::Natural => match operation {
            Operation::Sum => Some(Role::NaturalSum),
            Operation::Difference => Some(Role::NaturalDifference),
            Operation::Product => Some(Role::NaturalProduct),
            Operation::Quotient => Some(Role::NaturalQuotient),
            Operation::Remainder => Some(Role::NaturalRemainder),
            Operation::Less => Some(Role::NaturalLess),
            Operation::LessOrEqual => Some(Role::NaturalLessOrEqual),
            Operation::Minimum | Operation::Maximum => None,
        },
        Domain::Integer => match operation {
            Operation::Sum => Some(Role::IntegerSum),
            Operation::Difference => Some(Role::IntegerDifference),
            Operation::Product => Some(Role::IntegerProduct),
            Operation::Quotient => Some(Role::IntegerQuotient),
            Operation::Remainder => Some(Role::IntegerRemainder),
            Operation::Less => Some(Role::IntegerLess),
            Operation::LessOrEqual => Some(Role::IntegerLessOrEqual),
            Operation::Minimum | Operation::Maximum => None,
        },
        Domain::Part => match operation {
            Operation::Sum => Some(Role::PartSum),
            Operation::Product => Some(Role::PartProduct),
            Operation::Quotient => Some(Role::PartQuotient),
            Operation::Less => Some(Role::PartLess),
            Operation::LessOrEqual => Some(Role::PartLessOrEqual),
            Operation::Difference
            | Operation::Remainder
            | Operation::Minimum
            | Operation::Maximum => None,
        },
        Domain::Rational => match operation {
            Operation::Sum => Some(Role::RationalSum),
            Operation::Difference => Some(Role::RationalDifference),
            Operation::Product => Some(Role::RationalProduct),
            Operation::Quotient => Some(Role::RationalDivided),
            Operation::Less => Some(Role::RationalLess),
            Operation::LessOrEqual => Some(Role::RationalLessOrEqual),
            Operation::Remainder | Operation::Minimum | Operation::Maximum => None,
        },
        Domain::Float => match operation {
            Operation::Sum => Some(Role::FloatSum),
            Operation::Difference => Some(Role::FloatDifference),
            Operation::Product => Some(Role::FloatProduct),
            Operation::Quotient => Some(Role::FloatQuotient),
            Operation::Less => Some(Role::Before),
            Operation::LessOrEqual => Some(Role::BeforeOrSame),
            Operation::Remainder | Operation::Minimum | Operation::Maximum => None,
        },
        Domain::Machine => Some(match operation {
            Operation::Sum => Role::FixedIntegerSum,
            Operation::Difference => Role::FixedIntegerDifference,
            Operation::Product => Role::FixedIntegerProduct,
            Operation::Quotient => Role::FixedIntegerQuotient,
            Operation::Remainder => Role::FixedIntegerRemainder,
            Operation::Less => Role::FixedIntegerLess,
            Operation::LessOrEqual => Role::FixedIntegerLessOrEqual,
            Operation::Minimum => Role::FixedIntegerMinimum,
            Operation::Maximum => Role::FixedIntegerMaximum,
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
) -> Elab<Option<(Role, Domain)>> {
    let numeric = check.numeric(operand)?;
    let Some(domain) = Domain::of(numeric) else {
        return Ok(None);
    };
    Ok(row(operation, domain).map(|name| (name, domain)))
}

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
const HELD: [(Role, &str, Held); 16] = [
    (Role::Addition, "sum", Held::Operation(Operation::Sum)),
    (Role::Subtraction, "difference", Held::Operation(Operation::Difference)),
    (Role::Multiplication, "product", Held::Operation(Operation::Product)),
    (Role::Division, "quotient", Held::Operation(Operation::Quotient)),
    (Role::Remainder, "remainder", Held::Operation(Operation::Remainder)),
    (Role::Order, "Less", Held::Operation(Operation::Less)),
    (Role::Order, "LessOrEqual", Held::Operation(Operation::LessOrEqual)),
    (Role::Order, "decide_less", Held::Ghost(Relation::Less)),
    (Role::Order, "decide_less_or_equal", Held::Ghost(Relation::LessOrEqual)),
    (Role::Order, "decide_equal", Held::Ghost(Relation::Equal)),
    (Role::DecidableOrder, "less", Held::Decision(Relation::Less)),
    (Role::DecidableOrder, "less_or_equal", Held::Decision(Relation::LessOrEqual)),
    (Role::DecidableOrder, "minimum", Held::Operation(Operation::Minimum)),
    (Role::DecidableOrder, "maximum", Held::Operation(Operation::Maximum)),
    (Role::DecidableEquality, "decide", Held::Decision(Relation::Equal)),
    (Role::DecidableEquality, "differ", Held::Decision(Relation::NotEqual)),
];

/// The key of a role's member: of a block admitted, or of the block in
/// work.
fn role_key(check: &mut Ck<'_>, role: Role) -> Option<Key> {
    if let Some((block, member)) = check.run_mut().role(role) {
        return Some((std::sync::Arc::as_ptr(block) as usize, member));
    }
    check.run().role_in_work(role).map(|member| (0, member))
}

/// The member at the head of a field of an instance, at its binders as
/// variables.
fn field_member<'s>(
    check: &mut Ck<'s>,
    target: luminus_terms::Target,
    own: Option<&std::sync::Arc<luminus_terms::Block>>,
    field: &str,
) -> Elab<Option<(Option<&'s std::sync::Arc<luminus_terms::Block>>, luminus_terms::Member)>> {
    let mut type_ = check.declared_type_of(target)?;
    let mut arguments = Vec::new();
    while let Value::FunctionType(_) = check.weak_head(type_)? {
        let mut telescope = check.telescope(type_)?;
        while telescope.given() < telescope.count() {
            arguments.push(check.bind(&mut telescope)?);
        }
        type_ = check.result(&telescope)?;
    }
    let value = check.member_at(target, &arguments)?;
    // The instance is opened to its record, and its field read as it is.
    let mut value = check.weak_head(value)?;
    while let (Shape::Neutral(neutral), _) = check.shape(value)? {
        match check.unfold(neutral)? {
            Some(next) => value = check.weak_head(next)?,
            None => break,
        }
    }
    let Some((_, signs)) = crate::expression::field_signs(check, type_)? else {
        return Ok(None);
    };
    let Some(index) = signs.iter().position(|sign| sign.name.as_deref() == Some(field)) else {
        return Ok(None);
    };
    // The record is its constructor at the parameters of the trait, then
    // its fields.
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, Some(parameters)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let (Shape::Rigid(_, Some(fields)), _) = check.shape(value)? else {
        return Ok(None);
    };
    let held = check.argument_at(fields, parameters.count() as usize + index)?;
    head_member(check, held, own)
}

/// The member a value calls: itself where it is a member, the head of a
/// call and of what a call is projected or taken apart to, and the body
/// of a function at its binders as variables. A member of `own`, the
/// block of the instance, is one of the instance's own definitions, a
/// function it wrote as a member of its own, and is opened: the member
/// the instance holds is the first outside it. A loop over the steps.
fn head_member<'s>(
    check: &mut Ck<'s>,
    value: Value<Unknown>,
    own: Option<&std::sync::Arc<luminus_terms::Block>>,
) -> Elab<Option<(Option<&'s std::sync::Arc<luminus_terms::Block>>, luminus_terms::Member)>> {
    let is_own = |block: Option<&std::sync::Arc<luminus_terms::Block>>| match (block, own) {
        (Some(block), Some(own)) => std::sync::Arc::ptr_eq(block, own),
        _ => false,
    };
    let mut value = value;
    loop {
        let (shape, forced) = check.shape(value)?;
        match shape {
            Shape::Rigid(mentioned, _) => return Ok(Some((mentioned.block, mentioned.member))),
            Shape::Neutral(neutral) => {
                let found = match check.neutral(neutral).head {
                    luminus_kernel::HeadShape::Definition(mentioned) => {
                        Some((mentioned.block, mentioned.member))
                    }
                    luminus_kernel::HeadShape::Member(member) => match check.shape(member)?.0 {
                        Shape::Rigid(mentioned, _) => Some((mentioned.block, mentioned.member)),
                        _ => None,
                    },
                    _ => None,
                };
                match found {
                    Some((block, _)) if is_own(block) => match check.unfold(neutral)? {
                        Some(next) => value = next,
                        None => return Ok(None),
                    },
                    found => return Ok(found),
                }
            }
            Shape::Function => {
                let mut telescope = check.open(forced)?;
                while telescope.given() < telescope.count() {
                    check.bind(&mut telescope)?;
                }
                value = check.result(&telescope)?;
            }
            _ => return Ok(None),
        }
    }
}

/// The member the field of the instance at a former holds, of a block
/// admitted (`language/tokens.md`, Operators): the instance the table
/// gives at the slot of the field's trait and the former, read at its
/// binders as variables. None where the table gives none there, or its
/// field calls no member. Read once in a run (`Elaboration::held`).
/// O(1) expected past the first read.
pub(crate) fn held<'s>(
    check: &mut Ck<'s>,
    former: Key,
    held: Held,
) -> Elab<Option<(&'s std::sync::Arc<luminus_terms::Block>, luminus_terms::Member)>> {
    if let Some(found) = check.run().held.get(&(former, held)) {
        return Ok(*found);
    }
    let Some(&(role, field, _)) = HELD.iter().find(|(_, _, what)| *what == held) else {
        return Ok(None);
    };
    let Some(trait_) = role_key(check, role) else {
        return Ok(None);
    };
    let found = match check.run().instance((trait_, former)) {
        InTable::Declared(Some(block), member) => {
            let target = check.run_mut().import(block, member);
            let trial = crate::elaboration::attempt(check);
            let found = field_member(check, target, Some(block), field);
            crate::elaboration::give_up(check, trial);
            match found? {
                Some((Some(block), member)) => Some((block, member)),
                _ => None,
            }
        }
        InTable::Declared(None, _) | InTable::RestsOn(..) | InTable::Absent => None,
    };
    check.run_mut().held.insert((former, held), found);
    Ok(found)
}

/// What a member is the field of, where it is one: the field and the
/// former, of the instance at the head of the type of its last binder
/// that `HELD` reads. For the printer, which writes an operator in its
/// place. O(the fields `HELD` names).
pub(crate) fn held_by<'s>(
    check: &mut Ck<'s>,
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
) -> Elab<Option<(Held, Key)>> {
    let target = check.run_mut().import(block, member);
    let mut type_ = check.declared_type_of(target)?;
    let mut last = None;
    while let Value::FunctionType(_) = check.weak_head(type_)? {
        let mut telescope = check.telescope(type_)?;
        while telescope.given() < telescope.count() {
            let parameter = check.parameter(&telescope)?;
            let weak = check.weak_head(parameter)?;
            if let (Shape::Rigid(former, _), _) = check.shape(weak)?
                && is_former(check, &former)
            {
                last = Some(key_of(&former));
            }
            check.bind(&mut telescope)?;
        }
        type_ = check.result(&telescope)?;
    }
    let Some(former) = last else {
        return Ok(None);
    };
    for (_, _, what) in HELD {
        if let Some((found, its)) = held(check, former, what)?
            && std::sync::Arc::ptr_eq(found, block)
            && its == member
        {
            return Ok(Some((what, former)));
        }
    }
    Ok(None)
}

/// The key of a member a rigid head mentions: its block, zero for the
/// block in work, and its number.
fn key_of(mentioned: &luminus_kernel::Mentioned<'_>) -> Key {
    (
        mentioned
            .block
            .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        mentioned.member,
    )
}

/// Whether a rigid head is a declared former: a `type`, or an `external`
/// that gives a sort. A constructor is none.
fn is_former(check: &Ck<'_>, mentioned: &luminus_kernel::Mentioned<'_>) -> bool {
    use luminus_terms::Read as _;
    matches!(
        match mentioned.block {
            Some(block) => block.declaration(mentioned.member),
            None => check.run().writer.declaration(mentioned.member),
        },
        Some(
            luminus_terms::Declaration::Former { .. } | luminus_terms::Declaration::External { .. }
        )
    )
}

/// The slot of the table a type is at (`language/tokens.md`, The table
/// of instances): its head, a declared former, which is the trait, and
/// the former at the head of its first argument. None where the type is
/// no such application; the unknown it waits on where the head of its
/// first argument is still open.
///
/// # Errors
///
/// What reading the type refuses.
pub(crate) fn slot_of(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Result<Option<Slot>, luminus_kernel::Refusal<Unknown>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(trait_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if arguments.count() == 0 || !is_former(check, &trait_) {
        return Ok(None);
    }
    let trait_ = key_of(&trait_);
    let argument = check.argument_at(arguments, 0)?;
    if let Some(unknown) = check.waits_on(argument)? {
        return Err(luminus_kernel::Refusal::Stuck(unknown));
    }
    let weak = check.weak_head(argument)?;
    match check.shape(weak)? {
        (Shape::Rigid(former, _), _) if is_former(check, &former) => {
            Ok(Some((trait_, key_of(&former))))
        }
        _ => Ok(None),
    }
}

/// What the table holds at a slot.
pub(crate) enum InTable<'s> {
    /// The instance: a member of a block admitted, or of the block in
    /// work.
    Declared(
        Option<&'s std::sync::Arc<luminus_terms::Block>>,
        luminus_terms::Member,
    ),
    /// None, where an instance whose type failed, which has no slot, may
    /// be the one: what asked rests on that definition, of the block in
    /// work where it has no `Failure`.
    RestsOn(&'s str, Option<&'s crate::names::Failure>),
    Absent,
}

impl<'s> crate::elaboration::Elaboration<'s> {
    /// The instance at a slot (`language/tokens.md`, The table of
    /// instances). Only the module of the trait or of the former may
    /// declare it (`definition.rs`, `state_instance`), and the one of the
    /// two that reaches the other is the only one that can name both, so
    /// the slot is read in the block in work, the file, and the modules of
    /// the two: no other module may hold it. A failed instance with a type
    /// keeps its slot, its member assumed at its declared type, so no
    /// other instance takes its place. O(1) expected: three lookups.
    /// The block a key names by its address, of the file or of another
    /// module; none for zero, the block in work. O(1) expected.
    pub(crate) fn block_at(
        &self,
        address: usize,
    ) -> Option<&'s std::sync::Arc<luminus_terms::Block>> {
        let names: &'s crate::names::Names = self.names;
        let program: &'s crate::names::Program = self.program;
        let names = match names.order.contains_key(&address) {
            true => names,
            false => &program.home(address)?.names,
        };
        let place = *names.order.get(&address)?;
        names.blocks.get(place as usize)
    }

    pub(crate) fn instance(&self, slot: Slot) -> InTable<'s> {
        if let Some((_, member)) = self.instances_in_work.iter().find(|(at, _)| *at == slot) {
            return InTable::Declared(None, *member);
        }
        let names: &'s crate::names::Names = self.names;
        if let Some((block, member)) = names.instances.get(&slot) {
            return InTable::Declared(Some(block), *member);
        }
        let own = |address: usize| address == 0 || names.holds(address);
        let mut rests = None;
        if own(slot.0.0) || own(slot.1.0) {
            rests = self
                .instances_failed
                .first()
                .map(|(name, _)| (*name, None))
                .or(names
                    .instances_failed
                    .first()
                    .map(|(name, failure)| (name.as_str(), Some(failure))));
        }
        let program: &'s crate::names::Program = self.program;
        for address in [slot.0.0, slot.1.0] {
            if own(address) {
                continue;
            }
            if let Some((found, failed)) = program.instance(address, slot) {
                if let Some((block, member)) = found {
                    return InTable::Declared(Some(block), *member);
                }
                rests = rests.or(failed
                    .first()
                    .map(|(name, failure)| (name.as_str(), Some(failure))));
            }
        }
        match rests {
            Some((name, failure)) => InTable::RestsOn(name, failure),
            None => InTable::Absent,
        }
    }
}

/// Whether the table may fill a binder of a type: a declared former
/// applied to a type, whose head a call may fix at any former. A binder
/// of it that writes `= _` is found there, at a call whose former has an
/// instance.
pub(crate) fn of_the_table(check: &mut Ck<'_>, type_: Value<Unknown>) -> bool {
    let Ok(weak) = check.weak_head(type_) else {
        return false;
    };
    matches!(check.shape(weak), Ok((Shape::Rigid(_, Some(arguments)), _)) if arguments.count() > 0)
}

/// The stage of the table of instances (`language/tokens.md`, The table
/// of instances): an unknown whose type is at a slot the table fills is
/// solved with that instance, each of its binders left out. Its result
/// type fixes those it mentions, and each other is a premise, an unknown
/// the end of the statement fills as it fills any, the table included,
/// one link further down the chain of this one. A goal that repeats one
/// of its ancestors loops for certain, since each slot has one instance,
/// and is refused; a chain that grows stops at the budget of steps,
/// which only refuses. False where the type is at no slot the table
/// fills, or the head of its first argument is still open. Run in the
/// scope the unknown was made in.
///
/// Time: three lookups, the binders of the instance, one comparison of
/// its result type, and one for each ancestor of the goal.
pub(crate) fn from_table(
    check: &mut Ck<'_>,
    unknown: Unknown,
    type_: Value<Unknown>,
) -> Elab<bool> {
    let slot = match slot_of(check, type_) {
        Ok(Some(slot)) => slot,
        Ok(None) | Err(luminus_kernel::Refusal::Stuck(_)) => return Ok(false),
        Err(luminus_kernel::Refusal::Wrong(wrong)) => return Err(wrong.into()),
    };
    let (block, member) = match check.run().instance(slot) {
        InTable::Absent => return Ok(false),
        InTable::RestsOn(name, failure) => {
            return Err(crate::resolve::untyped(check.run_mut(), name, failure));
        }
        InTable::Declared(block, member) => (block, member),
    };
    let at = check.run().unknowns.entry(unknown).place.at;
    // The chain of goals above this one.
    let mut above = check.run().premises.get(&unknown).copied();
    while let Some((parent, parent_slot, parent_type)) = above {
        if parent_slot == slot {
            let trial = crate::elaboration::attempt(check);
            let same =
                check.fits(type_, parent_type).is_ok() && check.fits(parent_type, type_).is_ok();
            crate::elaboration::give_up(check, trial);
            if same {
                return Err(check.run_mut().error(
                    Code::TypeMismatch,
                    at,
                    Message::new(
                        "the instance the table gives here asks, through its premises, for itself: the chain of instances does not end",
                    ),
                ));
            }
        }
        above = check.run().premises.get(&parent).copied();
    }
    let target = match block {
        Some(block) => check.run_mut().import(block, member),
        None => luminus_terms::Target::Own(member),
    };
    let trial = crate::elaboration::attempt(check);
    let (arguments, instance_type) = applied(check, target, at)?;
    for (premise, _, type_of) in &arguments {
        check
            .run_mut()
            .premises
            .insert(*premise, (unknown, slot, *type_of));
    }
    let arguments: Vec<Value<Unknown>> = arguments.iter().map(|(_, value, _)| *value).collect();
    if crate::unify::fits_or_waits(check, instance_type, type_).is_err() {
        crate::elaboration::give_up(check, trial);
        let written = crate::printer::printed(check, type_);
        return Err(check.run_mut().error(
            Code::TypeMismatch,
            at,
            Message::new("the instance the table gives at the head of `{type}` is of another type")
                .with("type", Named::Text(written)),
        ));
    }
    let offered = check.member_at(target, &arguments)?;
    if check.solve_to(unknown, offered, None)?.is_err() {
        crate::elaboration::give_up(check, trial);
        return Ok(false);
    }
    crate::elaboration::keep(check, trial);
    Ok(true)
}

/// The binders of a member applied, each an unknown with its value and
/// its type, and the result type.
pub(crate) type Applied = (
    Vec<(Unknown, Value<Unknown>, Value<Unknown>)>,
    Value<Unknown>,
);

/// A member applied with each binder left out, an unknown the end of the
/// statement fills, made at `at`: each unknown with its value and its
/// type, and the
/// result type. Whoever applies it fixes what it can by unifying that
/// result with the type it asks.
pub(crate) fn applied(
    check: &mut Ck<'_>,
    target: luminus_terms::Target,
    at: crate::names::At,
) -> Elab<Applied> {
    let mut type_ = check.declared_type_of(target)?;
    let mut arguments = Vec::new();
    while let Value::FunctionType(_) = check.weak_head(type_)? {
        let mut telescope = check.telescope(type_)?;
        for _ in 0..telescope.count() {
            let name = check.binder_shape(&telescope)?.name;
            let expected = check.parameter_expected(&telescope)?;
            let role = crate::unknowns::Purpose::Binder {
                name,
                default: None,
                owed: None,
            };
            let (unknown, typed) = crate::expression::unknown_at(check, expected, at, role)?;
            let value = check.value(&typed)?;
            check.give(&mut telescope, value)?;
            arguments.push((unknown, value, expected.type_()));
        }
        type_ = check.result(&telescope)?;
    }
    Ok((arguments, type_))
}

/// LUS2016 at an operator where code runs, at a type that is no number
/// of the table (`language/values.md`, Where an operator stands): its
/// operation is neither erased nor an instruction, so the operator would
/// hide a call. Where the table gives the type an instance of the trait,
/// the fix writes the call through that instance's field, `field`, with
/// the operands as its entries; with no such field, or no instance, the
/// error has no fix.
fn beyond_numbers(
    check: &mut Ck<'_>,
    node: Node,
    spelling: Spelling<'_>,
    (trait_, field): (Role, Option<&'static str>),
    type_: Value<Unknown>,
    operands: [&Operand; 2],
) -> Stop {
    let mut fix = None;
    if let Some(field) = field
        && let Some(written) = instance_written(check, trait_, type_)
    {
        let statement = check.run().statement;
        let texts: Option<Vec<&str>> = operands
            .iter()
            .map(|operand| match operand {
                Operand::Node(node) | Operand::Walked { node, .. } => {
                    Some(statement.node_text(*node))
                }
                Operand::LeftOut(_) => None,
            })
            .collect();
        if let Some([a, b]) = texts.as_deref() {
            fix = Some(format!("{written}.{field}(a = {a}, b = {b})"));
        }
    }
    let run = check.run_mut();
    let place = run.place(at_node(node));
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::OperatorCannotBeUsed,
        place,
        Message::new(
            "{operator} at a type that is no number runs a call here, which an operator does not hide: write the call",
        )
        .with("operator", Named::Text(spelling.form().to_owned())),
    );
    if let Some(fix) = fix {
        diagnostic = diagnostic.with_edit(place, fix);
    }
    run.logs.diagnostics.push(diagnostic);
    Stop::Reported
}

/// The name the file writes the instance of a trait at the head of a
/// type by, where the table holds one.
fn instance_written(check: &mut Ck<'_>, trait_: Role, type_: Value<Unknown>) -> Option<String> {
    let (block, member) = check.run_mut().role(trait_)?;
    let trait_ = (std::sync::Arc::as_ptr(block) as usize, member);
    let weak = check.weak_head(type_).ok()?;
    let (Shape::Rigid(former, _), _) = check.shape(weak).ok()? else {
        return None;
    };
    let run = check.run();
    match run.instance((trait_, key_of(&former))) {
        InTable::Declared(Some(block), member) => run
            .names
            .written(block, member)
            .map(|(_, text)| text.to_owned()),
        InTable::Declared(None, member) => run
            .own
            .iter()
            .find(|(_, own)| own.member == Some(member))
            .map(|(name, _)| (*name).to_owned()),
        InTable::RestsOn(..) | InTable::Absent => None,
    }
}

/// The function that decides a comparison of two numbers where it is no
/// proposition.
fn decision(relation: Relation, domain: Domain) -> Option<Role> {
    match domain {
        Domain::Natural => match relation {
            Relation::Less => Some(Role::DecideNaturalLess),
            Relation::LessOrEqual => Some(Role::DecideNaturalLessOrEqual),
            // `!=` deciding two numbers is `decide_not` of `==`.
            Relation::Equal | Relation::NotEqual => Some(Role::DecideNaturalEqual),
        },
        Domain::Integer => match relation {
            Relation::Less => Some(Role::DecideIntegerLess),
            Relation::LessOrEqual => Some(Role::DecideIntegerLessOrEqual),
            Relation::Equal | Relation::NotEqual => Some(Role::DecideIntegerEqual),
        },
        Domain::Part => match relation {
            Relation::Less => Some(Role::DecidePartLess),
            Relation::LessOrEqual => Some(Role::DecidePartLessOrEqual),
            Relation::Equal | Relation::NotEqual => Some(Role::DecidePartEqual),
        },
        // A rational is decided nowhere: it is never in the program.
        Domain::Rational => None,
        Domain::Float => Some(match relation {
            Relation::Less => Role::DecideBefore,
            Relation::LessOrEqual => Role::DecideBeforeOrSame,
            Relation::Equal => Role::DecideSame,
            Relation::NotEqual => Role::DecideNotSame,
        }),
        Domain::Machine => Some(match relation {
            Relation::Less => Role::DecideFixedIntegerLess,
            Relation::LessOrEqual => Role::DecideFixedIntegerLessOrEqual,
            Relation::Equal => Role::DecideFixedIntegerEqual,
            Relation::NotEqual => Role::DecideFixedIntegerNotEqual,
        }),
    }
}

/// Whether a member is the one a role names.
pub(crate) fn plays(
    check: &mut Ck<'_>,
    block: &std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
    role: Role,
) -> bool {
    check
        .run_mut()
        .role(role)
        .is_some_and(|(played, its)| std::sync::Arc::ptr_eq(played, block) && its == member)
}

/// The decision the table gives a proposition by the member at its head
/// (`language/values.md`, Deciding a proposition): the order of a number
/// is decided by the decision of that order at that number, and `Equal`
/// at a number by the decision of its equality. None for any other head.
/// O(the rows).
pub(crate) fn decision_by_head(
    check: &mut Ck<'_>,
    block: &std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
    arguments: Option<luminus_kernel::Arguments>,
) -> Elab<Option<Role>> {
    const DOMAINS: [Domain; 6] = [
        Domain::Natural,
        Domain::Integer,
        Domain::Machine,
        Domain::Part,
        Domain::Rational,
        Domain::Float,
    ];
    for (operation, relation) in [
        (Operation::Less, Relation::Less),
        (Operation::LessOrEqual, Relation::LessOrEqual),
    ] {
        for domain in DOMAINS {
            if let Some(role) = row(operation, domain)
                && plays(check, block, member, role)
            {
                return Ok(decision(relation, domain));
            }
        }
    }
    if let Some(arguments) = arguments
        && arguments.count() == 3
        && plays(check, block, member, Role::Equal)
    {
        let type_ = check.argument_at(arguments, 0)?;
        let numeric = match check.numeric(type_) {
            Ok(numeric) => numeric,
            Err(luminus_kernel::Refusal::Stuck(_)) => return Ok(None),
            Err(luminus_kernel::Refusal::Wrong(wrong)) => return Err(wrong.into()),
        };
        // IEEE 754's `==` is no `Equal`.
        return Ok(Domain::of(numeric)
            .filter(|domain| *domain != Domain::Float)
            .and_then(|domain| decision(Relation::Equal, domain)));
    }
    Ok(None)
}

/// The decision the table gives `Not(Equal(a, b))` at a number whose
/// `!=` has one of its own, the machine's and the floats': `decide_not`
/// of a decision that runs reads its proposition as a key, which an
/// operand of the program is not. None elsewhere.
pub(crate) fn negated_equality(check: &mut Ck<'_>, equal: Value<Unknown>) -> Elab<Option<Role>> {
    let weak = check.weak_head(equal)?;
    let (Shape::Rigid(mentioned, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some(block) = mentioned.block else {
        return Ok(None);
    };
    if arguments.count() != 3 || !plays(check, block, mentioned.member, Role::Equal) {
        return Ok(None);
    }
    let type_ = check.argument_at(arguments, 0)?;
    let numeric = match check.numeric(type_) {
        Ok(numeric) => numeric,
        Err(luminus_kernel::Refusal::Stuck(_)) => return Ok(None),
        Err(luminus_kernel::Refusal::Wrong(wrong)) => return Err(wrong.into()),
    };
    Ok(match Domain::of(numeric) {
        Some(domain @ Domain::Machine) => decision(Relation::NotEqual, domain),
        _ => None,
    })
}

/// The name of the library a comparison stands for: the proposition
/// where a sort is expected, and the function that decides it anywhere
/// else. `Equal` is the equality of any type; an order is the operation
/// of the table at that number.
fn related(relation: Relation, domain: Option<Domain>, proposition: bool) -> Option<Role> {
    match (proposition, relation) {
        // IEEE 754's `==` of two floats, where `0.0 == -0.0`.
        (true, Relation::Equal | Relation::NotEqual) if matches!(domain, Some(Domain::Float)) => {
            Some(Role::Same)
        }
        (true, Relation::Equal | Relation::NotEqual) => Some(Role::Equal),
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
        domain = Domain::of(numeric);
    }
    let (mut left, mut right) = (left, right);
    if domain.is_none() {
        // Else the operand that has a type of its own, read first.
        left = typed(check, left)?;
        right = typed(check, right)?;
        let mut other = None;
        for operand in [&left, &right] {
            match numeric_of(check, operand)? {
                Some(numeric) => {
                    let Operand::Walked { part, .. } = operand else {
                        continue;
                    };
                    domain = Domain::of(numeric);
                    other = domain.is_none().then(|| part.type_());
                    break;
                }
                None => continue,
            }
        }
        if let Some(type_) = other {
            if let Spelling::Function(block, member) = spelling {
                // The function over any instance of its trait.
                return function_called(check, node, block, member, left, right);
            }
            if !matches!(check.standing(), Standing::Erased) {
                let (trait_, field) = operation.trait_and_field();
                return Err(beyond_numbers(
                    check,
                    node,
                    spelling,
                    (trait_, Some(field)),
                    type_,
                    [&left, &right],
                ));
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
        // The function of an operation over any instance of its trait,
        // whose type a later statement may fix: its instance is found at
        // the end of the definition.
        None if let Spelling::Function(block, member) = spelling => {
            return function_called(check, node, block, member, left, right);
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
    let function = library(check, node, name, spelling.form())?;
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
        Sum::Leaf(leaf) if matches!(meet, Domain::Part | Domain::Rational) => Ok(leaf),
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
        Role::NaturalOf
    } else {
        Role::IntegerOf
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
    if an_address(check, &operands)? {
        return addresses(check, node, relation, spelling, operands, proposition);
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
            Operand::Walked { .. },
        ) = (numeric_of(check, operand)?, operand)
        {
            part = Domain::of(numeric);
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
        // A comparison that decides where code runs, at a type that is
        // no number: a call the operator would hide.
        if !proposition
            && domain.is_none()
            && !matches!(check.standing(), Standing::Erased)
            && let Some(type_) = operands.iter().find_map(|operand| match operand {
                Operand::Walked { part, .. } => Some(part.type_()),
                _ => None,
            })
        {
            let trait_ = match relation {
                Relation::Equal => (Role::DecidableEquality, Some("decide")),
                Relation::NotEqual => (Role::DecidableEquality, None),
                Relation::Less | Relation::LessOrEqual => (Role::DecidableOrder, None),
            };
            let [left, right] = &operands;
            return Err(beyond_numbers(
                check,
                node,
                spelling,
                trait_,
                type_,
                [left, right],
            ));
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
    if let Some(meet @ (Domain::Part | Domain::Rational)) = domain
        && sums.iter().any(Option::is_some)
    {
        let former = if matches!(meet, Domain::Part) {
            Role::Part
        } else {
            Role::Rational
        };
        let of = library(check, node, former, spelling.form())?;
        let of = check.as_expected(&of)?;
        for position in 0..2 {
            if let Some(sum) = sums[position].take() {
                operands[position] = folded(check, sum, meet, of)?;
            }
        }
    }
    if let Some(meet @ (Domain::Natural | Domain::Integer)) = domain {
        let written = if meet == Domain::Natural {
            Role::Natural
        } else {
            Role::Integer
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
    let given = if name == Role::Equal {
        vec![(Some("left"), left), (Some("right"), right)]
    } else {
        vec![(Some("a"), left), (Some("b"), right)]
    };
    let form = spelling.form();
    let called = |check: &mut Ck<'_>| {
        let function = library(check, node, name, form)?;
        call_written(check, node, function, given)
    };
    if relation == Relation::NotEqual
        && matches!(
            name,
            Role::DecideNaturalEqual | Role::DecideIntegerEqual | Role::DecidePartEqual
        )
    {
        // `a != b` deciding two numbers is `decide_not` of the decision
        // of `a == b`, its `Objective` a hole the checker decides.
        let part = check.walked_apart(called)?;
        let function = library(check, node, Role::DecideNot, spelling.form())?;
        let decided = Operand::Walked { node, part };
        return call_written(check, node, function, vec![(Some("decided"), decided)]);
    }
    if relation != Relation::NotEqual || !matches!(name, Role::Equal | Role::Same) {
        return called(check);
    }
    // The `Equal` is a part of the `Not`: its events stand there.
    let part = check.walked_apart(called)?;
    // `a != b` is `Not(Equal(a, b))`, and of two floats `Not(Same(a, b))`.
    let function = library(check, node, Role::Not, spelling.form())?;
    let equal = Operand::Walked { node, part };
    call_written(check, node, function, vec![(Some("P"), equal)])
}

/// Whether an operand is an address (`is_pointer`).
fn an_address(check: &mut Ck<'_>, operands: &[Operand; 2]) -> Elab<bool> {
    for operand in operands {
        let Operand::Walked { part, .. } = operand else {
            continue;
        };
        if is_pointer(check, part.type_())? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a type is an address: `Pointer(T)` of the role `Pointer`. False
/// for any other type, and for one that waits.
pub(crate) fn is_pointer(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<bool> {
    if check.waits_on(type_)?.is_some() {
        return Ok(false);
    }
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(of, Some(_)), _) = check.shape(weak)? else {
        return Ok(false);
    };
    Ok(check
        .run_mut()
        .role(Role::Pointer)
        .is_some_and(|(block, member)| {
            member == of.member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block))
        }))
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
) -> Elab<Typed<Unknown>> {
    let form = spelling.form();
    let named = |check: &mut Ck<'_>, name: Role| match check.run_mut().role(name) {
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
            Role::DecideAddressEqual
        } else {
            Role::DecideAddressNotEqual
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
            let function = named(check, Role::AddressOf)?;
            call_written(check, at, function, vec![(Some("at"), operand)])
        })?;
        numbers.push(Operand::Walked { node: at, part });
    }
    let [left, right]: [Operand; 2] = numbers
        .try_into()
        .map_err(|_| Stop::from(luminus_kernel::Wrong::Malformed))?;
    let equal = move |check: &mut Ck<'_>| {
        let function = library(check, node, Role::Equal, form)?;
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
    let function = library(check, node, Role::Not, form)?;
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
        Numeric::Natural => Role::NaturalOf,
        Numeric::Integer => Role::IntegerOf,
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
