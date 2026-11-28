//! Operators and the table of instances (`language/values.md`,
//! Operators; `language/tokens.md`, Traits and instances): each operator
//! is sugar for a name of the library, and so is each operation of a
//! trait of the prelude at a number. This module is the one place that
//! says which.
//!
//! **An operation is the field of an instance** (`language/tokens.md`,
//! Operators). An operator is an `Operation`, and so is the function of the
//! prelude that reads an instance of its trait (`Less`, `minimum`, `sum`,
//! …). At the former the operands' type is headed by, the operation is
//! the member the field of the instance of its trait holds there (`held`):
//! the instance the table gives, read at its binders as variables, its
//! field opened through the functions the instance wrote as members of its
//! own block, to the first member outside it, `natural_sum` for the `sum`
//! of `addition_of_natural`. A field that calls no member of its own, as
//! a default the trait writes, is read as the field: the operation is
//! the instance's field, at the instance's binders left out (`Decides`,
//! `Callee::Field`). A comparison that decides is the field of the
//! `DecidableOrder` or `DecidableEquality` the table gives, and where it
//! gives none, the `ghost` decision of the `Order` (`decision_at`). What a
//! field holds is read where it is asked, from the instance admitted, and
//! kept for the run, which the printer reads to write an operator back
//! (`operator_of_member`). The call is then written as any call
//! (`expression.rs`, `call_written`): what the function owes is a binder
//! the call leaves out, which the end of the statement fills. Where the
//! run has no trait of the operation's role, the operator is LUS1004,
//! naming the form.
//!
//! **A function of an operation.** A call of `Less`, `minimum` or another
//! function of an operation whose entries are its two operands alone is
//! read as its operator is, and is the operation at the number of its operands
//! (`operation_called`): `Less(i, count)` is `i < count`, and
//! `minimum(a, b)` at an integer type is the instruction, with its
//! equation. At a type the table gives no instance, it is the call of the
//! function, its instance given or filled at the end of its statement.
//! Standing unapplied, the name is the operation too (`expression.rs`,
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
//! (`Known::Rational`) are numbers whose instances give `+`, `*` and the
//! exact `/` at a part, and `+`, `-`, `*` and the exact `/` at a
//! rational, which owes a divisor not zero, and the orders.
//!
//! `!=` deciding where the type has no `differ` that runs is `decide_not`
//! of the decision of `==`, whose `Objective` of the proposition is a
//! hole the checker decides (`judgment.rs`).
//!
//! **Floats.** Two floats of one type (`Numeric::Float`) are a number
//! whose instances' `+`, `-`, `*` and `/` are externals of `floats.lus` that
//! give their result and its `Gives`, as an operator of the machine
//! does, and `<`, `<=` and `==` are `Before`, `BeforeOrSame` and `Same`,
//! IEEE 754's, decided by the externals of the module of `Float`: what no
//! instance says (`language/values.md`, Floats). Floats have no order
//! trait.
//!
//! **Addresses.** `==` and `!=` on two `Pointer(T)` compare their
//! numbers: `Equal(address(at = a), address(at = b))` where a sort is
//! expected and `decide_address_equal` elsewhere (`addresses`).
//!
//! Time: O(1) beside the walk of the operands and the rule of the call:
//! an operation is three lookups of the table and, the first time in a
//! run, one read of the instance's field; whatever the program holds.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Expected, Numeric, Shape, Standing, Typed, Value};
use luminus_syntax::{Expression, Node, Operands, TokenKind};
use luminus_terms::Unknown;

use crate::constructors::construct_numbered;
use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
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
        check: &mut Elaborator<'s>,
        what: Held,
    ) -> Elab<
        Option<(
            &'s std::sync::Arc<luminus_terms::Block>,
            luminus_terms::Member,
        )>,
    > {
        let Some(former) = role_key(check, self.former()) else {
            return Ok(None);
        };
        held(check, former, what)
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
        check: &mut Elaborator<'_>,
        block: &std::sync::Arc<luminus_terms::Block>,
        member: luminus_terms::Member,
    ) -> Option<Self> {
        FUNCTIONS.iter().find_map(|(operation, name)| {
            let (found, its) = check.elaboration.role(*name)?;
            (std::sync::Arc::ptr_eq(found, block) && its == member).then_some(*operation)
        })
    }
}

/// The operator a role is written as, where a call of it is one
/// (`printer.rs`): the function of each operation over any instance of
/// its trait, the orders of two floats, which no instance says, and the
/// fractions that write a part and a rational. O(the rows).
pub(crate) fn operator_of(name: Role) -> Option<&'static str> {
    match name {
        Role::PartFraction | Role::RationalFraction => return Some("/"),
        Role::Before => return Some("<"),
        Role::BeforeOrSame => return Some("<="),
        _ => {}
    }
    FUNCTIONS
        .into_iter()
        .find_map(|(operation, function)| (name == function).then(|| operation.symbol())?)
}

/// The operator a member is written as, where a call of it is one
/// (`printer.rs`): the operation the field of an instance read in this
/// run holds (`held`), but the arithmetic of the machine, which gives a
/// tuple and is no operator. O(the fields read).
pub(crate) fn operator_of_member(
    run: &crate::elaboration::Elaboration<'_>,
    block: &std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
) -> Option<&'static str> {
    run.held.iter().find_map(|((_, what), found)| {
        let (its, at, tuple) = (*found)?;
        if !std::sync::Arc::ptr_eq(its, block) || at != member || tuple {
            return None;
        }
        let Held::Operation(operation) = what else {
            return None;
        };
        operation.symbol()
    })
}

/// The member an operation is where its operands are of a type: what
/// the field of the instance of its trait holds at the head of that type;
/// none where the table gives the type none.
pub(crate) fn at_number<'s>(
    check: &mut Elaborator<'s>,
    operation: Operation,
    operand: Value,
) -> Elab<
    Option<(
        &'s std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
    )>,
> {
    let weak = check.weak_head(operand)?;
    let (Shape::Rigid(former, _), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if !is_former(check, &former) {
        return Ok(None);
    }
    held(check, key_of(&former), Held::Operation(operation))
}

/// A member of a block admitted.
type Admitted<'s> = (
    &'s std::sync::Arc<luminus_terms::Block>,
    luminus_terms::Member,
);

/// A member of a block, admitted or the block in work (none).
type MemberOf<'s> = (
    Option<&'s std::sync::Arc<luminus_terms::Block>>,
    luminus_terms::Member,
);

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

/// The key of a role's member: of a block admitted, or of the block in
/// work.
fn role_key(check: &mut Elaborator<'_>, role: Role) -> Option<Key> {
    if let Some((block, member)) = check.elaboration.role(role) {
        return Some((std::sync::Arc::as_ptr(block) as usize, member));
    }
    check
        .elaboration
        .role_in_work(role)
        .map(|member| (0, member))
}

/// The member at the head of a field of an instance, at its binders as
/// variables.
fn field_member<'s>(
    check: &mut Elaborator<'s>,
    target: luminus_terms::Target,
    own: Option<&std::sync::Arc<luminus_terms::Block>>,
    field: &str,
) -> Elab<Option<MemberOf<'s>>> {
    let declared = check.declared_type_of(target)?;
    let mut arguments = Vec::new();
    // Past the binders of each function type to the trait it gives.
    let read = check.goal_head(
        declared,
        &mut |check, function| {
            let mut telescope = check.telescope(function)?;
            while telescope.given() < telescope.count() {
                arguments.push(check.bind(&mut telescope)?);
            }
            Ok::<_, crate::elaboration::Stop>(Some(check.result(&telescope)?))
        },
        &mut |check, head| Ok(check.judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_kernel::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_kernel::GoalHead::Result(result) => result,
        luminus_kernel::GoalHead::Waits(_) => declared,
    };
    let value = crate::unify::applied(check, luminus_kernel::Callee::Member(target), &arguments)?.0;
    // The instance is opened to its record, and its field read as it is.
    let mut value = check.weak_head(value)?;
    while let (Shape::Neutral(neutral), _) = check.shape(value)? {
        match check.unfold(neutral)? {
            Some(next) => value = check.weak_head(next)?,
            None => break,
        }
    }
    let Some(index) = field_index(check, type_, field)? else {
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
    let held = check.argument_at(fields, parameters.count() + index)?;
    head_member(check, held, own)
}

/// The number of the field of that name of a record type.
pub(crate) fn field_index(
    check: &mut Elaborator<'_>,
    type_: Value,
    field: &str,
) -> Elab<Option<usize>> {
    let Some((_, signs)) = crate::expression::field_signs(check, type_)? else {
        return Ok(None);
    };
    Ok(signs
        .iter()
        .position(|sign| sign.name.as_deref() == Some(field)))
}

/// The instance the table gives at the slot of a field's trait and a
/// former, admitted, with the number of the field and how many binders
/// the instance has: what decides where the field calls no member of its
/// own, as a default the trait writes. None where the table gives none
/// there. O(the binders of the instance and the fields of its trait).
fn instance_field<'s>(
    check: &mut Elaborator<'s>,
    former: Key,
    held: Held,
) -> Elab<Option<Field<'s>>> {
    let Some(&(role, field, _)) = HELD.iter().find(|(_, _, what)| *what == held) else {
        return Ok(None);
    };
    let Some(trait_) = role_key(check, role) else {
        return Ok(None);
    };
    let InTable::Declared(Some(block), member) = check.elaboration.instance((trait_, former))
    else {
        return Ok(None);
    };
    let target = check.writer_mut().import(block, member);
    // The field is read off the instance's type, and what reading did is
    // taken back.
    let tried = crate::elaboration::attempt(check, |check| {
        let read = (|| {
            let mut type_ = check.declared_type_of(target)?;
            let mut binders = 0;
            while let Value::FunctionType(_) = check.weak_head(type_)? {
                let mut telescope = check.telescope(type_)?;
                while telescope.given() < telescope.count() {
                    check.bind(&mut telescope)?;
                    binders += 1;
                }
                type_ = check.result(&telescope)?;
            }
            Ok::<_, Stop>(field_index(check, type_, field)?.map(|index| (index, binders)))
        })();
        Ok(crate::elaboration::Tried::<(), _>::GivenUp(read))
    })?;
    let read = match tried {
        crate::elaboration::Tried::GivenUp(read) => read,
        crate::elaboration::Tried::Kept(()) => Ok(None),
    };
    Ok(read?.map(|(index, binders)| Field {
        instance: (block, member),
        binders,
        index: index as u32,
    }))
}

/// The field of an instance: the instance, how many binders it has, and
/// the number of the field.
#[derive(Clone, Copy)]
pub(crate) struct Field<'s> {
    pub(crate) instance: Admitted<'s>,
    pub(crate) binders: usize,
    pub(crate) index: u32,
}

/// What decides a relation at a former: the member the field of the
/// instance holds where the field is a call of one, and the field itself
/// otherwise.
#[derive(Clone, Copy)]
pub(crate) enum Decides<'s> {
    Member(Admitted<'s>),
    Field(Field<'s>),
}

/// What a field of the instance at a former decides, by the member it
/// holds or as the field. None where the table gives no instance there.
fn decides<'s>(check: &mut Elaborator<'s>, former: Key, held_: Held) -> Elab<Option<Decides<'s>>> {
    if let Some(found) = held(check, former, held_)? {
        return Ok(Some(Decides::Member(found)));
    }
    Ok(instance_field(check, former, held_)?.map(Decides::Field))
}

/// The member a value calls: itself where it is a member, the head of a
/// call and of what a call is projected to, and the body of a function at
/// its binders as variables. A value a `match` takes apart calls none: it
/// is what a branch gives, not the call it matched. A member of `own`, the
/// block of the instance, is one of the instance's own definitions, a
/// function it wrote as a member of its own, and is opened: the member
/// the instance holds is the first outside it. A loop over the steps.
fn head_member<'s>(
    check: &mut Elaborator<'s>,
    value: Value,
    own: Option<&std::sync::Arc<luminus_terms::Block>>,
) -> Elab<Option<MemberOf<'s>>> {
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
                let mut eliminated = Some(neutral);
                while let Some(at) = eliminated {
                    let read = check.neutral(at);
                    if let Some(
                        luminus_kernel::EliminationShape::Match(_)
                        | luminus_kernel::EliminationShape::Take(..),
                    ) = read.elimination
                    {
                        return Ok(None);
                    }
                    eliminated = read.of;
                }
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
    check: &mut Elaborator<'s>,
    former: Key,
    held: Held,
) -> Elab<
    Option<(
        &'s std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
    )>,
> {
    if crate::kept::reads_kept(check)
        && let Some(found) = check.elaboration.held.get(&(former, held))
    {
        return Ok(found.map(|(block, member, _)| (block, member)));
    }
    let Some(&(role, field, _)) = HELD.iter().find(|(_, _, what)| *what == held) else {
        return Ok(None);
    };
    let Some(trait_) = role_key(check, role) else {
        return Ok(None);
    };
    let found = match check.elaboration.instance((trait_, former)) {
        InTable::Declared(Some(block), member) => {
            let target = check.writer_mut().import(block, member);
            let tried = crate::elaboration::attempt(check, |check| {
                Ok(crate::elaboration::Tried::<(), _>::GivenUp(field_member(
                    check,
                    target,
                    Some(block),
                    field,
                )))
            })?;
            let found = match tried {
                crate::elaboration::Tried::GivenUp(found) => found,
                crate::elaboration::Tried::Kept(()) => Ok(None),
            };
            match found? {
                Some((Some(block), member)) => {
                    Some((block, member, gives_tuple(check, block, member)?))
                }
                _ => None,
            }
        }
        InTable::Declared(None, _) | InTable::RestsOn(..) | InTable::Absent => None,
    };
    check.elaboration.held.insert((former, held), found);
    Ok(found.map(|(block, member, _)| (block, member)))
}

/// Reads the operation each instance at a number of the language holds,
/// into the run's memo (`held`), so that the printer writes an operator
/// for a call of one that a term of another block holds. A few lookups,
/// once in a run.
pub(crate) fn read_number_operations(check: &mut Elaborator<'_>) {
    const DOMAINS: [Domain; 6] = [
        Domain::Natural,
        Domain::Integer,
        Domain::Machine,
        Domain::Part,
        Domain::Rational,
        Domain::Float,
    ];
    for domain in DOMAINS {
        for (_, _, what) in HELD {
            if let Held::Operation(_) = what {
                let _ = domain.held(check, what);
            }
        }
    }
}

/// Whether a member gives a tuple: the result and its equation, as an
/// operation of the machine does, which is no operator where it is
/// printed.
fn gives_tuple<'s>(
    check: &mut Elaborator<'s>,
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
) -> Elab<bool> {
    let target = check.writer_mut().import(block, member);
    let mut type_ = check.declared_type_of(target)?;
    while let Value::FunctionType(_) = check.weak_head(type_)? {
        let mut telescope = check.telescope(type_)?;
        while telescope.given() < telescope.count() {
            check.bind(&mut telescope)?;
        }
        type_ = check.result(&telescope)?;
    }
    let weak = check.weak_head(type_)?;
    Ok(matches!(check.shape(weak)?.0, Shape::TupleType))
}

/// What a member is the field of, where it is one: the field and the
/// former, of the instance at the head of the type of its last binder
/// that `HELD` reads. For the printer, which writes an operator in its
/// place. O(the fields `HELD` names).
pub(crate) fn held_by<'s>(
    check: &mut Elaborator<'s>,
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
) -> Elab<Option<(Held, Key)>> {
    let target = check.writer_mut().import(block, member);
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
pub(crate) fn key_of(mentioned: &luminus_kernel::Mentioned<'_>) -> Key {
    (
        mentioned
            .block
            .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        mentioned.member,
    )
}

/// Whether a rigid head is a declared former: a `type`, or an `external`
/// that gives a sort. A constructor is none.
pub(crate) fn is_former(check: &Elaborator<'_>, mentioned: &luminus_kernel::Mentioned<'_>) -> bool {
    use luminus_terms::Read as _;
    matches!(
        match mentioned.block {
            Some(block) => block.declaration(mentioned.member),
            None => check.writer().declaration(mentioned.member),
        },
        Some(
            luminus_terms::Declaration::Former { .. } | luminus_terms::Declaration::External { .. }
        )
    )
}

/// The slot of the table a type is at (`language/tokens.md`, The table
/// of instances): its head, a declared former, which is the trait, and
/// the former at the head of its first argument, of the body of that
/// argument where it is a family (`Check::family_head`). None where the type is
/// no such application; the unknown it waits on where the head of its
/// first argument is still open.
///
/// # Errors
///
/// What reading the type refuses.
pub(crate) fn slot_of(
    check: &mut Elaborator<'_>,
    type_: Value,
) -> Result<Option<Slot>, luminus_kernel::Refusal> {
    // A judgment by its former, before a definition of one, as `NoSize`,
    // unfolds to what it states.
    let (trait_, argument) = if let Some((judgment, argument)) = check.judgment_goal(type_)?
        && let Some(role) = crate::roles::Role::of_judgment(judgment)
        && let Some((block, member)) = check.elaboration.role(role)
    {
        ((std::sync::Arc::as_ptr(block) as usize, member), argument)
    } else {
        let weak = check.weak_head(type_)?;
        let (Shape::Rigid(trait_, Some(arguments)), _) = check.shape(weak)? else {
            return Ok(None);
        };
        if arguments.count() == 0 || !is_former(check, &trait_) {
            return Ok(None);
        }
        (key_of(&trait_), check.argument_at(arguments, 0)?)
    };
    // A trait at a family of tokens, as `Fractional`, is at the former
    // the family's body is headed by.
    let weak = check.family_head(argument)?;
    if let Some(unknown) = check.waits_on(weak)? {
        return Err(luminus_kernel::Refusal::Stuck(unknown));
    }
    match check.shape(weak)? {
        (Shape::Rigid(former, _), _) if is_former(check, &former) => {
            Ok(Some((trait_, key_of(&former))))
        }
        _ => Ok(None),
    }
}

impl<'s> crate::elaboration::Elaboration<'s> {
    /// The instance at a slot, as whoever reads the table outside this
    /// module takes it: the member, of a block admitted or of the block in
    /// work, or none where the table holds none. An instance whose
    /// declaration failed may be the one, so what asked rests on it, and
    /// that is its error (`resolve::untyped`): no reader takes a failed
    /// instance for none, since `instance` is this module's.
    pub(crate) fn instance_told(
        &mut self,
        slot: Slot,
    ) -> Result<Option<Instanced<'s>>, crate::elaboration::Stop> {
        match self.instance(slot) {
            InTable::Declared(block, member) => Ok(Some((block, member))),
            InTable::Absent => Ok(None),
            InTable::RestsOn(name, failure) => Err(crate::resolve::untyped(self, name, failure)),
        }
    }
}

/// An instance the table holds: a member of a block admitted, or of the
/// block in work where the block is none.
pub(crate) type Instanced<'s> = (
    Option<&'s std::sync::Arc<luminus_terms::Block>>,
    luminus_terms::Member,
);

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

    pub(in crate::operators) fn instance(&self, slot: Slot) -> InTable<'s> {
        let keyed = |(address, member): crate::names::Key| match address {
            0 => Some((None, member)),
            address => Some((Some(std::sync::Arc::clone(self.block_at(address)?)), member)),
        };
        if let (Some(trait_), Some(former)) = (keyed(slot.0), keyed(slot.1)) {
            crate::outside::Asking::ask(
                &self.asked,
                crate::outside::Asked::Instance(trait_, former),
            );
        }
        self.instance_unasked(slot)
    }

    /// The instance at a slot as `instance` finds it, with no question
    /// noted: for a row a rule asked, which is the read (`roles.rs`,
    /// `rows_told`).
    pub(crate) fn instance_unasked(&self, slot: Slot) -> InTable<'s> {
        if let Some((_, member)) = self.instances_in_work.iter().find(|(at, _)| *at == slot) {
            return InTable::Declared(None, *member);
        }
        let names: &'s crate::names::Names = self.names;
        let program: &'s crate::names::Program = self.program;
        let own = |address: usize| address == 0 || names.holds(address);
        match crate::outside::instance(names, program, slot) {
            crate::outside::Instance::Declared(block, member) => {
                InTable::Declared(Some(block), member)
            }
            // A failed instance of the block in work comes before one of
            // the file or of another module.
            _ if (own(slot.0.0) || own(slot.1.0)) && !self.instances_failed.is_empty() => {
                InTable::RestsOn(self.instances_failed[0].0, None)
            }
            crate::outside::Instance::RestsOn(name, failure) => {
                InTable::RestsOn(name, Some(failure))
            }
            crate::outside::Instance::Absent => InTable::Absent,
        }
    }
}

/// Whether the table may fill a binder of a type: a declared former
/// applied to a type, whose head a call may fix at any former. A binder
/// of it that writes `= _` is found there, at a call whose former has an
/// instance.
pub(crate) fn of_the_table(check: &mut Elaborator<'_>, type_: Value) -> bool {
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
    check: &mut Elaborator<'_>,
    _: &crate::unify::ByStages,
    unknown: Unknown,
    type_: Value,
) -> Elab<bool> {
    let slot = match slot_of(check, type_) {
        Ok(Some(slot)) => slot,
        Ok(None) | Err(luminus_kernel::Refusal::Stuck(_)) => return Ok(false),
        Err(luminus_kernel::Refusal::Wrong(wrong) | luminus_kernel::Refusal::Differs(wrong, _)) => {
            return Err(wrong.into());
        }
    };
    let (block, member) = match check.elaboration.instance(slot) {
        InTable::Absent => return Ok(false),
        InTable::RestsOn(name, failure) => {
            return Err(crate::resolve::untyped(
                &mut check.elaboration,
                name,
                failure,
            ));
        }
        InTable::Declared(block, member) => (block, member),
    };
    let at = crate::elaboration::unknowns(check).entry(unknown).place.at;
    // The chain of goals above this one.
    let mut above = check.elaboration.premises.get(&unknown).copied();
    while let Some((parent, parent_slot, parent_type)) = above {
        if parent_slot == slot {
            let same = matches!(
                crate::elaboration::attempt(check, |check| {
                    Ok(crate::elaboration::Tried::<(), _>::GivenUp(
                        crate::unify::fit(check, type_, parent_type).is_ok()
                            && crate::unify::fit(check, parent_type, type_).is_ok(),
                    ))
                })?,
                crate::elaboration::Tried::GivenUp(true)
            );
            if same {
                return Err(check.elaboration.error_found_by(
                    Code::TypeMismatch,
                    "tokens.md#traits-and-instances",
                    at,
                    Message::new(
                        "the instance the table gives here asks, through its premises, for itself: the chain of instances does not end",
                    ),
                ));
            }
        }
        above = check.elaboration.premises.get(&parent).copied();
    }
    let target = match block {
        Some(block) => check.writer_mut().import(block, member),
        None => luminus_terms::Target::Own(member),
    };
    // Given up where the instance is of another type (true), or does
    // not solve the unknown (false).
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
        let (arguments, instance_type, offered) = applied(check, target, at)?;
        for (premise, _, type_of) in &arguments {
            check
                .elaboration
                .premises
                .insert(*premise, (unknown, slot, *type_of));
        }
        // A judgment is compared by the type it is of, before a definition
        // of one unfolds.
        let (offered_type, asked_type) = match (
            check.judgment_goal(instance_type)?,
            check.judgment_goal(type_)?,
        ) {
            (Some((_, offered)), Some((_, asked))) => (offered, asked),
            _ => (instance_type, type_),
        };
        if crate::unify::fits_or_waits(check, offered_type, asked_type).is_err() {
            return Ok(Tried::GivenUp(true));
        }
        Ok(match check.solve_to(unknown, offered, None)?.is_ok() {
            true => Tried::Kept(()),
            false => Tried::GivenUp(false),
        })
    })?;
    if let Tried::GivenUp(true) = tried {
        let written = crate::printer::printed(check, type_);
        return Err(check.elaboration.error_found_by(
            Code::TypeMismatch,
            "tokens.md#traits-and-instances",
            at,
            Message::new("the instance the table gives at the head of `{type}` is of another type")
                .with("type", Named::Text(written)),
        ));
    }
    Ok(matches!(tried, Tried::Kept(())))
}

/// The binders of a member applied, each an unknown with its value and
/// its type, the result type, and the member applied to them.
pub(crate) type Applied = (Vec<(Unknown, Value, Value)>, Value, Value);

/// A member applied with each binder left out, an unknown the end of the
/// statement fills, made at `at`: each unknown with its value and its
/// type, the result type, and the application. Whoever applies it fixes
/// what it can by unifying that result with the type it asks. The types
/// are read under the one mention the application writes, so what fills
/// a binder is typed at the levels the kernel reads it at.
pub(crate) fn applied(
    check: &mut Elaborator<'_>,
    target: luminus_terms::Target,
    at: crate::names::At,
) -> Elab<Applied> {
    let (member, type_) =
        crate::unify::applied(check, luminus_kernel::Callee::Member(target), &[])?;
    let mut arguments = Vec::new();
    let mut applied = member;
    // Each function type is one call, up to the judgment or the trait it
    // gives: a judgment defined as a function type, as `Plain`, is the
    // instance's result and no binder of it.
    let read = check.goal_head(
        type_,
        &mut |check, function| {
            let mut telescope = check.telescope(function)?;
            let mut values = Vec::new();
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
                crate::unify::give_fitted(check, &mut telescope, value)?;
                arguments.push((unknown, value, expected.type_()));
                values.push(value);
            }
            if !values.is_empty() {
                applied =
                    crate::unify::applied(check, luminus_kernel::Callee::Value(applied), &values)?
                        .0;
            }
            Ok::<_, crate::elaboration::Stop>(Some(check.result(&telescope)?))
        },
        &mut |check, head| Ok(check.judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_kernel::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_kernel::GoalHead::Result(result) => result,
        luminus_kernel::GoalHead::Waits(_) => type_,
    };
    Ok((arguments, type_, applied))
}

/// Where the table gives the number of an operation no instance of its
/// trait holding it: LUS1004 where the run has no trait of that role,
/// naming the form, and LUS2001 where the number has no instance of it,
/// as a part has no `-`.
fn no_instance(
    check: &mut Elaborator<'_>,
    node: Node,
    spelling: Spelling<'_>,
    operation: Operation,
    domain: Domain,
) -> Stop {
    let role = HELD
        .iter()
        .find(|(_, _, what)| *what == Held::Operation(operation))
        .map(|(role, _, _)| *role);
    if let Some(role) = role
        && role_key(check, role).is_none()
    {
        return crate::literals::missing(check, node, role, spelling.form());
    }
    if role_key(check, domain.former()).is_none() {
        return crate::literals::missing(check, node, domain.former(), spelling.form());
    }
    check.elaboration.error_found_by(
        Code::TypeMismatch,
        "values.md#operators",
        at_node(node),
        Message::new("{operator} is no operation of this number: the table gives it no instance of the trait that holds it")
            .with("operator", Named::Text(spelling.form().to_owned())),
    )
}

/// LUS2016 at an operator where code runs, at a type that is no number
/// of the table (`language/values.md`, Where an operator stands): its
/// operation is neither erased nor an instruction, so the operator would
/// hide a call. Where the table gives the type an instance of the trait,
/// the fix writes the call through that instance's field, `field`, with
/// the operands as its entries; with no such field, or no instance, the
/// error has no fix.
fn beyond_numbers(
    check: &mut Elaborator<'_>,
    node: Node,
    spelling: Spelling<'_>,
    (trait_, field): (Role, Option<&'static str>),
    type_: Value,
    operands: [&Operand; 2],
) -> Stop {
    let mut fix = None;
    if let Some(field) = field
        && let Some(written) = instance_written(check, trait_, type_)
    {
        let statement = check.elaboration.statement;
        let texts: Option<Vec<&str>> = operands
            .iter()
            .map(|operand| match operand {
                Operand::Node(node) | Operand::Walked { node, .. } => {
                    Some(statement.node_text(*node))
                }
                Operand::LeftOut(_) | Operand::Value { .. } | Operand::Values { .. } => None,
            })
            .collect();
        if let Some([a, b]) = texts.as_deref() {
            fix = Some(format!("{written}.{field}(a = {a}, b = {b})"));
        }
    }
    let run = &mut check.elaboration;
    let place = run.place(at_node(node));
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::OperatorCannotBeUsed,
        place,
        Message::new(
            "{operator} at a type that is no number runs a call here, which an operator does not hide: write the call",
        )
        .with("operator", Named::Text(spelling.form().to_owned())),
    )
    .found_by("values.md#operators");
    if let Some(fix) = fix {
        diagnostic = diagnostic.with_edit(place, fix);
    }
    run.logs.diagnostics.push(diagnostic);
    Stop::Reported
}

/// The name the file writes the instance of a trait at the head of a
/// type by, where the table holds one.
fn instance_written(check: &mut Elaborator<'_>, trait_: Role, type_: Value) -> Option<String> {
    let (block, member) = check.elaboration.role(trait_)?;
    let trait_ = (std::sync::Arc::as_ptr(block) as usize, member);
    let weak = check.weak_head(type_).ok()?;
    let (Shape::Rigid(former, _), _) = check.shape(weak).ok()? else {
        return None;
    };
    let run = &check.elaboration;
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

/// Whether a member is the one a role names.
pub(crate) fn plays(
    check: &mut Elaborator<'_>,
    block: &std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
    role: Role,
) -> bool {
    check
        .elaboration
        .role(role)
        .is_some_and(|(played, its)| std::sync::Arc::ptr_eq(played, block) && its == member)
}

/// The decision of a comparison at a former: the field of its
/// `DecidableOrder` or `DecidableEquality` that runs, and where it has
/// none, the `ghost` one of its `Order` (`language/tokens.md`, Operators).
/// `!=` with no decision of its own is the negation of `==`: the second
/// says so. None where the former has neither.
fn decision_at<'s>(
    check: &mut Elaborator<'s>,
    former: Key,
    relation: Relation,
) -> Elab<Option<(Decides<'s>, bool)>> {
    if let Some(found) = decides(check, former, Held::Decision(relation))? {
        return Ok(Some((found, false)));
    }
    let (relation, negated) = match relation {
        Relation::NotEqual => (Relation::Equal, true),
        other => (other, false),
    };
    Ok(decides(check, former, Held::Ghost(relation))?.map(|found| (found, negated)))
}

/// The decision the table gives a proposition by the member at its head
/// (`language/values.md`, Deciding a proposition): the order of a type is
/// decided by the decision of that order, and `Equal` at a type by the
/// decision of its equality. None for any other head, and where the
/// decision is the negation of another.
pub(crate) fn decision_by_head<'s>(
    check: &mut Elaborator<'s>,
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
    arguments: Option<luminus_kernel::Arguments>,
) -> Elab<Option<Decides<'s>>> {
    if let Some(arguments) = arguments
        && arguments.count() == 3
        && plays(check, block, member, Role::Equal)
    {
        let type_ = check.argument_at(arguments, 0)?;
        let weak = check.weak_head(type_)?;
        let (Shape::Rigid(former, _), _) = check.shape(weak)? else {
            return Ok(None);
        };
        if !is_former(check, &former) {
            return Ok(None);
        }
        return Ok(
            match decision_at(check, key_of(&former), Relation::Equal)? {
                Some((found, false)) => Some(found),
                _ => None,
            },
        );
    }
    let Some((Held::Operation(operation), former)) = held_by(check, block, member)? else {
        return Ok(None);
    };
    let Some(relation) = operation.relation() else {
        return Ok(None);
    };
    Ok(match decision_at(check, former, relation)? {
        Some((found, false)) => Some(found),
        _ => None,
    })
}

/// The decision of `Not(Equal(a, b))` at a type whose `!=` runs, a field
/// of its `DecidableEquality`: `decide_not` of a decision that runs reads
/// its proposition as a key, which an operand of the program is not.
/// None elsewhere.
pub(crate) fn negated_equality<'s>(
    check: &mut Elaborator<'s>,
    equal: Value,
) -> Elab<Option<Decides<'s>>> {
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
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(former, _), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if !is_former(check, &former) {
        return Ok(None);
    }
    decides(check, key_of(&former), Held::Decision(Relation::NotEqual))
}

/// What an operation is written as: a role of the library, where no
/// instance says it (`Equal`, the orders of two floats), or the member a
/// field of an instance holds.
#[derive(Clone, Copy)]
enum Callee<'s> {
    Role(Role),
    Member(
        &'s std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
    ),
    /// The field of an instance that calls no member of its own: the
    /// instance, its binders left out, projected to the field.
    Field(Field<'s>),
}

impl<'s> Callee<'s> {
    /// The callee, mentioned where the operation stands.
    fn typed(self, check: &mut Elaborator<'s>, node: Node, form: &'static str) -> Elab<Typed> {
        match self {
            Self::Role(role) => library(check, node, role, form),
            Self::Member(block, member) => crate::resolve::member(check, block, member),
            Self::Field(field) => {
                let (block, member) = field.instance;
                let instance = crate::resolve::member(check, block, member)?;
                let instance = match field.binders {
                    0 => instance,
                    _ => call_written(check, node, instance, Vec::new())?,
                };
                field_written(check, instance, field.index)
            }
        }
    }
}

/// The number system numbers meet in (`language/values.md`, Propositions
/// over numbers): the `Integer` where one is an `Integer`, a word of a
/// signed type or of a sign not known, or a number below zero, and the
/// `Natural` otherwise. Operands meet so, and arguments of one binder
/// whose type is open where nothing runs (`expression.rs`, `call`).
pub(crate) fn number_meet(kinds: impl IntoIterator<Item = Numeric>, below_zero: bool) -> Domain {
    let integer = below_zero
        || kinds.into_iter().any(|kind| {
            matches!(
                kind,
                Numeric::Integer
                    | Numeric::Fixed {
                        signed: None | Some(true),
                        ..
                    }
            )
        });
    if integer {
        Domain::Integer
    } else {
        Domain::Natural
    }
}

/// What a comparison stands for: the proposition where a sort is
/// expected, and the function that decides it anywhere else, with
/// whether that decides the negation, `!=` as `decide_not` of `==`.
/// `Equal` is the equality of any type; an order and a decision are the
/// fields of the instances at the former of the operands. Two floats are
/// what no instance says: IEEE 754's orders and `Same`.
fn related<'s>(
    check: &mut Elaborator<'s>,
    relation: Relation,
    domain: Option<Domain>,
    proposition: bool,
) -> Elab<Option<(Callee<'s>, bool)>> {
    let float = matches!(domain, Some(Domain::Float));
    Ok(match (proposition, relation) {
        // IEEE 754's `==` of two floats, where `0.0 == -0.0`.
        (true, Relation::Equal | Relation::NotEqual) if float => {
            Some((Callee::Role(Role::Same), false))
        }
        (true, Relation::Equal | Relation::NotEqual) => Some((Callee::Role(Role::Equal), false)),
        (true, Relation::Less) if float => Some((Callee::Role(Role::Before), false)),
        (true, Relation::LessOrEqual) if float => Some((Callee::Role(Role::BeforeOrSame), false)),
        (false, relation) if float => Some((
            Callee::Role(match relation {
                Relation::Less => Role::DecideBefore,
                Relation::LessOrEqual => Role::DecideBeforeOrSame,
                Relation::Equal => Role::DecideSame,
                Relation::NotEqual => Role::DecideNotSame,
            }),
            false,
        )),
        (true, Relation::Less) => domain
            .map(|domain| domain.held(check, Held::Operation(Operation::Less)))
            .transpose()?
            .flatten()
            .map(|(block, member)| (Callee::Member(block, member), false)),
        (true, Relation::LessOrEqual) => domain
            .map(|domain| domain.held(check, Held::Operation(Operation::LessOrEqual)))
            .transpose()?
            .flatten()
            .map(|(block, member)| (Callee::Member(block, member), false)),
        (false, relation) => {
            let Some(former) = domain.and_then(|domain| role_key(check, domain.former())) else {
                return Ok(None);
            };
            decision_at(check, former, relation)?.map(|(decides, negated)| {
                let callee = match decides {
                    Decides::Member((block, member)) => Callee::Member(block, member),
                    Decides::Field(field) => Callee::Field(field),
                };
                (callee, negated)
            })
        }
    })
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
/// Whether a part is a number literal below zero.
pub(crate) fn below_zero(check: &Elaborator<'_>, node: Node) -> bool {
    is_literal(check, &Operand::Node(node)) == Some(true)
}

fn is_literal(check: &Elaborator<'_>, operand: &Operand) -> Option<bool> {
    let Operand::Node(node) = operand else {
        return None;
    };
    let statement = check.elaboration.statement;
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
fn is_arithmetic(check: &Elaborator<'_>, node: Node) -> bool {
    matches!(
        check.elaboration.statement.expression(grouped(check, node)),
        Expression::Operation { level, .. } if level != luminus_syntax::Level::Comparison
    )
}

/// What a block with no statement inside an expression groups: the
/// block only groups (`language/values.md`, Hoisting), so an operator of
/// arithmetic inside it counts as its leaves. A loop over the blocks.
fn grouped(check: &Elaborator<'_>, mut node: Node) -> Node {
    let statement = check.elaboration.statement;
    while let Expression::Block {
        mut items,
        has_value: true,
    } = statement.expression(node)
        && let (Some(value), None) = (items.next(), items.next())
    {
        node = value;
    }
    node
}

/// An operand walked, where it has a type of its own. One that takes its
/// type from where it stands is walked once the operation is known.
fn typed(check: &mut Elaborator<'_>, operand: Operand) -> Elab<Operand> {
    match operand {
        Operand::Node(node) if !takes_its_type(check, node) => walked(check, node),
        other => Ok(other),
    }
}

/// Whether a part has no type of its own but the one where it stands: a
/// number or a constructor written as it stands, an operator of
/// arithmetic over such parts, and a block that is only its value, one
/// of those. A loop over a stack of its own.
pub(crate) fn takes_its_type(check: &Elaborator<'_>, node: Node) -> bool {
    let statement = check.elaboration.statement;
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
fn numeric_of(check: &mut Elaborator<'_>, operand: &Operand) -> Elab<Option<Numeric>> {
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
    check: &mut Elaborator<'s>,
    node: Node,
    operands: Operands<'s>,
    asked: Option<Expected>,
    read: Read,
) -> Elab<Typed> {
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
        let walk = |check: &mut Elaborator<'s>| match Operation::of_arithmetic(operator) {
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
    check: &mut Elaborator<'s>,
    node: Node,
    operation: Operation,
    spelling: Spelling<'s>,
    [left, right]: [Operand; 2],
    expected: Option<Value>,
    whole: bool,
) -> Elab<Typed> {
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
            return Err(check.elaboration.error_found_by(
                Code::TypeMismatch,
                "values.md#operators",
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
            return Err(check.elaboration.error_found_by(
                Code::CannotInfer,
                "values.md#literals",
                at_node(node),
                Message::new(
                    "nothing gives the type of the operands of {operator}: no integer type is the default",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            ));
        }
    };
    let name = match (domain.held(check, Held::Operation(operation))?, spelling) {
        (Some((block, member)), _) => Callee::Member(block, member),
        // The table gives the number no instance of the trait: the
        // function over the instance its call is given.
        (None, Spelling::Function(block, member)) => {
            return function_called(check, node, block, member, left, right);
        }
        (None, Spelling::Operator(_)) => {
            return Err(no_instance(check, node, spelling, operation, domain));
        }
    };
    let function = name.typed(check, node, spelling.form())?;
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
    check: &mut Elaborator<'_>,
    node: Node,
    began: &luminus_kernel::Began,
    typed: Typed,
) -> Elab<Typed> {
    // In what the checker computes, the top level among it, the call
    // stands in place; and where nothing runs, but in a statement of its
    // own there: in a type or an erased argument it is the call in
    // place, and its equation is no hypothesis (`language/values.md`,
    // Hoisting).
    let in_place = match check.standing() {
        Standing::Constant { .. } => true,
        Standing::Erased => !crate::front::erased_statement_here(check),
        _ => false,
    } || !check.elaboration.context.any::<crate::front::Front>();
    let typed = if in_place {
        typed
    } else {
        match crate::front::bound(check, node, began, typed)? {
            Ok(name) => name,
            Err(_) => {
                return Err(check.elaboration.error_found_by(
                    Code::OperatorCannotBeUsed,
                    "values.md#operators",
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
fn leaves(check: &mut Elaborator<'_>, node: Node) -> Elab<Sum> {
    let statement = check.elaboration.statement;
    let node = grouped(check, node);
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
fn folded(check: &mut Elaborator<'_>, sum: Sum, meet: Domain, of: Expected) -> Elab<Operand> {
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
pub(crate) fn met(
    check: &mut Elaborator<'_>,
    node: Node,
    form: &'static str,
    operand: Operand,
    meet: Domain,
    of: Expected,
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
                return Err(check.elaboration.error_found_by(
                    Code::TypeMismatch,
                    "values.md#operators",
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
                let non_negative = luminus_kernel::enumerations::IntegerForm::NonNegative.number();
                construct_numbered(check, node, of, non_negative, |check, asked| {
                    checked(check, node, part, asked)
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
    check: &mut Elaborator<'s>,
    node: Node,
    relation: Relation,
    spelling: Spelling<'s>,
    left: Operand,
    right: Operand,
    proposition: bool,
) -> Elab<Typed> {
    compared(
        check,
        node,
        relation,
        spelling,
        [left, right],
        proposition,
        false,
    )
}

/// A comparison, as `comparison`. An operand whose type waits on an
/// unknown has a type, not known yet, and is no operand with no type of
/// its own: where no other operand has a type known, the comparison
/// waits on it (`walk.rs`) and reads it once it is solved. `forced` says the definition ends, where a type nothing
/// gave is a number's, as a literal's is (`language/values.md`,
/// Literals).
pub(crate) fn compared<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    relation: Relation,
    spelling: Spelling<'s>,
    [left, right]: [Operand; 2],
    proposition: bool,
    forced: bool,
) -> Elab<Typed> {
    // What each operand is, before either is walked against a type. In
    // a proposition an operator of arithmetic is a number, whatever its
    // leaves are: they are walked, and the operator is written once the
    // type the operands meet in is known. Where the comparison decides,
    // it is walked as any operand, and is the machine's on two words.
    let arithmetic = [&left, &right].map(|operand| match operand {
        Operand::Node(node) => proposition && is_arithmetic(check, *node),
        Operand::Walked { .. }
        | Operand::LeftOut(_)
        | Operand::Value { .. }
        | Operand::Values { .. } => false,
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
    // Where no operand has a type known, one whose type waits on an
    // unknown makes the comparison wait, an equation as an order: it
    // reads that type once it is known, as no literal would give it one,
    // since the type says what the operands meet in and which instance
    // decides them.
    if !forced && sums.iter().all(Option::is_none) {
        let mut waits = None;
        for operand in &operands {
            match operand {
                Operand::Walked { part, .. } => match check.waits_on(part.type_())? {
                    Some(on) => waits = Some(on),
                    None => {
                        waits = None;
                        break;
                    }
                },
                Operand::Node(_)
                | Operand::LeftOut(_)
                | Operand::Value { .. }
                | Operand::Values { .. } => {}
            }
        }
        if let Some(on) = waits {
            // The comparison's type is found when it is walked, and met
            // with what it stands in then, as where it is walked at once.
            let type_ = crate::expression::unknown_type(check, at_node(node))?;
            let expected = check.as_expected(&type_)?;
            let step = crate::walk::Step::Compare {
                node,
                relation,
                spelling,
                operands,
                proposition,
                expected,
            };
            return crate::walk::postpone(check, step, Some(expected), on, at_node(node));
        }
    }
    let kinds = [
        numeric_of(check, &operands[0])?,
        numeric_of(check, &operands[1])?,
    ];
    // An operator of arithmetic is of the `Integer` where a leaf of it
    // is one, is a word of a signed type or of a sign not known, or is
    // a number below zero.
    let mut leaf_kinds = Vec::new();
    for sum in sums.iter().flatten() {
        let mut work = vec![sum];
        while let Some(sum) = work.pop() {
            match sum {
                Sum::Chain(_, parts) => work.extend(parts.iter().map(|(_, part)| part)),
                Sum::Leaf(leaf) => {
                    negative |= is_literal(check, leaf) == Some(true);
                    leaf_kinds.extend(numeric_of(check, leaf)?);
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
    // Two operands with no type of their own, which nothing gives one:
    // where nothing runs they are numbers of the checker (`values.md`,
    // Literals), and nothing read waits, so this is what the end of the
    // definition would decide.
    let numbers_where_nothing_runs = operands
        .iter()
        .all(|operand| matches!(operand, Operand::Node(_)))
        && sums.iter().all(Option::is_none)
        && matches!(check.standing(), Standing::Erased);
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
    } else if numbers || (untyped && proposition) || numbers_where_nothing_runs {
        let kinds = kinds.iter().flatten().copied().chain(leaf_kinds);
        Some(number_meet(kinds, negative))
    } else if !words.is_empty() {
        Some(Domain::Machine)
    } else {
        None
    };
    let Some((name, negated)) = related(check, relation, domain, proposition)? else {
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
            check.elaboration.error_found_by(
                Code::CannotInfer,
                "values.md#operators",
                at_node(node),
                Message::new(
                    "{operator} says nothing of its operands, and neither has a type of its own",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            )
        } else if proposition || domain.is_none() {
            check.elaboration.error_found_by(
                Code::TypeMismatch,
                "values.md#operators",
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
    let given = if matches!(name, Callee::Role(Role::Equal)) {
        vec![(Some("left"), left), (Some("right"), right)]
    } else {
        vec![(Some("a"), left), (Some("b"), right)]
    };
    let form = spelling.form();
    let called = |check: &mut Elaborator<'s>| {
        let function = name.typed(check, node, form)?;
        call_written(check, node, function, given)
    };
    if negated {
        // `a != b` deciding two numbers is `decide_not` of the decision
        // of `a == b`, its `Objective` a hole the checker decides.
        let part = check.walked_apart(called)?;
        let function = library(check, node, Role::DecideNot, spelling.form())?;
        let decided = Operand::Walked { node, part };
        return call_written(check, node, function, vec![(Some("decided"), decided)]);
    }
    if relation != Relation::NotEqual || !matches!(name, Callee::Role(Role::Equal | Role::Same)) {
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
fn an_address(check: &mut Elaborator<'_>, operands: &[Operand; 2]) -> Elab<bool> {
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
pub(crate) fn is_pointer(check: &mut Elaborator<'_>, type_: Value) -> Elab<bool> {
    if check.waits_on(type_)?.is_some() {
        return Ok(false);
    }
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(of, Some(_)), _) = check.shape(weak)? else {
        return Ok(false);
    };
    Ok(check
        .elaboration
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
    check: &mut Elaborator<'_>,
    node: Node,
    relation: Relation,
    spelling: Spelling<'_>,
    operands: [Operand; 2],
    proposition: bool,
) -> Elab<Typed> {
    let form = spelling.form();
    let named = |check: &mut Elaborator<'_>, name: Role| match check.elaboration.role(name) {
        Some((block, member)) => crate::resolve::member(check, block, member),
        None => Err(crate::literals::missing(check, node, name, form)),
    };
    let [left, right] = operands;
    if matches!(relation, Relation::Less | Relation::LessOrEqual) {
        return Err(check.elaboration.error_found_by(
            Code::TypeMismatch,
            "values.md#operators",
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
    let equal = move |check: &mut Elaborator<'_>| {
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
    check: &mut Elaborator<'_>,
    node: Node,
    typed: Typed,
    expected: Expected,
) -> Elab<Result<Typed, Typed>> {
    let found = typed.type_();
    if check.waits_on(expected.type_())?.is_some() || check.waits_on(found)?.is_some() {
        return Ok(Err(typed));
    }
    let Numeric::Fixed { signed, .. } = check.numeric(found)? else {
        return Ok(Err(typed));
    };
    let reading = match check.numeric(expected.type_())? {
        Numeric::Natural if signed != Some(false) => {
            return Err(check.elaboration.error_found_by(
                Code::TypeMismatch,
                "values.md#operators",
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
    check: &mut Elaborator<'s>,
    node: Node,
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
    left: Operand,
    right: Operand,
) -> Elab<Typed> {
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
    check: &mut Elaborator<'s>,
    node: Node,
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
    entries: luminus_syntax::Children<'s>,
    read: Read,
) -> Elab<Option<Typed>> {
    let statement = check.elaboration.statement;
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
