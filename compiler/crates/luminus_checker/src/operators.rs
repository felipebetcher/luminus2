//! Operators (`language/values.md`,
//! Operators; `language/tokens.md`, Traits and instances): each operator
//! is sugar for a name of the library, and so is each operation of a
//! trait of the prelude at a number. This module is the one place that
//! says which.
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
//! hole the checker decides (`luminus_checker_search`, `judgment.rs`).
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
//! An operation is the field of the instance of its trait
//! (`luminus_checker_search`, `decisions.rs`), found in the table of instances (`luminus_checker_asking`, `instances.rs`).
//!
//! Time: O(1) beside the walk of the operands and the rule of the call:
//! an operation is three lookups of the table and, the first time in a
//! run, one read of the instance's field; whatever the program holds.

use luminus_checker_state::checker::Answered as _;
use luminus_checker_state::operations::Domain;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_reduced::{Expression, Node, Operands, Operator};
use luminus_rules::Nesting;
use luminus_rules::{Expected, Numeric, Typed, Value};

use crate::constructors::construct_numbered;
use crate::expression::{call_written, check_against, not_built, walked};
use crate::layer::Walking;
use luminus_checker_asking::instances::{beyond_numbers, is_former, key_of, no_instance, role_key};
use luminus_checker_asking::library::library;
use luminus_checker_asking::operands::Operand;
use luminus_checker_search::decisions::{Decides, Field, decision_at, held};
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::operations::{Spelling, form};
use luminus_checker_tokens::checked::{checked, field_written};
use luminus_names::operations::{Held, Operation, Relation};
use luminus_names::role_table::Role;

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

/// The member an operation is where its operands are of a type: what
/// the field of the instance of its trait holds at the head of that type;
/// none where the table gives the type none.
pub(crate) fn at_number<'s>(
    check: &mut Walking<'s>,
    operation: Operation,
    operand: Value,
) -> Stopping<
    Option<(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
    )>,
> {
    let Some((former, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        operand,
    )?
    else {
        return Ok(None);
    };
    if !is_former(check, &former) {
        return Ok(None);
    }
    held(check, key_of(&former), Held::Operation(operation))
}

/// What an operation is written as: a role of the library, where no
/// instance says it (`Equal`, the orders of two floats), or the member a
/// field of an instance holds.
#[derive(Clone, Copy)]
enum Callee<'s> {
    Role(Role),
    Member(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
    ),
    /// The field of an instance that calls no member of its own: the
    /// instance, its binders left out, projected to the field.
    Field(Field<'s>),
}

impl<'s> Callee<'s> {
    /// The callee, mentioned where the operation stands.
    fn typed(self, check: &mut Walking<'s>, node: Node, form: &'static str) -> Stopping<Typed> {
        match self {
            Self::Role(role) => library(check, node, role, form),
            Self::Member(block, member) => {
                luminus_checker_state::resolve::member(check, block, member)
            }
            Self::Field(field) => {
                let (block, member) = field.instance;
                let instance = luminus_checker_state::resolve::member(check, block, member)?;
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
    check: &mut Walking<'s>,
    relation: Relation,
    domain: Option<Domain>,
    proposition: bool,
) -> Stopping<Option<(Callee<'s>, bool)>> {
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
            .map(|domain| {
                luminus_checker_search::decisions::domain_held(
                    check,
                    domain,
                    Held::Operation(Operation::Less),
                )
            })
            .transpose()?
            .flatten()
            .map(|(block, member)| (Callee::Member(block, member), false)),
        (true, Relation::LessOrEqual) => domain
            .map(|domain| {
                luminus_checker_search::decisions::domain_held(
                    check,
                    domain,
                    Held::Operation(Operation::LessOrEqual),
                )
            })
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

/// Whether a part has no type of its own, a number as written or a
/// constructor with no type before its dot, and whether it is a number
/// below zero: it takes the type of the other operand.
/// Whether a part is a number literal below zero.
pub(crate) fn below_zero(check: &Walking<'_>, node: Node) -> bool {
    is_literal(check, &Operand::Node(node)) == Some(true)
}

fn is_literal(check: &Walking<'_>, operand: &Operand) -> Option<bool> {
    let Operand::Node(node) = operand else {
        return None;
    };
    let statement = check.state.statement();
    match statement.expression(*node) {
        Expression::Literal { kind, literal } if crate::literals::takes_the_type_expected(kind) => {
            Some(statement.digits(literal).starts_with('-'))
        }
        Expression::Constructor { .. } => Some(false),
        Expression::Operand { primary, .. }
            if matches!(
                statement.expression(primary),
                Expression::Constructor { .. }
            ) =>
        {
            Some(false)
        }
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    }
}

/// Whether a part is an operator of arithmetic.
fn is_arithmetic(check: &Walking<'_>, node: Node) -> bool {
    matches!(
        check.state.statement().expression(node),
        Expression::Operation { level, .. } if level != luminus_reduced::Level::Comparison
    )
}

/// An operand walked, where it has a type of its own. One that takes its
/// type from where it stands is walked once the operation is known.
pub(crate) fn typed(check: &mut Walking<'_>, operand: Operand) -> Stopping<Operand> {
    match operand {
        Operand::Node(node) if !takes_its_type(check, node) => walked(check, node),
        other @ (Operand::Node(_)
        | Operand::Walked { .. }
        | Operand::LeftOut(_)
        | Operand::Value { .. }
        | Operand::Values { .. }) => Ok(other),
    }
}

/// Whether a part has no type of its own but the one where it stands: a
/// number or a constructor written as it stands, and an operator of
/// arithmetic over such parts; a block that only groups is its value
/// (`luminus_reduced`). A loop over a stack of its own.
pub(crate) fn takes_its_type(check: &Walking<'_>, node: Node) -> bool {
    let statement = check.state.statement();
    let mut work = vec![node];
    while let Some(node) = work.pop() {
        if is_literal(check, &Operand::Node(node)).is_some() {
            continue;
        }
        match statement.expression(node) {
            Expression::Operation { operands, level }
                if level != luminus_reduced::Level::Comparison =>
            {
                work.extend(operands.map(|(_, part)| part));
            }
            Expression::Name(_)
            | Expression::Literal { .. }
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
            | Expression::Marked { .. }
            | Expression::Operand { .. }
            | Expression::TupleType { .. }
            | Expression::Tuple { .. }
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Block { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::FunctionType { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => return false,
        }
    }
    true
}

/// What the type of a walked operand is to a number; none for an
/// operand not walked, and for one whose type is not known yet.
fn numeric_of(check: &mut Walking<'_>, operand: &Operand) -> Stopping<Option<Numeric>> {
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
    check: &mut Walking<'s>,
    node: Node,
    operands: Operands<'s>,
    asked: Option<Expected>,
    read: Read,
) -> Stopping<Typed> {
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
        let operator = operator.unwrap_or(Operator::Plus);
        let right = Operand::Node(right);
        let last = operands.peek().is_none();
        let spelling = Spelling::Operator(operator);
        // An operation that is the left operand of the next is a part of
        // it: its events stand where that call takes it.
        let walk = |check: &mut Walking<'s>| match Operation::of_arithmetic(operator) {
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
                            luminus_checker_asking::shapes::kind(
                                check,
                                luminus_checker_asking::shapes::Stands::AsItStands,
                                expected,
                            )? == luminus_checker_asking::shapes::Kind::Sort
                        }
                        None => false,
                    };
                let (relation, left, right) = match operator {
                    Operator::Less => (Relation::Less, left, right),
                    Operator::LessEqual => (Relation::LessOrEqual, left, right),
                    Operator::Greater => (Relation::Less, right, left),
                    Operator::GreaterEqual => (Relation::LessOrEqual, right, left),
                    Operator::EqualEqual => (Relation::Equal, left, right),
                    Operator::Plus
                    | Operator::Minus
                    | Operator::Star
                    | Operator::Slash
                    | Operator::Percent
                    | Operator::NotEqual => (Relation::NotEqual, left, right),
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
            part: luminus_rules::Typing::part_apart(check, walk)?,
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
    check: &mut Walking<'s>,
    node: Node,
    operation: Operation,
    spelling: Spelling<'s>,
    [left, right]: [Operand; 2],
    expected: Option<Value>,
    whole: bool,
) -> Stopping<Typed> {
    let began = check.began();
    // The type expected says which operation it is.
    let mut domain = None;
    let mut tuple_expected = whole;
    if let Some(expected) = expected
        && check.waits_on(expected)?.is_none()
    {
        tuple_expected = luminus_checker_asking::shapes::kind(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            expected,
        )? == luminus_checker_asking::shapes::Kind::TupleType;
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
            // Where code runs the operation would be a call the operator
            // hides; wherever nothing runs it is erased (`language/values.md`,
            // Where an operator stands).
            if check.position_here().compiled_code() {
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
            return Err(check.state.error_found_by(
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
        None if check.position_here().erased() => {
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
            return Err(check.state.error_found_by(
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
    let name = match (
        luminus_checker_search::decisions::domain_held(check, domain, Held::Operation(operation))?,
        spelling,
    ) {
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
    machine_result(check, node, began, typed)
}

/// The result of an operator of the machine: the first field of its
/// call, which is bound in front of its statement where code runs.
fn machine_result(
    check: &mut Walking<'_>,
    node: Node,
    began: luminus_rules::Began,
    typed: Typed,
) -> Stopping<Typed> {
    // In what the checker computes, the top level among it, the call
    // stands in place; and where nothing runs, but in a statement of its
    // own there: in a type or an erased argument it is the call in
    // place, and its equation is no hypothesis (`language/values.md`,
    // Hoisting).
    let here = check.position_here();
    let in_place = match here.erased() {
        true => !luminus_checker_tokens::in_front::erased_statement_here(check),
        false => !here.in_code(),
    } || !check
        .token_frames()
        .any::<luminus_checker_tokens::in_front::Front>();
    let typed = if in_place {
        check.began_unused(began)?;
        typed
    } else {
        match luminus_checker_tokens::in_front::bound(check, node, began, typed)?.answer() {
            Some(name) => name,
            None => {
                return Err(crate::front::no_statement_takes(
                    check,
                    node,
                    "an operator of the machine where no statement stands in front",
                    "values.md#operators",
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
    Chain(Node, Vec<(Option<Operator>, Sum)>),
}

/// The leaves of an operator of arithmetic, walked. A recursion as deep
/// as the operators nest, on the stack that grows.
fn leaves(check: &mut Walking<'_>, node: Node) -> Stopping<Sum> {
    let statement = check.state.statement();
    match statement.expression(node) {
        Expression::Operation { operands, level }
            if level != luminus_reduced::Level::Comparison =>
        {
            let mut parts = Vec::new();
            for (operator, part) in operands {
                parts.push((operator, check.nested(|check| leaves(check, part))?));
            }
            Ok(Sum::Chain(node, parts))
        }
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => Ok(Sum::Leaf(typed(check, Operand::Node(node))?)),
    }
}

/// An operator of arithmetic written at the type its comparison meets
/// in: each leaf read at that type, then each operator from the left.
fn folded(check: &mut Walking<'_>, sum: Sum, meet: Domain, of: Expected) -> Stopping<Operand> {
    match sum {
        // A leaf of fractions is one already.
        Sum::Leaf(leaf) if matches!(meet, Domain::Part | Domain::Rational) => Ok(leaf),
        Sum::Leaf(leaf) => {
            let node = leaf.node();
            met(check, node, form(Operator::Plus), leaf, meet, of)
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
                let operator = operator.unwrap_or(Operator::Plus);
                let operation = Operation::of_arithmetic(operator)
                    .ok_or_else(|| Stop::from(luminus_rules::Wrong::malformed()))?;
                let spelling = Spelling::Operator(operator);
                let part = luminus_rules::Typing::part_apart(check, |check| {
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
    check: &mut Walking<'_>,
    node: Node,
    form: &'static str,
    operand: Operand,
    meet: Domain,
    of: Expected,
) -> Stopping<Operand> {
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
                return Err(check.state.error_found_by(
                    Code::TypeMismatch,
                    "values.md#operators",
                    at_node(node),
                    Message::new("a signed integer is no `Natural`: its number is an `Integer`"),
                ));
            }
            let part = luminus_rules::Typing::part_apart(check, |check| {
                let function = library(check, node, reading, form)?;
                call_written(check, node, function, vec![(Some("x"), operand)])
            })?;
            Operand::Walked { node, part }
        }
        (Operand::Walked { part, .. }, Some(Numeric::Natural)) if meet == Domain::Integer => {
            let part = luminus_rules::Typing::part_apart(check, |check| {
                let non_negative = luminus_rules::enumerations::IntegerForm::NonNegative.number();
                construct_numbered(check, node, of, non_negative, |check, asked| {
                    checked(check, node, part, asked)
                })
            })?;
            Operand::Walked { node, part }
        }
        (Operand::Node(part), _) => {
            let walked =
                luminus_rules::Typing::part_apart(check, |check| check_against(check, part, of))?;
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
    check: &mut Walking<'s>,
    node: Node,
    relation: Relation,
    spelling: Spelling<'s>,
    left: Operand,
    right: Operand,
    proposition: bool,
) -> Stopping<Typed> {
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
/// waits on it (`steps.rs`) and reads it once it is solved. `forced` says the definition ends, where a type nothing
/// gave is a number's, as a literal's is (`language/values.md`,
/// Literals).
pub(crate) fn compared<'s>(
    check: &mut Walking<'s>,
    node: Node,
    relation: Relation,
    spelling: Spelling<'s>,
    [left, right]: [Operand; 2],
    proposition: bool,
    forced: bool,
) -> Stopping<Typed> {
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
            let type_ = luminus_checker_tokens::checked::unknown_type(check, at_node(node))?;
            let expected = check.as_expected(&type_)?;
            let step = crate::steps::Step::Compare {
                node,
                relation,
                spelling,
                operands,
                proposition,
                expected,
            };
            return crate::steps::postpone(check, step, Some(expected), on, at_node(node));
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
            Numeric::Natural
            | Numeric::Integer
            | Numeric::Part
            | Numeric::Rational
            | Numeric::Float { .. }
            | Numeric::Other => None,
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
        && check.position_here().erased();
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
            && check.position_here().compiled_code()
            && let Some(type_) = operands.iter().find_map(|operand| match operand {
                Operand::Walked { part, .. } => Some(part.type_()),
                Operand::Node(_)
                | Operand::LeftOut(_)
                | Operand::Value { .. }
                | Operand::Values { .. } => None,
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
            check.state.error_found_by(
                Code::CannotInfer,
                "values.md#operators",
                at_node(node),
                Message::new(
                    "{operator} says nothing of its operands, and neither has a type of its own",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            )
        } else if proposition || domain.is_none() {
            check.state.error_found_by(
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
    let called = |check: &mut Walking<'s>| {
        let function = name.typed(check, node, form)?;
        call_written(check, node, function, given)
    };
    if negated {
        // `a != b` deciding two numbers is `decide_not` of the decision
        // of `a == b`, its `Objective` a hole the checker decides.
        let part = luminus_rules::Typing::part_apart(check, called)?;
        let function = library(check, node, Role::DecideNot, spelling.form())?;
        let decided = Operand::Walked { node, part };
        return call_written(check, node, function, vec![(Some("decided"), decided)]);
    }
    if relation != Relation::NotEqual || !matches!(name, Callee::Role(Role::Equal | Role::Same)) {
        return called(check);
    }
    // The `Equal` is a part of the `Not`: its events stand there.
    let part = luminus_rules::Typing::part_apart(check, called)?;
    // `a != b` is `Not(Equal(a, b))`, and of two floats `Not(Same(a, b))`.
    let function = library(check, node, Role::Not, spelling.form())?;
    let equal = Operand::Walked { node, part };
    call_written(check, node, function, vec![(Some("P"), equal)])
}

/// Whether an operand is an address (`addresses::is_address_type`).
fn an_address(check: &mut Walking<'_>, operands: &[Operand; 2]) -> Stopping<bool> {
    for operand in operands {
        let Operand::Walked { part, .. } = operand else {
            continue;
        };
        if luminus_checker_asking::addresses::is_address_type(check, part.type_())? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `==` and `!=` on two addresses (`language/values.md`, Operators,
/// Addresses): where a sort is expected, `Equal(address(at = a),
/// address(at = b))` and its `Not`, never `Equal(a, b)`, since two
/// addresses of two allocations are never equal whatever their numbers;
/// anywhere else `decide_address_equal` and `decide_address_not_equal`
/// of the module of `Pointer`. No order takes an address.
fn addresses(
    check: &mut Walking<'_>,
    node: Node,
    relation: Relation,
    spelling: Spelling<'_>,
    operands: [Operand; 2],
    proposition: bool,
) -> Stopping<Typed> {
    let form = spelling.form();
    let named = |check: &mut Walking<'_>, name: Role| match check.state.role(name) {
        Some((block, member)) => luminus_checker_state::resolve::member(check, block, member),
        None => Err(luminus_checker_asking::library::missing(
            check, node, name, form,
        )),
    };
    let [left, right] = operands;
    if matches!(relation, Relation::Less | Relation::LessOrEqual) {
        return Err(check.state.error_found_by(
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
        let part = luminus_rules::Typing::part_apart(check, |check| {
            let function = named(check, Role::AddressOf)?;
            call_written(check, at, function, vec![(Some("at"), operand)])
        })?;
        numbers.push(Operand::Walked { node: at, part });
    }
    let (Some(right), Some(left), None) = (numbers.pop(), numbers.pop(), numbers.pop()) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let equal = move |check: &mut Walking<'_>| {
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
    let part = luminus_rules::Typing::part_apart(check, equal)?;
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
    check: &mut Walking<'_>,
    node: Node,
    typed: Typed,
    expected: Expected,
) -> Stopping<Result<Typed, Typed>> {
    let found = typed.type_();
    if check.waits_on(expected.type_())?.is_some() || check.waits_on(found)?.is_some() {
        return Ok(Err(typed));
    }
    let Numeric::Fixed { signed, .. } = check.numeric(found)? else {
        return Ok(Err(typed));
    };
    let reading = match check.numeric(expected.type_())? {
        Numeric::Natural if signed != Some(false) => {
            return Err(check.state.error_found_by(
                Code::TypeMismatch,
                "values.md#operators",
                at_node(node),
                Message::new("a signed integer is no `Natural`: its number is an `Integer`"),
            ));
        }
        Numeric::Natural => Role::NaturalOf,
        Numeric::Integer => Role::IntegerOf,
        Numeric::Fixed { .. }
        | Numeric::Part
        | Numeric::Rational
        | Numeric::Float { .. }
        | Numeric::Other => return Ok(Err(typed)),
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
/// at the end of the statement (`luminus_checker_asking`, `unify.rs`, the stage of instances).
fn function_called<'s>(
    check: &mut Walking<'s>,
    node: Node,
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    left: Operand,
    right: Operand,
) -> Stopping<Typed> {
    let function = luminus_checker_state::resolve::member(check, block, member)?;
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
    check: &mut Walking<'s>,
    node: Node,
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    entries: luminus_reduced::Children<'s>,
    read: Read,
) -> Stopping<Option<Typed>> {
    let statement = check.state.statement();
    let entries: Vec<Node> = entries.collect();
    let [first, second] = entries[..] else {
        return Ok(None);
    };
    let mut operands = [None, None];
    for (position, entry) in [first, second].into_iter().enumerate() {
        let form = statement.entry(entry);
        let place = match form.name.map(|name| statement.text(name)) {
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
    let Some(operation) =
        luminus_checker_state::operations::operation_of_member(&mut check.state, block, member)
    else {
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

/// Reads, as the block begins, the operation the instance at each number
/// of the language holds that neither its file nor a module below read,
/// for the table of the run (`luminus_names`, `operations.rs`), which a
/// message writes as its operator: so what a message says reads no more
/// than what the block stands on. One that gives a tuple, an operation
/// of the machine, is no operator. A few lookups, for the operations the
/// run has not read.
pub(crate) fn read_number_operations(check: &mut luminus_checker_search::layer::Searching<'_>) {
    const DOMAINS: [Domain; 6] = [
        Domain::Natural,
        Domain::Integer,
        Domain::Machine,
        Domain::Part,
        Domain::Rational,
        Domain::Float,
    ];
    for domain in DOMAINS {
        for (_, _, what) in luminus_names::operations::HELD {
            let Held::Operation(operation) = what else {
                continue;
            };
            let role = domain.former();
            if check.state.number_known(role, operation) {
                continue;
            }
            // None held yet is read again by the next block, which may
            // stand on the instance.
            let Ok(Some((block, member))) =
                luminus_checker_search::decisions::domain_held(check, domain, what)
            else {
                continue;
            };
            let held = match luminus_checker_search::decisions::gives_tuple(check, block, member) {
                Ok(false) => Some((std::sync::Arc::clone(block), member)),
                _ => None,
            };
            check.state.number_read((role, operation, held));
        }
    }
}
