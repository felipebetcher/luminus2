//! Operators (`language/values.md`, Operators): each is sugar for a
//! name of the library, and this module is the one place that says
//! which.
//!
//! **The table.** `named` is every row: an operator and what its
//! operands are give a name of `std.prelude` or of
//! `std.fixed_integers`. The name is looked up among the modules of the
//! library always in scope, whatever they export, and is LUS1004,
//! naming the operator, where the run has none. The call is then
//! written as any call (`expression.rs`, `call_written`): what the
//! function owes is a binder the call leaves out, which the end of the
//! statement fills. When traits exist, the rows of `Relation` whose
//! answer the table of instances gives, an order at a type with an
//! `Order`, are asked of that table here; nothing else changes.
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
//! Not read yet: the operators on floats and on addresses, an order at
//! a `Part`, and `!=` deciding two numbers, which goes through
//! `decide_not`.
//!
//! Time: O(1) beside the walk of the operands and the rule of the call.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Expected, Numeric, Shape, Standing, Typed, Value};
use luminus_syntax::{Expression, Node, Operands, TokenKind};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{
    Operand, call_written, check_against, checked, construct_numbered, field_written, not_read,
    walked,
};
use crate::literals::library;

/// What the operands of an operator are.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Domain {
    Natural,
    Integer,
    /// Two integers of one fixed type.
    Machine,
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

/// The name of the library an operator of arithmetic stands for.
fn named(operator: TokenKind, domain: Domain) -> Option<&'static str> {
    Some(match (domain, operator) {
        (Domain::Natural, TokenKind::Plus) => "natural_sum",
        (Domain::Natural, TokenKind::Minus) => "natural_difference",
        (Domain::Natural, TokenKind::Star) => "natural_product",
        (Domain::Natural, TokenKind::Slash) => "natural_quotient",
        (Domain::Natural, TokenKind::Percent) => "natural_remainder",
        (Domain::Integer, TokenKind::Plus) => "integer_sum",
        (Domain::Integer, TokenKind::Minus) => "integer_difference",
        (Domain::Integer, TokenKind::Star) => "integer_product",
        (Domain::Integer, TokenKind::Slash) => "integer_quotient",
        (Domain::Integer, TokenKind::Percent) => "integer_remainder",
        (Domain::Machine, TokenKind::Plus) => "fixed_integer_sum",
        (Domain::Machine, TokenKind::Minus) => "fixed_integer_difference",
        (Domain::Machine, TokenKind::Star) => "fixed_integer_product",
        (Domain::Machine, TokenKind::Slash) => "fixed_integer_quotient",
        (Domain::Machine, TokenKind::Percent) => "fixed_integer_remainder",
        _ => return None,
    })
}

/// The name of the library a comparison stands for: the proposition
/// where a sort is expected, and the function that decides it anywhere
/// else. `Equal` is the equality of any type.
fn related(relation: Relation, domain: Option<Domain>, proposition: bool) -> Option<&'static str> {
    Some(match (proposition, domain, relation) {
        (true, _, Relation::Equal | Relation::NotEqual) => "Equal",
        (true, Some(Domain::Natural), Relation::Less) => "NaturalLess",
        (true, Some(Domain::Natural), Relation::LessOrEqual) => "NaturalLessOrEqual",
        (true, Some(Domain::Integer), Relation::Less) => "IntegerLess",
        (true, Some(Domain::Integer), Relation::LessOrEqual) => "IntegerLessOrEqual",
        (true, Some(Domain::Machine), Relation::Less) => "FixedIntegerLess",
        (true, Some(Domain::Machine), Relation::LessOrEqual) => "FixedIntegerLessOrEqual",
        (false, Some(Domain::Natural), Relation::Less) => "decide_natural_less",
        (false, Some(Domain::Natural), Relation::LessOrEqual) => "decide_natural_less_or_equal",
        (false, Some(Domain::Natural), Relation::Equal) => "decide_natural_equal",
        (false, Some(Domain::Integer), Relation::Less) => "decide_integer_less",
        (false, Some(Domain::Integer), Relation::LessOrEqual) => "decide_integer_less_or_equal",
        (false, Some(Domain::Integer), Relation::Equal) => "decide_integer_equal",
        (false, Some(Domain::Machine), Relation::Less) => "decide_fixed_integer_less",
        (false, Some(Domain::Machine), Relation::LessOrEqual) => {
            "decide_fixed_integer_less_or_equal"
        }
        (false, Some(Domain::Machine), Relation::Equal) => "decide_fixed_integer_equal",
        (false, Some(Domain::Machine), Relation::NotEqual) => "decide_fixed_integer_not_equal",
        _ => return None,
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
        // An operation that is the left operand of the next is a part of
        // it: its events stand where that call takes it.
        let typed = match operator {
            TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Star
            | TokenKind::Slash
            | TokenKind::Percent
                if !last =>
            {
                check.walked_apart(|check| {
                    arithmetic(check, node, operator, left, right, expected, false)
                })?
            }
            TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Star
            | TokenKind::Slash
            | TokenKind::Percent => {
                let whole = read == Read::Whole;
                arithmetic(check, node, operator, left, right, expected, whole)?
            }
            _ if !last => {
                let proposition = read == Read::Type
                    || match expected {
                        Some(expected) => {
                            let weak = check.weak_head(expected)?;
                            matches!(check.shape(weak)?.0, Shape::Sort(..))
                        }
                        None => false,
                    };
                check.walked_apart(|check| {
                    comparison(check, node, operator, left, right, proposition)
                })?
            }
            _ => {
                let proposition = read == Read::Type
                    || match expected {
                        Some(expected) => {
                            let weak = check.weak_head(expected)?;
                            matches!(check.shape(weak)?.0, Shape::Sort(..))
                        }
                        None => false,
                    };
                comparison(check, node, operator, left, right, proposition)?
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

/// An operator of arithmetic on two operands.
fn arithmetic(
    check: &mut Ck<'_>,
    node: Node,
    operator: TokenKind,
    left: Operand,
    right: Operand,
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
        domain = match check.numeric(expected)? {
            Numeric::Natural => Some(Domain::Natural),
            Numeric::Integer => Some(Domain::Integer),
            Numeric::Fixed { .. } => Some(Domain::Machine),
            Numeric::Other => None,
        };
    }
    let (mut left, mut right) = (left, right);
    if domain.is_none() {
        // Else the operand that has a type of its own, read first.
        left = typed(check, left)?;
        right = typed(check, right)?;
        for operand in [&left, &right] {
            domain = match numeric_of(check, operand)? {
                Some(Numeric::Natural) => Some(Domain::Natural),
                Some(Numeric::Integer) => Some(Domain::Integer),
                Some(Numeric::Fixed { .. }) => Some(Domain::Machine),
                Some(Numeric::Other) => {
                    return Err(check.run_mut().error(
                        Code::TypeMismatch,
                        at_node(node),
                        Message::new("{operator} takes two numbers: no other type can use it")
                            .with("operator", Named::Text(form(operator).to_owned())),
                    ));
                }
                None => continue,
            };
            break;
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
                .with("operator", Named::Text(form(operator).to_owned())),
            ));
        }
    };
    let name =
        named(operator, domain).ok_or_else(|| Stop::from(luminus_kernel::Wrong::Malformed))?;
    let function = library(check, node, name, form(operator))?;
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
            met(check, node, TokenKind::Plus, leaf, meet, of)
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
                let typed = check.walked_apart(|check| {
                    arithmetic(check, node, operator, left, right, Some(of.type_()), false)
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
    operator: TokenKind,
    operand: Operand,
    meet: Domain,
    of: Expected<Unknown>,
) -> Elab<Operand> {
    let kind = numeric_of(check, &operand)?;
    let reading = match meet {
        Domain::Natural => "natural",
        _ => "integer",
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
            let function = library(check, node, reading, form(operator))?;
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
fn comparison(
    check: &mut Ck<'_>,
    node: Node,
    operator: TokenKind,
    left: Operand,
    right: Operand,
    proposition: bool,
) -> Elab<Typed<Unknown>> {
    let (relation, left, right) = match operator {
        TokenKind::Less => (Relation::Less, left, right),
        TokenKind::LessEqual => (Relation::LessOrEqual, left, right),
        TokenKind::Greater => (Relation::Less, right, left),
        TokenKind::GreaterEqual => (Relation::LessOrEqual, right, left),
        TokenKind::EqualEqual => (Relation::Equal, left, right),
        _ => (Relation::NotEqual, left, right),
    };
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
        return Err(if untyped {
            check.run_mut().error(
                Code::CannotInfer,
                at_node(node),
                Message::new(
                    "{operator} says nothing of its operands, and neither has a type of its own",
                )
                .with("operator", Named::Text(form(operator).to_owned())),
            )
        } else if proposition || domain.is_none() {
            check.run_mut().error(
                Code::TypeMismatch,
                at_node(node),
                Message::new("{operator} is of a type that has no order")
                    .with("operator", Named::Text(form(operator).to_owned())),
            )
        } else {
            not_read(check, node, "`!=` deciding two numbers")
        });
    };
    // The operands of a proposition over numbers meet in one of them.
    if let Some(meet @ (Domain::Natural | Domain::Integer)) = domain {
        let written = match meet {
            Domain::Natural => "Natural",
            _ => "Integer",
        };
        let of = library(check, node, written, form(operator))?;
        let of = check.as_expected(&of)?;
        for position in 0..2 {
            operands[position] = match sums[position].take() {
                Some(sum) => folded(check, sum, meet, of)?,
                None => {
                    let operand = taken(&mut operands[position]);
                    met(check, node, operator, operand, meet, of)?
                }
            };
        }
    }
    let [left, right] = operands;
    let function = library(check, node, name, form(operator))?;
    // An operand that waits on the type the other fixes is taken up
    // once that one is read.
    let given = if name == "Equal" {
        vec![(Some("left"), left), (Some("right"), right)]
    } else {
        vec![(Some("a"), left), (Some("b"), right)]
    };
    if relation != Relation::NotEqual || name != "Equal" {
        return call_written(check, node, function, given);
    }
    // The `Equal` is a part of the `Not`: its events stand there.
    let typed = check.walked_apart(|check| call_written(check, node, function, given))?;
    // `a != b` is `Not(Equal(a, b))`.
    let function = library(check, node, "Not", form(operator))?;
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
        Numeric::Natural => "natural",
        Numeric::Integer => "integer",
        _ => return Ok(Err(typed)),
    };
    let form = "an integer where a number is expected";
    let function = library(check, node, reading, form)?;
    let word = Operand::Walked { node, typed };
    let read = call_written(check, node, function, vec![(Some("x"), word)])?;
    checked(check, node, read, expected).map(Ok)
}
