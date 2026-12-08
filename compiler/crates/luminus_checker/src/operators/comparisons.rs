//! A comparison of two operands, and a proposition over numbers: its
//! operators of arithmetic, whose leaves meet in one number system, and
//! the comparison of the two sides there (`comparison`, `folded`, `met`).
//!
//! `!=` deciding where the type has no `differ` that runs is `decide_not`
//! of the decision of `==`, whose `Objective` of the proposition is a
//! hole the checker decides (`luminus_checker_propositions`, `judgment.rs`).
//!
//! **Addresses.** `==` and `!=` on two `Pointer(T)` compare their
//! numbers: `Equal(address(at = a), address(at = b))` where a sort is
//! expected and `decide_address_equal` elsewhere (`addresses`).
//!
//! Time: O(the leaves of the operators of arithmetic), each walked once,
//! beside the rule of the call.

use crate::calls::written::call_written;
use crate::construction::constructors::construct_numbered;
use crate::operators::called::function_called;
use crate::operators::operation::{
    Callee, arithmetic, erased_in_tracked_code, former_of, is_arithmetic, is_literal, number_meet,
    numeric_of, related, taken, type_of_operands, typed, written_at,
};
use crate::operators::waiting::{Operated, an_operand_waits, code_waits, waits};
use crate::walk::entries::{check_against, not_built};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Node, OperationForm, Operator};
use luminus_checker_asking::instances::beyond_numbers;
use luminus_checker_asking::library::library;
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::operations::{Domain, Spelling, form};
use luminus_checker_state::roles::Played;
use luminus_checker_tokens::call::checked::checked;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::operations::{Operation, Relation};
use luminus_names::role_table::Role;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::{Expected, Nesting, Numeric, Typed};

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
    let statement = check.checker.here.statement();
    match statement.expression(node).operation() {
        Some(OperationForm::Arithmetic(operands)) => {
            let mut parts = Vec::new();
            for (operator, part) in operands {
                parts.push((operator, check.nested(|check| leaves(check, part))?));
            }
            Ok(Sum::Chain(node, parts))
        }
        Some(OperationForm::Comparison(_)) | None => {
            Ok(Sum::Leaf(typed(check, Operand::Node(node))?))
        }
    }
}

/// An operator of arithmetic written at the type its comparison meets
/// in: each leaf read at that type, then each operator from the left.
/// With no type to meet in, its leaves are of a type that is no number,
/// and each operator is the operation of that type's instance
/// (`arithmetic`).
fn folded(
    check: &mut Walking<'_>,
    sum: Sum,
    meet: Option<(Domain, Expected)>,
) -> Stopping<Operand> {
    match sum {
        Sum::Leaf(leaf) => match meet {
            // A leaf of fractions is one already, and so is a leaf of a
            // type that is no number.
            None | Some((Domain::Part | Domain::Rational, _)) => Ok(leaf),
            Some((
                meet @ (Domain::Natural | Domain::Integer | Domain::Machine | Domain::Float),
                of,
            )) => {
                let node = leaf.node();
                met(check, node, form(Operator::Plus), leaf, meet, of)
            }
        },
        Sum::Chain(node, parts) => {
            let mut parts = parts.into_iter();
            let Some((_, first)) = parts.next() else {
                return Err(not_built(
                    &mut check.checker,
                    node,
                    "an operation with no operand",
                    "values.md#operators",
                )
                .into());
            };
            let mut left = check.nested(|check| folded(check, first, meet))?;
            for (operator, right) in parts {
                let right = check.nested(|check| folded(check, right, meet))?;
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
                        meet.map(|(_, of)| of.type_()),
                        false,
                        false,
                    )
                })?;
                left = Operand::Walked { node, part };
            }
            Ok(left)
        }
    }
}

/// Whether a leaf of the operators of arithmetic is walked at a type
/// known that is no number. A loop over a stack of its own.
// tidy(ends): the operators as written, a tree
fn a_leaf_is_no_number(
    check: &mut luminus_rules::Check<'_>,
    sums: &[Option<Sum>; 2],
) -> Stopping<bool> {
    let mut work: Vec<&Sum> = sums.iter().flatten().collect();
    while let Some(sum) = work.pop() {
        match sum {
            Sum::Chain(_, parts) => work.extend(parts.iter().map(|(_, part)| part)),
            Sum::Leaf(leaf) => {
                if let Some(Numeric::Other) = numeric_of(&mut *check, leaf)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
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
    let kind = numeric_of(&mut check.checker.rules, &operand)?;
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
                return Err(check.checker.error_found_by(
                    Code::TypeMismatch,
                    "values.md#operators",
                    at_node(node),
                    Message::new("a signed integer is no `Natural`: its number is an `Integer`"),
                ));
            }
            let part = luminus_rules::Typing::part_apart(check, |check| {
                call_written(
                    check,
                    node,
                    |check| library(check.asking().checker, node, reading, form),
                    vec![(Some("x"), operand)],
                )
            })?;
            Operand::Walked { node, part }
        }
        (Operand::Walked { part, .. }, Some(Numeric::Natural)) if meet == Domain::Integer => {
            let part = luminus_rules::Typing::part_apart(check, |check| {
                let non_negative = luminus_rules::enumerations::IntegerForm::NonNegative.number();
                construct_numbered(check, node, of, non_negative, |check, asked| {
                    checked(&mut check.tokens(), node, part, asked)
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
pub(super) fn comparison<'s>(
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
// tidy(ends): the operators as written, a tree
pub(super) fn compared<'s>(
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
    // An operator of arithmetic whose leaf is of a type that is no number
    // is no number either: it is the operation of that type's instance,
    // and the comparison is read at that type.
    if a_leaf_is_no_number(&mut check.checker.rules, &sums)? {
        for position in 0..2 {
            if let Some(sum) = sums[position].take() {
                operands[position] = folded(check, sum, None)?;
            }
        }
    }
    if an_address(&mut check.asking(), &operands)? {
        if proposition {
            return addresses(check, node, relation, spelling, operands, proposition);
        }
        let decided = |check: &mut Walking<'s>| {
            addresses(check, node, relation, spelling, operands, proposition)
        };
        return Ok(erased_in_tracked_code(check, node, decided)?.0);
    }
    // An equation waits as an order does, and on where code runs where
    // that is not known yet.
    if !forced
        && sums.iter().all(Option::is_none)
        && let Some(on) = an_operand_waits(&mut check.checker.rules, &operands)?
            .or(code_waits(&mut check.checker.rules)?)
    {
        let operated = Operated::Comparison {
            relation,
            proposition,
        };
        return waits(check, node, spelling, operated, operands, on);
    }
    let kinds = [
        numeric_of(&mut check.checker.rules, &operands[0])?,
        numeric_of(&mut check.checker.rules, &operands[1])?,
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
                    leaf_kinds.extend(numeric_of(&mut check.checker.rules, leaf)?);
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
        && check.checker.rules.count_kept().position_here().erased();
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
        ) = (numeric_of(&mut check.checker.rules, operand)?, operand)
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
    // The slot of the table the operands are at: the former of their
    // number, or the former of their type where it is no number and the
    // comparison is a proposition or its operation is erased. Where code
    // runs, a decision at a type that is no number is a call the operator
    // would hide (below).
    let code_runs = check.checker.rules.counting().code_runs_here()?;
    let former = match domain {
        Some(domain) => check
            .checker
            .members
            .offered(domain.former())
            .map(Played::key),
        None if proposition || !code_runs => match type_of_operands(&operands) {
            Some(type_) => former_of(&mut check.asking(), type_)?,
            None => None,
        },
        None => None,
    };
    let float = matches!(domain, Some(Domain::Float));
    let written = written_at(domain);
    let Some((name, negated)) = related(check, relation, (float, former, written), proposition)?
    else {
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
            && code_runs
            && let Some(type_) = type_of_operands(&operands)
        {
            let trait_ = match relation {
                Relation::Equal => (Role::DecidableEquality, Some("decide")),
                Relation::NotEqual => (Role::DecidableEquality, None),
                Relation::Less | Relation::LessOrEqual => (Role::DecidableOrder, None),
            };
            let [left, right] = &operands;
            return Err(beyond_numbers(
                &mut check.asking(),
                node,
                spelling,
                trait_,
                type_,
                [left, right],
            ));
        }
        return Err(if untyped {
            check.checker.error_found_by(
                Code::CannotInfer,
                "values.md#operators",
                at_node(node),
                Message::new(
                    "{operator} says nothing of its operands, and neither has a type of its own",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            )
        } else if proposition || domain.is_none() {
            check.checker.error_found_by(
                Code::TypeMismatch,
                "values.md#operators",
                at_node(node),
                Message::new(
                    "{operator} is of a type the table gives no instance of the trait that holds it",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            )
        } else {
            not_built(
                &mut check.checker,
                node,
                "`!=` deciding two numbers",
                "values.md#operators",
            )
            .into()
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
        let of = library(check.asking().checker, node, former, spelling.form())?;
        let of = check.typing().as_expected(&of)?;
        for position in 0..2 {
            if let Some(sum) = sums[position].take() {
                operands[position] = folded(check, sum, Some((meet, of)))?;
            }
        }
    }
    if let Some(meet @ (Domain::Natural | Domain::Integer)) = domain {
        let written = if meet == Domain::Natural {
            Role::Natural
        } else {
            Role::Integer
        };
        let of = library(check.asking().checker, node, written, spelling.form())?;
        let of = check.typing().as_expected(&of)?;
        for position in 0..2 {
            operands[position] = match sums[position].take() {
                Some(sum) => folded(check, sum, Some((meet, of)))?,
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
    let written = move |check: &mut Walking<'s>| {
        let called = |check: &mut Walking<'s>| {
            call_written(check, node, |check| name.typed(check, node, form), given)
        };
        if negated {
            // `a != b` deciding two numbers is `decide_not` of the
            // decision of `a == b`, its `Objective` a hole the checker
            // decides.
            let part = luminus_rules::Typing::part_apart(check, called)?;
            let decided = Operand::Walked { node, part };
            return call_written(
                check,
                node,
                |check| library(check.asking().checker, node, Role::DecideNot, form),
                vec![(Some("decided"), decided)],
            );
        }
        if relation != Relation::NotEqual || !matches!(name, Callee::Role(Role::Equal | Role::Same))
        {
            return called(check);
        }
        // The `Equal` is a part of the `Not`: its events stand there.
        let part = luminus_rules::Typing::part_apart(check, called)?;
        // `a != b` is `Not(Equal(a, b))`, and of two floats `Not(Same(a,
        // b))`.
        let equal = Operand::Walked { node, part };
        call_written(
            check,
            node,
            |check| library(check.asking().checker, node, Role::Not, form),
            vec![(Some("P"), equal)],
        )
    };
    // A proposition is never bound: nothing of it runs.
    if proposition {
        return written(check);
    }
    Ok(erased_in_tracked_code(check, node, written)?.0)
}

/// Whether an operand is an address (`addresses::is_address_type`).
fn an_address(check: &mut Asking<'_, '_>, operands: &[Operand; 2]) -> Stopping<bool> {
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
    let named = |check: &mut Walking<'_>, name: Role| {
        let played = check.checker.needed(name, at_node(node), form)?;
        luminus_checker_asking::library::mentioned(check.asking().checker, played)
    };
    let [left, right] = operands;
    if matches!(relation, Relation::Less | Relation::LessOrEqual) {
        return Err(check.checker.error_found_by(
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
        return call_written(
            check,
            node,
            |check| named(check, name),
            vec![(Some("a"), left), (Some("b"), right)],
        );
    }
    let mut numbers = Vec::with_capacity(2);
    for operand in [left, right] {
        let at = operand.node();
        let part = luminus_rules::Typing::part_apart(check, |check| {
            call_written(
                check,
                at,
                |check| named(check, Role::AddressOf),
                vec![(Some("at"), operand)],
            )
        })?;
        numbers.push(Operand::Walked { node: at, part });
    }
    let (Some(right), Some(left), None) = (numbers.pop(), numbers.pop(), numbers.pop()) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let equal = move |check: &mut Walking<'_>| {
        call_written(
            check,
            node,
            |check| library(check.asking().checker, node, Role::Equal, form),
            vec![(Some("left"), left), (Some("right"), right)],
        )
    };
    if relation == Relation::Equal {
        return equal(check);
    }
    let part = luminus_rules::Typing::part_apart(check, equal)?;
    call_written(
        check,
        node,
        |check| library(check.asking().checker, node, Role::Not, form),
        vec![(Some("P"), Operand::Walked { node, part })],
    )
}
