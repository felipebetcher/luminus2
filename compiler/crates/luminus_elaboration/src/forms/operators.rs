//! An operator and a comparison (`language/values.md`, Operators;
//! `language/tokens.md`, Operators): at a type, each is the operation of
//! the instance the table gives at the former at the head of that type,
//! written as the member the instance's field holds (`table.rs`), applied
//! to the operands. The form reads that head with `Final`; the checker
//! checks the call it writes as any call.
//!
//! - **The type an operation is at** is that of its first operand with a
//!   type of its own, inferred where nothing runs; an operand with none
//!   takes the type of the other. An operator of arithmetic with none takes
//!   the type expected of it, and where nothing tells it, the `Natural`, or
//!   the `Integer` below zero, in an action of the last stage, as a number
//!   does (`DefaultTerm`). A comparison with none is over numbers: the
//!   `Natural`, or the `Integer` where an operand is below zero.
//! - **Arithmetic**, read from the left: `+`, `-`, `*`, `/` and `%` are the
//!   operations of `Addition`, `Subtraction`, `Multiplication`, `Division`
//!   and `Remainder`.
//! - **A comparison where a sort is expected** is its proposition: `==` is
//!   `Equal`, or IEEE 754's `Same` at two floats, and `!=` the `Not` of it;
//!   `<` and `<=` are the `Less` and `LessOrEqual` of the `Order`, or IEEE
//!   754's `Before` and `BeforeOrSame` at two floats; `>` and `>=` swap
//!   their operands.
//! - **A comparison anywhere else decides it**: the decision of the
//!   `DecidableOrder` or the `DecidableEquality` the table gives, and where
//!   it gives none, the `ghost` decision of the `Order`, `!=` then being
//!   `decide_not` of the decision of `==`; at two floats, the decisions of
//!   IEEE 754.
//!
//! Not in it, each counted apart with what it needs: an operator of the
//! machine or of floats, whose call gives a tuple bound in front of its
//! statement (the moves); an operator of arithmetic at a type that is no
//! number, which stands only where nothing runs; two numbers of two
//! systems, which meet by a view, and so a proposition whose arithmetic is
//! not at the `Natural` or the `Integer`; two addresses.
//!
//! Time: for each operator, one question of the type of an operand, one
//! weak head of that type, one lookup of the table and what reading the
//! field of its instance costs.

use luminus_checker::{
    Asked, Compared, Global, NumberType, Solution, Value, Wrong, compared_at, is_sort_at,
    number_type_at, type_former, value_at,
};
use luminus_elaborator::Role;
use luminus_rules::{
    Acting, Array, Cell, Feature, Refusal, Rules, Within, ask, post, require, waits,
};
use luminus_syntax::{Expression, Level, Node, NodeKind, TokenKind};
use luminus_terms::Term;

use crate::holes::{decided_solution, entry};

use crate::Elaborating;
use crate::forms::entries::{applied_to, called};
use crate::forms::roles::role_written;
use crate::forms::{At, at, expected, node_kinds, part, written};
use crate::holes::{Elaborate, Reading, TypeOfHole, place_of};
use crate::table::{held_written, holds, instance_at};

pub struct Operators;
impl Feature for Operators {}

node_kinds!(Operators: ArithmeticForm, ComparisonForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Operators, R>,
) -> Within<'w, Elaborating<'b>, Operators, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<ArithmeticForm, _, _, _>(arithmetic)
        .perform_for::<ComparisonForm, _, _, _>(comparison)
}

/// An operation of arithmetic: its trait and the field of the instance
/// that is it.
fn operation_of(operator: TokenKind) -> Option<(Role, &'static str)> {
    Some(match operator {
        TokenKind::Plus => (Role::Addition, "sum"),
        TokenKind::Minus => (Role::Subtraction, "difference"),
        TokenKind::Star => (Role::Multiplication, "product"),
        TokenKind::Slash => (Role::Division, "quotient"),
        TokenKind::Percent => (Role::Remainder, "remainder"),
        _ => return None,
    })
}

/// Operands joined by operators of arithmetic, read from the left, at the
/// type of the first with a type of its own.
#[waits]
pub(crate) fn arithmetic<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Operation { operands, .. } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let operands = Array::of(operands, world);
    let checker = &world.world;
    // Each operand, a hole of a type of its own; the type of the first
    // with one, read where nothing runs.
    let mut sides: Array<Term> = Array::new();
    let mut untyped: Array<Cell> = Array::new();
    let mut found: Option<(Asked, Value)> = None;
    for index in luminus_rules::indices(0..operands.len()) {
        let (_, node) = operands.read(world)[index];
        let (cell, mention) = part(
            (at, acting),
            (node, Reading::Value),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        sides = sides.with(mention, world);
        if !has_a_type_of_its_own(at, node) {
            untyped = untyped.with(cell, world);
            continue;
        }
        if found.is_none() {
            found = Some(type_of_part(at, (cell, node), world).await?);
        }
    }
    if let Some(found) = found {
        typed_as(at, untyped, found, world).await?;
    }
    let (asked, type_) = match found {
        Some(found) => found,
        // None has a type of its own: the type expected, and where nothing
        // tells it, the default of a number.
        None => {
            let Some(type_hole) = at.type_ else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let mention = at.mention(world, type_hole)?;
            let negative = operands
                .read(world)
                .iter()
                .any(|&(_, node)| below_zero(at, node));
            let default = if negative {
                Role::Integer
            } else {
                Role::Natural
            };
            if let Some(default) = role_written(at, default, world) {
                post(world.defaulted_term(at.scope, mention, default)).await;
            }
            let asked = checker.asked_at(at.scope, mention);
            (asked, value_at(asked, mention, checker).await?)
        }
    };
    match number_type_at(asked, type_, checker).await? {
        NumberType::Natural(_) | NumberType::Integer { .. } | NumberType::Fraction => {}
        NumberType::Fixed { .. } | NumberType::Float | NumberType::Open => {
            let wrong =
                Wrong::Unwritten("an operator of the machine, bound in front of its statement");
            return Err(at.fault(world, wrong));
        }
        NumberType::Other => {
            let wrong = Wrong::Unwritten("an operator of arithmetic at a type that is no number");
            return Err(at.fault(world, wrong));
        }
    }
    let Some(former) = type_former(asked, type_, checker).await? else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let mut term = sides.read(world)[0];
    for index in luminus_rules::indices(1..operands.len()) {
        let (operator, _) = operands.read(world)[index];
        let Some((trait_, field)) = operator.and_then(operation_of) else {
            return Err(at.fault(world, Wrong::Malformed));
        };
        let no_instance = Wrong::Mismatch {
            found: None,
            expected: type_,
        };
        let right = sides.read(world)[index];
        let given = Array::of([("a", term), ("b", right)], world);
        term = operation_written((at, acting), (trait_, field, former), given, world)
            .await?
            .ok_or_else(|| at.fault(world, no_instance))?;
    }
    written(at, term, acting, world).await
}

/// The type of the term written for `part`, the hole of the node `node`,
/// a part of the node of `at`, inferred where nothing runs, and the
/// question it was found by; a refusal stands at `node`. The term is asked of once its form has written it, as the
/// question of the hole would ask it: the hole's own type is left to the
/// question of the call the operator is written as, which tells it once
/// the type is known, and no unification is posted for it before.
#[waits]
fn type_of_part<'w, 'b>(
    at: At<'b>,
    (part, node): (Cell, Node),
    world: &'w Elaborating<'b>,
) -> Result<(Asked, Value), Refusal> {
    let checker = &world.world;
    let Some(entry) = entry(part, world).await else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let Some(Solution::Scoped(term, scope)) = decided_solution((part, entry), world).await else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let asked = checker.asked_at(scope, term);
    let typed = ask(checker.infer(asked))
        .await
        .map_err(|refused| checker.placed_at_node(refused, place_of(at.index, node)))?;
    Ok((asked, checker.type_found(typed)))
}

/// That each operand of `untyped`, a hole of a node with no type of its
/// own, takes the type of the operands that have one, `type_`, found by
/// `asked` (`language/values.md`, Operators): its type hole is required to
/// be it, so what that type tells reaches the operand however its own
/// check waits, as a number at a type whose keys the other operand fixes.
#[waits]
fn typed_as<'w, 'b>(
    at: At<'b>,
    untyped: Array<Cell>,
    (asked, type_): (Asked, Value),
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    for index in luminus_rules::indices(0..untyped.read(world).len()) {
        let cell = untyped.read(world)[index];
        let Some(type_hole) = entry(cell, world).await.and_then(|entry| entry.type_) else {
            continue;
        };
        let mention = at.mention(world, type_hole)?;
        let own = value_at(asked, mention, checker).await?;
        let same = (
            asked.context(),
            own,
            type_,
            luminus_checker::Comparison::Same,
        );
        require(checker.converts(asked, same), &[], ()).await;
    }
    Ok(())
}

/// The field `field` of the instance of the trait `trait_` the table gives
/// at `former`, applied to `given`, for the node of `at`; none where the
/// table gives none.
#[waits]
fn operation_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (trait_, field, former): (Role, &'static str, Global),
    given: Array<(&'static str, Term)>,
    world: &'w Elaborating<'b>,
) -> Result<Option<Term>, Refusal> {
    let Some(instance) = instance_at(at, (trait_, former), world)? else {
        return Ok(None);
    };
    let held = holds(at, (instance, field), world).await?;
    let callee = held_written((at, acting), (instance, held), world).await?;
    let called = called(at, callee, world).await?;
    Ok(Some(
        applied_to((at, acting), (called, given), world).await?,
    ))
}

/// The member that plays `role` for the file, applied to `given`, for the
/// node of `at`.
#[waits]
fn role_applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    role: Role,
    given: Array<(&'static str, Term)>,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let callee = role_written(at, role, world)
        .ok_or_else(|| at.fault(world, Wrong::Unwritten(missing_role(role))))?;
    let called = called(at, callee, world).await?;
    applied_to((at, acting), (called, given), world).await
}

/// What a comparison says, once `>` and `>=` have swapped its operands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Relation {
    Less,
    LessOrEqual,
    Equal,
    NotEqual,
}

/// A comparison, at the role of the head of the type compared.
#[waits]
pub(crate) fn comparison<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Operation { operands, .. } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let (left, operator, right) = {
        let operands: Vec<_> = operands.collect();
        let [(None, left), (Some(operator), right)] = operands[..] else {
            return Err(at.fault(world, Wrong::Malformed));
        };
        (left, operator, right)
    };
    let (relation, swapped) = match operator {
        TokenKind::EqualEqual => (Relation::Equal, false),
        TokenKind::NotEqual => (Relation::NotEqual, false),
        TokenKind::Less => (Relation::Less, false),
        TokenKind::LessEqual => (Relation::LessOrEqual, false),
        TokenKind::Greater => (Relation::Less, true),
        TokenKind::GreaterEqual => (Relation::LessOrEqual, true),
        _ => return Err(at.fault(world, Wrong::Malformed)),
    };
    let checker = &world.world;
    // A node with no type hole is a type, where a sort is expected; one
    // read with no type expected decides, as where no sort is.
    let proposition = match (at.type_, expected(at, world).await?) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(_), Some(expected)) => {
            let asked = checker.asked_at(at.scope, checker.growing().sort_at(None, None));
            is_sort_at(asked, expected, checker).await?
        }
    };
    // Each operand, a hole of a type of its own; the type compared is that
    // of the first with one, read where nothing runs. The other's type is
    // read only where the first is a number, to say that two numbers of
    // two systems meet by a view: elsewhere the call checks it against the
    // first's, and its own reading may wait on what that tells it, as a
    // constructor whose type a binder of its call fixes.
    let mut sides = [None; 2];
    let mut untyped: Array<Cell> = Array::new();
    let mut compared: Option<(Compared, Asked, Value)> = None;
    let nodes = [left, right];
    for index in 0..2 {
        let node = nodes[index];
        let (cell, mention) = part(
            (at, acting),
            (node, Reading::Value),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        sides[index] = Some(mention);
        if !has_a_type_of_its_own(at, node) {
            untyped = untyped.with(cell, world);
            continue;
        }
        if !matches!(compared, None | Some((Compared::Number(_), ..))) {
            continue;
        }
        let (asked, type_) = type_of_part(at, (cell, node), world).await?;
        let this = compared_at(asked, type_, checker).await?;
        match compared {
            None => compared = Some((this, asked, type_)),
            Some((Compared::Number(one), ..)) => match this {
                Compared::Number(other) if same_system(one, other) => {}
                Compared::Number(_) => {
                    let wrong =
                        Wrong::Unwritten("two numbers of two systems, which meet by a view");
                    return Err(at.fault(world, wrong));
                }
                _ => {}
            },
            Some(_) => {}
        }
    }
    if let Some((_, asked, type_)) = compared {
        typed_as(at, untyped, (asked, type_), world).await?;
    }
    let [Some(left), Some(right)] = sides else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let (a, b) = match swapped {
        true => (right, left),
        false => (left, right),
    };
    let given = Array::of([("a", a), ("b", b)], world);
    let negative = nodes.iter().any(|&node| below_zero(at, node));
    let views = move || {
        let wrong = Wrong::Unwritten("two numbers of two systems, which meet by a view");
        at.fault(world, wrong)
    };
    let kind = compared.map(|(kind, ..)| kind);
    // Over numbers, the operands meet in the `Integer` where one is below
    // zero, and an operator of arithmetic in a proposition is read at the
    // `Natural` or the `Integer`: any other meeting reads a view.
    if matches!(kind, Some(Compared::Number(NumberType::Natural(_)))) && negative {
        return Err(views());
    }
    let arithmetic = nodes.iter().any(|&node| is_arithmetic(at, node));
    if proposition
        && arithmetic
        && !matches!(
            kind,
            None | Some(Compared::Number(
                NumberType::Natural(_) | NumberType::Integer { .. } | NumberType::Fraction
            ))
        )
    {
        return Err(views());
    }
    if kind == Some(Compared::Address) {
        let wrong = Wrong::Unwritten("a comparison of two addresses");
        return Err(at.fault(world, wrong));
    }
    let float = kind == Some(Compared::Float);
    let term = match (proposition, relation) {
        (true, Relation::Equal | Relation::NotEqual) => {
            let role = if float { Role::Same } else { Role::Equal };
            let sides = Array::of([("left", left), ("right", right)], world);
            let equal = role_applied((at, acting), role, sides, world).await?;
            match relation {
                Relation::NotEqual => {
                    let not = Array::of([("P", equal)], world);
                    role_applied((at, acting), Role::Not, not, world).await?
                }
                _ => equal,
            }
        }
        (true, Relation::Less | Relation::LessOrEqual) if float => {
            let role = match relation {
                Relation::Less => Role::Before,
                _ => Role::BeforeOrSame,
            };
            role_applied((at, acting), role, given, world).await?
        }
        (false, relation) if float => {
            let role = match relation {
                Relation::Less => Role::DecideBefore,
                Relation::LessOrEqual => Role::DecideBeforeOrSame,
                Relation::Equal => Role::DecideSame,
                Relation::NotEqual => Role::DecideNotSame,
            };
            role_applied((at, acting), role, given, world).await?
        }
        (proposition, relation) => {
            let former = match compared {
                Some((_, asked, type_)) => type_former(asked, type_, checker)
                    .await?
                    .ok_or_else(|| at.fault(world, Wrong::Malformed))?,
                None => {
                    let number = if negative {
                        Role::Integer
                    } else {
                        Role::Natural
                    };
                    let (block, member) = world
                        .syntax
                        .names
                        .role_played(world.syntax.program, number)
                        .ok_or_else(|| at.fault(world, Wrong::Unwritten(missing_role(number))))?;
                    checker.imported_global(block, member)
                }
            };
            let no_order = move || match compared {
                Some((_, _, type_)) => at.fault(
                    world,
                    Wrong::Mismatch {
                        found: None,
                        expected: type_,
                    },
                ),
                None => at.fault(world, Wrong::Malformed),
            };
            match proposition {
                true => {
                    let field = match relation {
                        Relation::Less => "Less",
                        _ => "LessOrEqual",
                    };
                    operation_written((at, acting), (Role::Order, field, former), given, world)
                        .await?
                        .ok_or_else(no_order)?
                }
                false => {
                    let (trait_, field) = match relation {
                        Relation::Less => (Role::DecidableOrder, "less"),
                        Relation::LessOrEqual => (Role::DecidableOrder, "less_or_equal"),
                        Relation::Equal => (Role::DecidableEquality, "decide"),
                        Relation::NotEqual => (Role::DecidableEquality, "differ"),
                    };
                    let decided =
                        operation_written((at, acting), (trait_, field, former), given, world)
                            .await?;
                    match decided {
                        Some(decided) => decided,
                        // The `ghost` decision of the `Order`, and of `!=`
                        // the negation of `==`'s.
                        None => {
                            let field = match relation {
                                Relation::Less => "decide_less",
                                Relation::LessOrEqual => "decide_less_or_equal",
                                Relation::Equal | Relation::NotEqual => "decide_equal",
                            };
                            let decided = operation_written(
                                (at, acting),
                                (Role::Order, field, former),
                                given,
                                world,
                            )
                            .await?
                            .ok_or_else(no_order)?;
                            match relation {
                                Relation::NotEqual => {
                                    let decided = Array::of([("decided", decided)], world);
                                    role_applied((at, acting), Role::DecideNot, decided, world)
                                        .await?
                                }
                                _ => decided,
                            }
                        }
                    }
                }
            }
        }
    };
    written(at, term, acting, world).await
}

/// Whether two numbers are of one system, which a comparison reads at
/// one type: two words are where they are of one sign and one width.
fn same_system(one: NumberType, other: NumberType) -> bool {
    matches!(
        (one, other),
        (NumberType::Natural(_), NumberType::Natural(_))
            | (NumberType::Integer { .. }, NumberType::Integer { .. })
            | (NumberType::Fraction, NumberType::Fraction)
    ) || matches!(
        (one, other),
        (
            NumberType::Fixed { signed, bits },
            NumberType::Fixed { signed: other_signed, bits: other_bits },
        ) if signed == other_signed && bits == other_bits
    )
}

/// What a form that reads a role no declaration of the run plays for the
/// file is counted as.
fn missing_role(role: Role) -> &'static str {
    match role {
        Role::Equal => "a comparison where no Equal is played",
        Role::Same => "a comparison where no Same is played",
        Role::Not => "a comparison where no Not is played",
        _ => "a form whose role is not played",
    }
}

/// The node an operand is written by: past what only stands around it, a
/// mark or an operand with no postfix, which are of the type of what
/// they hold.
fn written_by(at: At<'_>, node: Node) -> Node {
    let statement = at.statement;
    let mut node = node;
    loop {
        node = match statement.expression(node) {
            Expression::Operand { primary, .. } => primary,
            Expression::Marked { operand, .. } => operand,
            _ => return node,
        };
    }
}

/// Whether an operand has a type of its own (`language/values.md`,
/// Operators): one written by a form that reads the type expected of it
/// has none, and takes the type of the other; an operator of arithmetic
/// has the type of its first leaf with one, and a block that only groups,
/// its value's. A loop over a stack of its own.
fn has_a_type_of_its_own(at: At<'_>, node: Node) -> bool {
    let statement = at.statement;
    let mut work = vec![node];
    while let Some(node) = work.pop() {
        let node = written_by(at, node);
        match statement.expression(node) {
            Expression::Operation { level, operands } if level != Level::Comparison => {
                work.extend(operands.map(|(_, operand)| operand));
            }
            Expression::Block {
                mut items,
                has_value: true,
            } => {
                if let (Some(value), None) = (items.next(), items.next()) {
                    work.push(value);
                }
            }
            _ if !matches!(
                statement.kind(node),
                NodeKind::Number
                    | NodeKind::Float
                    | NodeKind::String
                    | NodeKind::Hole
                    | NodeKind::Constructor
                    | NodeKind::UnnamedConstructor
                    | NodeKind::Tuple
                    | NodeKind::List
                    | NodeKind::Array
                    | NodeKind::Block
                    | NodeKind::Match
                    | NodeKind::Lambda
                    | NodeKind::Comparison
            ) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Whether an operand is a number below zero, or an operator of
/// arithmetic one of whose leaves is (`language/values.md`, Propositions
/// over numbers: an operator of arithmetic counts as each of its leaves).
/// A loop over a stack of its own.
fn below_zero(at: At<'_>, node: Node) -> bool {
    let statement = at.statement;
    let mut work = vec![node];
    while let Some(node) = work.pop() {
        match statement.expression(written_by(at, node)) {
            Expression::Number(token) if statement.token_text(token).starts_with('-') => {
                return true;
            }
            Expression::Operation { level, operands } if level != Level::Comparison => {
                work.extend(operands.map(|(_, operand)| operand));
            }
            _ => {}
        }
    }
    false
}

/// Whether an operand is an operator of arithmetic.
fn is_arithmetic(at: At<'_>, node: Node) -> bool {
    matches!(
        at.statement.kind(written_by(at, node)),
        NodeKind::Sum | NodeKind::Product
    )
}
