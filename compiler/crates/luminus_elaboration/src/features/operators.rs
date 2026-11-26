//! An operator and a comparison (`language/values.md`, Operators;
//! `language/tokens.md`, Operators): at a type, each is the operation of
//! the instance the table gives at the former at the head of that type,
//! written as the member the instance's field holds (`table.rs`), applied
//! to the operands. The form reads that head with `Final`; the checker
//! checks the call it writes as any call.
//!
//! - **The type an operation is at** is that of its first operand with a
//!   type of its own, read with no type expected (`Reading::Subject`) and
//!   inferred where nothing runs; each other operand is checked against it,
//!   and meets it as any value meets the type expected of it, a word by its
//!   view (`features/meeting.rs`, `Meet`); an operand with none takes the type of
//!   the other. An operator of arithmetic with none takes
//!   the type expected of it, and where nothing tells it, the `Natural`, or
//!   the `Integer` below zero, in the first of the defaults, as a number
//!   does (`LiteralType`). A comparison with none is over numbers: the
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
//! - **A proposition over numbers of two systems** (`language/values.md`,
//!   Propositions over numbers): its operands meet in the `Integer` where
//!   one is an `Integer`, a word of a signed type or of a sign not known,
//!   or a number below zero, and in the `Natural` otherwise. Each is read
//!   by its view there, written where the operand stands: a word by
//!   `natural` or `integer`, a `Natural` in the `Integer` by
//!   `.NonNegative`. A part or a rational meets no other number. An
//!   operator of arithmetic there counts as each of its leaves: it is read
//!   over numbers (`Reading::OverNumbers`), at the meeting of its leaves,
//!   each read by its view, and a block that only groups is read as its
//!   value is.
//!
//! Not in it, each counted apart with what it needs: an operator of the
//! machine or of floats, whose call gives a tuple bound in front of its
//! statement (the moves); an operator of arithmetic at a type that is no
//! number, which stands only where nothing runs; two addresses.
//!
//! Time: for each operator, one question of the type of an operand, one
//! weak head of that type, one lookup of the table and what reading the
//! field of its instance costs.

use luminus_checker::{
    Asked, Global, NumberType, Played, Value, Wrong, played_at, type_former, value_at,
};
use luminus_names::Role;
use luminus_rules::{
    Acting, Array, Feature, Hole, Refusal, Rules, Within, ask, post, require, waits,
};
use luminus_syntax::{Expression, Level, Node, NodeKind, TokenKind};
use luminus_terms::Term;

use crate::holes::{decided_term, entry};

use crate::Elaborating;
use crate::features::entries::role_applied;
use crate::features::entries::{Named, applied_to, called};
use crate::features::names::{constructor_written, missing_role, role_written};
use crate::features::table::{held_written, holds, instance_at};
use crate::features::{
    At, at, expected, has_a_type_of_its_own, node_kinds, part, view_written, written, written_by,
};
use crate::holes::{Elaborate, Reading, TypeOfHole, place_of};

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
/// type of the first with a type of its own; as an operand of a
/// proposition over numbers (`Reading::OverNumbers`), at the meeting of
/// its leaves, each read by its view there.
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
    let count = operands.len();
    let checker = &world.world;
    // Each operand with a type of its own, a hole of a type of its own;
    // the type of the first, read where nothing runs. Then each with none,
    // made once that type is known and told it: the operand with a type
    // of its own is read first, and the other is checked against it.
    let mut sides: Array<Option<Term>> = Array::of(std::iter::repeat_n(None, count), world);
    let mut found: Option<(Asked, Value)> = None;
    // Over numbers, every operand with a type of its own is read first,
    // with the number each is of.
    let over_numbers = at.reading == Reading::OverNumbers;
    let mut leaves: Array<(usize, Hole, Node, NumberType)> = Array::new();
    let mut numbers = over_numbers;
    for index in luminus_rules::indices(0..count) {
        let (_, node) = operands.read(world)[index];
        if !has_a_type_of_its_own(at, node) {
            continue;
        }
        // The first is read with no type expected, its type read here; each
        // other is checked against it, which it meets as any value meets the
        // type expected of it (`features/meeting.rs`, `Meet`). Over numbers each is
        // read first, an operator of arithmetic by its leaves too.
        let reading = match (over_numbers, found) {
            (true, _) if is_arithmetic(at, node) => Reading::OverNumbers,
            (true, _) | (false, None) => Reading::Subject,
            (false, Some(_)) => Reading::Value,
        };
        let (cell, mention) = part(
            (at, acting),
            (node, reading),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        sides = placed(sides, (index, mention), world);
        if found.is_none() || over_numbers {
            let (asked, type_) = type_of_part(at, (cell, node), world).await?;
            if over_numbers {
                match played_at(asked, type_, checker).await? {
                    Played::Number(number) => {
                        leaves = leaves.with((index, cell, node, number), world);
                    }
                    _ => numbers = false,
                }
            }
            found = found.or(Some((asked, type_)));
        }
    }
    // A proposition over numbers: the operands meet in the `Integer` or
    // the `Natural`, each read by its view there (`language/values.md`,
    // Propositions over numbers). Numbers that meet in neither, as parts,
    // are at the type of the first as anywhere else.
    let negative = operands
        .read(world)
        .iter()
        .any(|&(_, node)| below_zero(at, node));
    let meeting = match numbers {
        true => meeting_of(leaves.read(world).iter().map(|leaf| leaf.3), negative),
        false => None,
    };
    if let Some(meeting) = meeting {
        let type_ = role_written(at, meeting, world)
            .ok_or_else(|| at.fault(world, Wrong::Unwritten(missing_role(meeting))))?;
        let asked = checker.asked_at(at.scope, type_);
        found = Some((asked, value_at(asked, type_, checker).await?));
        for leaf in luminus_rules::indices(0..leaves.read(world).len()) {
            let (index, hole, node, number) = leaves.read(world)[leaf];
            let Some(side) = sides.read(world)[index] else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let operand = At {
                hole,
                node,
                type_: entry(hole, world).await.type_,
                ..at
            };
            let side = viewed((operand, acting), (side, number), meeting, world).await?;
            sides = placed(sides, (index, side), world);
        }
    }
    let mut untyped: Array<Hole> = Array::new();
    for index in luminus_rules::indices(0..count) {
        let (_, node) = operands.read(world)[index];
        if has_a_type_of_its_own(at, node) {
            continue;
        }
        let (cell, mention) = part(
            (at, acting),
            (node, Reading::Value),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        sides = placed(sides, (index, mention), world);
        untyped = untyped.with(cell, world);
    }
    if let Some(found) = found {
        typed_as(at, untyped, found, world).await?;
    }
    let sides = Array::of(sides.read(world).iter().flatten().copied(), world);
    let (asked, type_) = match found {
        Some(found) => found,
        // None has a type of its own: the type expected, and where nothing
        // tells it, the default of a number.
        None => {
            let Some(type_hole) = at.type_ else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let mention = at.mention(world, type_hole)?;
            let default = if negative {
                Role::Integer
            } else {
                Role::Natural
            };
            if let Some(default) = role_written(at, default, world) {
                post(world.literal_type(at.scope, mention, default)).await;
            }
            let asked = checker.asked_at(at.scope, mention);
            (asked, value_at(asked, mention, checker).await?)
        }
    };
    match played_at(asked, type_, checker).await? {
        Played::Number(
            NumberType::Natural(_)
            | NumberType::Integer { .. }
            | NumberType::Part
            | NumberType::Rational,
        ) => {}
        Played::Number(NumberType::Fixed { .. } | NumberType::Float { .. } | NumberType::Open) => {
            let wrong =
                Wrong::Unwritten("an operator of the machine, bound in front of its statement");
            return Err(at.fault(world, wrong));
        }
        Played::Number(NumberType::Other)
        | Played::List
        | Played::Array
        | Played::Address
        | Played::Sort
        | Played::Other => {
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
    (part, node): (Hole, Node),
    world: &'w Elaborating<'b>,
) -> Result<(Asked, Value), Refusal> {
    let checker = &world.world;
    let Some((term, scope)) = decided_term(part, world).await else {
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
    untyped: Array<Hole>,
    (asked, type_): (Asked, Value),
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    for index in luminus_rules::indices(0..untyped.read(world).len()) {
        let cell = untyped.read(world)[index];
        let Some(type_hole) = entry(cell, world).await.type_ else {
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
        require(checker.converts(asked, same), ()).await;
    }
    Ok(())
}

/// `sides`, with the operand at `index` written `mention`.
fn placed(
    sides: Array<Option<Term>>,
    (index, mention): (usize, Term),
    world: &Elaborating<'_>,
) -> Array<Option<Term>> {
    let read = sides.read(world).iter().enumerate();
    let placed = read.map(|(at, side)| if at == index { Some(mention) } else { *side });
    Array::of(placed, world)
}

/// The field `field` of the instance of the trait `trait_` the table gives
/// at `former`, applied to `given`, for the node of `at`; none where the
/// table gives none.
#[waits]
fn operation_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (trait_, field, former): (Role, &'static str, Global),
    given: Named,
    world: &'w Elaborating<'b>,
) -> Result<Option<Term>, Refusal> {
    let Some(instance) = instance_at(at, (trait_, former), world)? else {
        return Ok(None);
    };
    let held = holds(at, (instance, field), world).await?;
    let callee = held_written((at, acting), (instance, held), world).await?;
    let called = called((at, acting), callee, world).await?;
    Ok(Some(
        applied_to((at, acting), (called, given), world).await?,
    ))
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
            played_at(asked, expected, checker).await? == Played::Sort
        }
    };
    // Each operand with a type of its own, a hole of a type of its own; the
    // type compared is that of the first, read where nothing runs. One
    // with none is made once that type is known, and told it. The other's type is
    // read only where the first is a number, to say that two numbers of
    // two systems meet by a view: elsewhere the call checks it against the
    // first's, and its own reading may wait on what that tells it, as a
    // constructor whose type a binder of its call fixes.
    let mut sides = [None; 2];
    let mut untyped: Array<Hole> = Array::new();
    let mut compared: Option<(Played, Asked, Value)> = None;
    // What each operand with a type of its own is a number of, where both
    // are read.
    let mut systems = [None; 2];
    let mut cells = [None; 2];
    let nodes = [left, right];
    for index in 0..2 {
        let node = nodes[index];
        if !has_a_type_of_its_own(at, node) {
            continue;
        }
        // Read with no type expected: the comparison reads its type, and
        // two numbers of two systems meet by the view it writes. In a
        // proposition, an operator of arithmetic counts as each of its
        // leaves: it is at their meeting.
        let reading = match proposition && is_arithmetic(at, node) {
            true => Reading::OverNumbers,
            false => Reading::Subject,
        };
        let (cell, mention) = part(
            (at, acting),
            (node, reading),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        sides[index] = Some(mention);
        cells[index] = Some(cell);
        // Only the systems of two numbers that are no floats are read.
        if !matches!(
            compared,
            None | Some((
                Played::Number(
                    NumberType::Natural(_)
                        | NumberType::Integer { .. }
                        | NumberType::Fixed { .. }
                        | NumberType::Open
                        | NumberType::Part
                        | NumberType::Rational
                        | NumberType::Other
                ),
                ..
            ))
        ) {
            continue;
        }
        let (asked, type_) = type_of_part(at, (cell, node), world).await?;
        let this = played_at(asked, type_, checker).await?;
        if let Played::Number(number) = this
            && !matches!(number, NumberType::Float { .. })
        {
            systems[index] = Some(number);
        }
        if compared.is_none() {
            compared = Some((this, asked, type_));
        }
    }
    let negative = nodes.iter().any(|&node| below_zero(at, node));
    // A proposition over numbers of two systems: its operands meet in the
    // `Integer` or the `Natural`, each read by its view.
    let meeting = match (proposition, systems) {
        (true, [Some(one), Some(other)]) if !same_system(one, other) => {
            Some(meeting_of([one, other], negative).ok_or_else(|| {
                let wrong = Wrong::Unwritten("two numbers of two systems, which meet by a view");
                at.fault(world, wrong)
            })?)
        }
        (true, [Some(NumberType::Natural(_)), None] | [None, Some(NumberType::Natural(_))])
            if negative =>
        {
            Some(Role::Integer)
        }
        _ => None,
    };
    if let Some(meeting) = meeting {
        let type_ = role_written(at, meeting, world)
            .ok_or_else(|| at.fault(world, Wrong::Unwritten(missing_role(meeting))))?;
        let asked = checker.asked_at(at.scope, type_);
        let value = value_at(asked, type_, checker).await?;
        let played = played_at(asked, value, checker).await?;
        compared = Some((played, asked, value));
        for index in 0..2 {
            if let (Some(side), Some(system)) = (sides[index], systems[index]) {
                // The view stands where its operand stands: an operator of
                // arithmetic, at the meeting of its own leaves, is read in
                // the `Integer` by `.NonNegative` where that meeting is the
                // `Natural`.
                let Some(hole) = cells[index] else {
                    return Err(at.fault(world, Wrong::Malformed));
                };
                let operand = At {
                    hole,
                    node: nodes[index],
                    type_: entry(hole, world).await.type_,
                    ..at
                };
                sides[index] =
                    Some(viewed((operand, acting), (side, system), meeting, world).await?);
            }
        }
    }
    // An operand with no type of its own is made once the type compared
    // is known, and told it.
    for index in 0..2 {
        let node = nodes[index];
        if has_a_type_of_its_own(at, node) {
            continue;
        }
        let (cell, mention) = part(
            (at, acting),
            (node, Reading::Value),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        sides[index] = Some(mention);
        untyped = untyped.with(cell, world);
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
    let views = move || {
        let wrong = Wrong::Unwritten("two numbers of two systems, which meet by a view");
        at.fault(world, wrong)
    };
    let kind = compared.map(|(kind, ..)| kind);
    // Over numbers, the operands meet in the `Integer` where one is below
    // zero, and an operator of arithmetic in a proposition is read at the
    // `Natural` or the `Integer`: any other meeting reads a view.
    if matches!(kind, Some(Played::Number(NumberType::Natural(_)))) && negative {
        return Err(views());
    }
    let arithmetic = nodes.iter().any(|&node| is_arithmetic(at, node));
    if proposition
        && arithmetic
        && !matches!(
            kind,
            None | Some(Played::Number(
                NumberType::Natural(_)
                    | NumberType::Integer { .. }
                    | NumberType::Part
                    | NumberType::Rational
            ))
        )
    {
        return Err(views());
    }
    if kind == Some(Played::Address) {
        let wrong = Wrong::Unwritten("a comparison of two addresses");
        return Err(at.fault(world, wrong));
    }
    let float = matches!(kind, Some(Played::Number(NumberType::Float { .. })));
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

/// Where numbers of two systems meet in a proposition, or the leaves of
/// an operator of arithmetic there (`language/values.md`, Propositions
/// over numbers): in the `Integer` where one is an `Integer`, a word of a
/// signed type or of a sign not known, or where an operand is below zero;
/// else in the `Natural`. A part or a rational meets no other number:
/// none.
fn meeting_of(systems: impl IntoIterator<Item = NumberType>, negative: bool) -> Option<Role> {
    let mut integer = negative;
    for system in systems {
        match system {
            NumberType::Integer { .. }
            | NumberType::Open
            | NumberType::Fixed { signed: true, .. } => integer = true,
            NumberType::Natural(_) | NumberType::Fixed { signed: false, .. } => {}
            NumberType::Part
            | NumberType::Rational
            | NumberType::Float { .. }
            | NumberType::Other => {
                return None;
            }
        }
    }
    Some(if integer {
        Role::Integer
    } else {
        Role::Natural
    })
}

/// Whether a number of `system` is a number of `meeting`, the `Natural`
/// or the `Integer`, read with no view.
fn of_meeting(system: NumberType, meeting: Role) -> bool {
    matches!(
        (system, meeting),
        (NumberType::Natural(_), Role::Natural) | (NumberType::Integer { .. }, Role::Integer)
    )
}

/// `side`, a number of `system`, read by its view in `meeting`, the
/// `Natural` or the `Integer`: a word by `natural` or `integer`, a
/// `Natural` in the `Integer` by `.NonNegative`, a number of `meeting` as
/// it is.
#[waits]
fn viewed<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (side, system): (Term, NumberType),
    meeting: Role,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    match (system, meeting) {
        (NumberType::Fixed { .. } | NumberType::Open, Role::Natural) => {
            view_written((at, acting), (side, Role::NaturalOf), world).await
        }
        (NumberType::Fixed { .. } | NumberType::Open, _) => {
            view_written((at, acting), (side, Role::IntegerOf), world).await
        }
        (NumberType::Natural(_), Role::Integer) => {
            let (block, member) = world
                .syntax
                .names
                .role_played(world.syntax.program, Role::Integer)
                .ok_or_else(|| at.fault(world, Wrong::Unwritten(missing_role(Role::Integer))))?;
            let integer = world.world.imported_global(block, member);
            let non_negative = constructor_written(at, integer, 0, world).ok_or_else(|| {
                at.fault(world, Wrong::Unwritten("a number of the block's Integer"))
            })?;
            Ok(world.world.growing().application(non_negative, &[side]))
        }
        _ if of_meeting(system, meeting) => Ok(side),
        _ => Err(at.fault(world, Wrong::Malformed)),
    }
}

/// Whether two numbers are of one system, which a comparison reads at
/// one type: two words are where they are of one sign and one width, and
/// two words of a sign or a width not closed are read at the first's type,
/// which the call checks the second against.
fn same_system(one: NumberType, other: NumberType) -> bool {
    matches!(
        (one, other),
        (NumberType::Natural(_), NumberType::Natural(_))
            | (NumberType::Integer { .. }, NumberType::Integer { .. })
            | (NumberType::Part, NumberType::Part)
            | (NumberType::Rational, NumberType::Rational)
            | (NumberType::Open, NumberType::Open)
    ) || matches!(
        (one, other),
        (
            NumberType::Fixed { signed, bits },
            NumberType::Fixed { signed: other_signed, bits: other_bits },
        ) if signed == other_signed && bits == other_bits
    )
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
