//! Operators (`language/values.md`,
//! Operators; `language/tokens.md`, Traits and instances): each operator
//! is sugar for a name of the library, and so is each operation of a
//! trait of the prelude at a number. This module is the one place that
//! says which.
//!
//! A call of a function of an operation is `called.rs`, an operator
//! whose operand's type waits `waiting.rs`, and a comparison and a
//! proposition over numbers `comparisons.rs`.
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
//! **Where nothing runs** (`language/values.md`, Where an operator
//! stands): in erased or tracked code, in what the checker computes and
//! in a function the checker runs, a function written inside what it
//! computes among them unless the value computed may hold it (What runs),
//! as the count says where the walk stands (`Check::code_runs_here`,
//! which an operator waits on where the type computed is not known yet,
//! `code_waits`), the operation is erased, and at a type
//! that is no number of the table an operator is the operation of the
//! instance the table gives the former of its operands' type, its field
//! applied to them, as the fix of LUS2016 writes the call where code runs
//! (`Written::Field`); with no instance it is LUS2001. One reading of the
//! table serves both, a number and any other type (`operation_at`,
//! `decision_at`). In tracked code an operator, of arithmetic or a
//! comparison that decides, is the call of that operation in an erased
//! position: the value of a statement written `ghost` in front of its
//! statement, whose operands are erased there, and the operator is its
//! name (`erased_in_tracked_code`; `luminus_checker_tokens`,
//! `in_front.rs`, `bound_ghost`), so a `ghost` operand is no value that
//! must exist, and a comparison is the decision the table gives.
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
//! hole the checker decides (`luminus_checker_propositions`, `judgment.rs`).
//!
//! **Floats.** Two floats of one type (`Numeric::Float`) are a number
//! whose instances' `+`, `-`, `*` and `/` are externals of `floats.lus` that
//! give their result and its `Gives`, as an operator of the machine
//! does, and `<`, `<=` and `==` are `Before`, `BeforeOrSame` and `Same`,
//! IEEE 754's, decided by the externals of the module of `Float`: what no
//! instance says (`language/values.md`, Floats). Floats have no order
//! trait.
//!
//! An operation is the field of the instance of its trait
//! (`luminus_checker_goals`, `decisions.rs`), found in the table of instances (`luminus_checker_asking`, `instances.rs`).
//!
//! Time: O(1) beside the walk of the operands and the rule of the call:
//! an operation is three lookups of the table and, the first time in a
//! run, one read of the instance's field; whatever the program holds.

use crate::calls::call::walked;
use crate::calls::written::call_written;
use crate::operators::called::function_called;
use crate::operators::comparisons::comparison;
use crate::operators::waiting::{Operated, an_operand_waits, code_waits, waits};
use crate::walk::entries::not_built;
use crate::walk::root::Walking;
use crate::walk::steps::{Step, postpone};
use luminus_abstract_syntax::{Node, Operands, OperationForm, Operator, TypeSource};
use luminus_checker_asking::instances::{beyond_numbers, is_former, key_of, no_instance};
use luminus_checker_asking::library::library;
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::decisions::{Decides, Field, Written, decision_at, held, operation_at};
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::{Answered as _, Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::operations::{Domain, Spelling};
use luminus_checker_tokens::call::checked::{checked, field_written};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::names::Key;
use luminus_names::operations::{Held, Operation, Relation};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::terms::Kind;
use luminus_rules::{Expected, Numeric, Typed, Value};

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
    check: &mut Searching<'_, 's>,
    operation: Operation,
    operand: Value,
) -> Stopping<
    Option<(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
    )>,
> {
    let Some(former) = former_of(&mut check.asking(), operand)? else {
        return Ok(None);
    };
    held(check, former, Held::Operation(operation))
}

/// The slot of the table a type of operands is at: the declared former
/// at its head; none where it is headed by no former, a variable among
/// them. Read as the type stands: whoever asks has read that it waits
/// on no unknown.
pub(super) fn former_of(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<Key>> {
    let Some((former, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    Ok(is_former(check.checker, &former).then(|| key_of(&former)))
}

/// What an operation is written as: a role of the library, where no
/// instance says it (`Equal`, the orders of two floats), or the member a
/// field of an instance holds.
#[derive(Clone, Copy)]
pub(super) enum Callee<'s> {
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
    /// What an operation at a former is written as.
    fn of(found: Decides<'s>) -> Self {
        match found {
            Decides::Member((block, member)) => Self::Member(block, member),
            Decides::Field(field) => Self::Field(field),
        }
    }

    /// The callee, mentioned where the operation stands.
    pub(super) fn typed(
        self,
        check: &mut Walking<'s>,
        node: Node,
        form: &'static str,
    ) -> Stopping<Typed> {
        match self {
            Self::Role(role) => library(check.asking().checker, node, role, form),
            Self::Member(block, member) => {
                luminus_checker_state::resolve::member(&mut check.checker, block, member)
            }
            Self::Field(field) => {
                let (block, member) = field.instance;
                let instance = move |check: &mut Walking<'s>| {
                    luminus_checker_state::resolve::member(&mut check.checker, block, member)
                };
                field_written(
                    check,
                    |check| match field.binders {
                        0 => instance(check),
                        _ => call_written(check, node, instance, Vec::new()),
                    },
                    field.index,
                )
            }
        }
    }
}

/// The number system numbers meet in (`language/values.md`, Propositions
/// over numbers): the `Integer` where one is an `Integer`, a word of a
/// signed type or of a sign not known, or a number below zero, and the
/// `Natural` otherwise. Operands meet so, and arguments of one binder
/// whose type is open where nothing runs (`call.rs`, `call`).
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
/// fields of the instances at `former`, the slot of the operands' type,
/// written as `written` says. Two floats are what no instance says: IEEE 754's orders and
/// `Same`.
pub(super) fn related<'s>(
    check: &mut Walking<'s>,
    relation: Relation,
    (float, former, written): (bool, Option<Key>, Written),
    proposition: bool,
) -> Stopping<Option<(Callee<'s>, bool)>> {
    let order = |check: &mut Walking<'s>, operation| match former {
        Some(former) => Ok::<_, Stop>(
            operation_at(
                &mut check.searching(),
                former,
                Held::Operation(operation),
                written,
            )?
            .map(|(found, _)| (Callee::of(found), false)),
        ),
        None => Ok(None),
    };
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
        (true, Relation::Less) => order(check, Operation::Less)?,
        (true, Relation::LessOrEqual) => order(check, Operation::LessOrEqual)?,
        (false, relation) => {
            let Some(former) = former else {
                return Ok(None);
            };
            decision_at(&mut check.searching(), former, relation, written)?
                .map(|(decides, negated)| (Callee::of(decides), negated))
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

pub(super) fn is_literal(check: &Walking<'_>, operand: &Operand) -> Option<bool> {
    let Operand::Node(node) = operand else {
        return None;
    };
    let statement = check.checker.here.statement();
    match statement.type_source(*node) {
        TypeSource::Literal { literal, .. } => Some(statement.digits(literal).starts_with('-')),
        TypeSource::Constructor { .. } => Some(false),
        TypeSource::Named
        | TypeSource::Own
        | TypeSource::Lambda
        | TypeSource::Hole
        | TypeSource::Tuple
        | TypeSource::List
        | TypeSource::Array
        | TypeSource::EndsIn
        | TypeSource::Arithmetic(_) => None,
    }
}

/// Whether a part is an operator of arithmetic.
pub(super) fn is_arithmetic(check: &Walking<'_>, node: Node) -> bool {
    match check.checker.here.statement().expression(node).operation() {
        Some(OperationForm::Arithmetic(_)) => true,
        Some(OperationForm::Comparison(_)) | None => false,
    }
}

/// An operand walked, where it has a type of its own. One that takes its
/// type from where it stands is walked once the operation is known.
pub(super) fn typed(check: &mut Walking<'_>, operand: Operand) -> Stopping<Operand> {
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
/// number, a constructor or a `_` written as it stands, and an operator of
/// arithmetic over such parts (`language/values.md`, Operators: "an
/// operand with no type of its own takes the type of the other"; a `_` is
/// found as a binder left out is, `language/syntax.md`, Holes); a block
/// that only groups is its value (`luminus_abstract_syntax`). A loop over a stack
/// of its own.
// tidy(ends): the syntax of the part, a tree
pub(crate) fn takes_its_type(check: &Walking<'_>, node: Node) -> bool {
    let statement = check.checker.here.statement();
    let mut work = vec![node];
    while let Some(node) = work.pop() {
        match statement.type_source(node) {
            TypeSource::Literal { .. } | TypeSource::Constructor { .. } | TypeSource::Hole => {}
            TypeSource::Arithmetic(operands) => work.extend(operands.map(|(_, part)| part)),
            TypeSource::Named
            | TypeSource::Own
            | TypeSource::Lambda
            | TypeSource::Tuple
            | TypeSource::List
            | TypeSource::Array
            | TypeSource::EndsIn => return false,
        }
    }
    true
}

/// What the type of a walked operand is to a number; none for an
/// operand not walked, and for one whose type is not known yet.
pub(super) fn numeric_of(
    check: &mut luminus_rules::Check<'_>,
    operand: &Operand,
) -> Stopping<Option<Numeric>> {
    let Operand::Walked { part, .. } = operand else {
        return Ok(None);
    };
    let type_ = part.type_();
    if check.converting().waits_on(type_)?.is_some() {
        return Ok(None);
    }
    Ok(Some(check.converting().numeric(type_)?))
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
            &mut check.checker,
            node,
            "an operation with no operand",
            "values.md#operators",
        )
        .into());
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
                    false,
                )
            }
            None => {
                let proposition = read == Read::Type
                    || match expected {
                        Some(expected) => {
                            luminus_checker_asking::shapes::kind(
                                &mut check.asking(),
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
                Some(asked) => checked(&mut check.tokens(), node, typed, asked),
                None => Ok(typed),
            };
        }
        left = Operand::Walked {
            node,
            part: luminus_rules::Typing::part_apart(check, walk)?,
        };
    }
    Err(not_built(
        &mut check.checker,
        node,
        "an operation of one operand",
        "values.md#operators",
    )
    .into())
}

/// An operator of arithmetic on two operands, the left first. `forced`
/// says its definition ends, where operands whose type nothing gave are
/// numbers, as a literal's is (`language/values.md`, Literals).
#[expect(
    clippy::too_many_arguments,
    reason = "the operator, its operands and what is asked of it, as a step that waits keeps them"
)]
pub(super) fn arithmetic<'s>(
    check: &mut Walking<'s>,
    node: Node,
    operation: Operation,
    spelling: Spelling<'s>,
    operands: [Operand; 2],
    expected: Option<Value>,
    whole: bool,
    forced: bool,
) -> Stopping<Typed> {
    // Where the walk of the operator began, taken on every path that
    // answers: a `Began` left open stands above the one of whoever walks
    // the operator, which then cannot take its own, as a step taken up
    // in its place does (`luminus_checker_tokens`, `waiting.rs`,
    // `place_written`).
    let mut began = Some(check.checker.rules.counting().began());
    let answer = arithmetic_begun(
        check,
        node,
        (operation, spelling),
        operands,
        (expected, whole, forced),
        &mut began,
    );
    match (answer, began) {
        (Ok(typed), Some(began)) => {
            check.checker.rules.counting().began_unused(began)?;
            Ok(typed)
        }
        (answer, _) => answer,
    }
}

/// `arithmetic`, given where its walk began, which a statement in front
/// takes where the operator is bound there.
fn arithmetic_begun<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (operation, spelling): (Operation, Spelling<'s>),
    [left, right]: [Operand; 2],
    (expected, whole, forced): (Option<Value>, bool, bool),
    began: &mut Option<luminus_rules::Began>,
) -> Stopping<Typed> {
    // The type expected says which operation it is.
    let mut domain = None;
    let mut tuple_expected = whole;
    if let Some(expected) = expected
        && check
            .checker
            .rules
            .converting()
            .waits_on(expected)?
            .is_none()
    {
        tuple_expected = luminus_checker_asking::shapes::kind(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            expected,
        )? == luminus_checker_asking::shapes::Kind::TupleType;
        let numeric = check.checker.rules.converting().numeric(expected)?;
        domain = Domain::of(numeric);
    }
    let (mut left, mut right) = (left, right);
    // A type of the operands that is no number.
    let mut other = None;
    if domain.is_none() {
        // Else the operand that has a type of its own, read first.
        left = typed(check, left)?;
        right = typed(check, right)?;
        for operand in [&left, &right] {
            match numeric_of(&mut check.checker.rules, operand)? {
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
        let operands = [left, right];
        if domain.is_none()
            && !forced
            && let Some(on) = an_operand_waits(&mut check.checker.rules, &operands)?.or(
                // Where code runs is not known yet either.
                match other {
                    Some(_) => code_waits(&mut check.checker.rules)?,
                    None => None,
                },
            )
        {
            let operated = Operated::Arithmetic {
                operation,
                asked: expected,
                whole,
            };
            return waits(check, node, spelling, operated, operands, on);
        }
        [left, right] = operands;
        if let Some(type_) = other {
            if let Spelling::Function(block, member) = spelling {
                // The function over any instance of its trait.
                return function_called(check, node, block, member, left, right);
            }
            // Where code runs the operation would be a call the operator
            // hides; wherever nothing runs it is erased, and is the
            // instance's operation (`language/values.md`, Where an
            // operator stands).
            if check.checker.rules.counting().code_runs_here()? {
                let (trait_, field) = operation.trait_and_field();
                return Err(beyond_numbers(
                    &mut check.asking(),
                    node,
                    spelling,
                    (trait_, Some(field)),
                    type_,
                    [&left, &right],
                ));
            }
        }
    }
    if domain.is_none() && other.is_none() {
        if check.checker.rules.count_kept().position_here().erased() {
            // Numbers that nothing gives a type are of the numbers the
            // checker reasons with, where nothing runs.
            let negative = [&left, &right]
                .iter()
                .any(|operand| is_literal(check, operand) == Some(true));
            domain = Some(if negative {
                Domain::Integer
            } else {
                Domain::Natural
            });
        } else if let Spelling::Function(block, member) = spelling {
            // The function of an operation over any instance of its trait,
            // whose type a later statement may fix: its instance is found
            // at the end of the definition.
            return function_called(check, node, block, member, left, right);
        } else {
            return Err(check.checker.error_found_by(
                Code::CannotInfer,
                "values.md#literals",
                at_node(node),
                Message::new(
                    "nothing gives the type of the operands of {operator}: no integer type is the default",
                )
                .with("operator", Named::Text(spelling.form().to_owned())),
            ));
        }
    }
    // The slot of the table: the former of the number, or of the type
    // that is no number.
    let former = match (domain, other) {
        (Some(domain), _) => check
            .checker
            .members
            .offered(domain.former())
            .map(luminus_checker_state::roles::Played::key),
        (None, Some(type_)) => former_of(&mut check.asking(), type_)?,
        (None, None) => None,
    };
    let found = match former {
        Some(former) => {
            let written = written_at(domain);
            operation_at(
                &mut check.searching(),
                former,
                Held::Operation(operation),
                written,
            )?
        }
        None => None,
    };
    let (name, gives_tuple) = match (found, spelling) {
        (Some((found, gives_tuple)), _) => (Callee::of(found), gives_tuple),
        // The table gives the type no instance of the trait: the
        // function over the instance its call is given.
        (None, Spelling::Function(block, member)) => {
            return function_called(check, node, block, member, left, right);
        }
        (None, Spelling::Operator(_)) => {
            return Err(no_instance(
                check.asking().checker,
                node,
                spelling,
                operation,
                domain,
            ));
        }
    };
    let (typed, bound) = erased_in_tracked_code(check, node, |check| {
        call_written(
            check,
            node,
            |check| name.typed(check, node, spelling.form()),
            vec![(Some("a"), left), (Some("b"), right)],
        )
    })?;
    if !gives_tuple || tuple_expected {
        return Ok(typed);
    }
    if bound {
        // Bound in front already: the operator is the first field of its
        // name.
        return field_written(check, |_| Ok(typed), 0);
    }
    let began = began.take().ok_or(luminus_rules::Wrong::malformed())?;
    machine_result(&mut check.tokens(), node, began, typed)
}

/// The call of an operation, walked by `walk`: in tracked code, where
/// the operation is erased, the value of a statement written `ghost` in
/// front of the statement in work, whose operands are erased there, and
/// the answer is its name (`language/values.md`, Where an operator
/// stands, Hoisting); anywhere else, or where no statement stands in
/// front, the call where it stands. The second says it was bound. O(1)
/// beside `walk`.
pub(super) fn erased_in_tracked_code<'s>(
    check: &mut Walking<'s>,
    node: Node,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<Typed>,
) -> Stopping<(Typed, bool)> {
    match check.checker.rules.count_kept().position_here().kind() {
        Kind::Tracked => match luminus_checker_tokens::in_front::bound_ghost(check, node, walk)? {
            Ok(name) => Ok((name, true)),
            Err(walk) => Ok((walk(check)?, false)),
        },
        Kind::Runs | Kind::Erased | Kind::Checked => Ok((walk(check)?, false)),
    }
}

/// How an operation is written at the slot of its operands: at a number
/// of the table as the member its instance's field calls, at any other
/// type as the instance's field (`Written`).
pub(super) fn written_at(domain: Option<Domain>) -> Written {
    match domain {
        Some(_) => Written::Member,
        None => Written::Field,
    }
}

/// The type of the first operand walked.
pub(super) fn type_of_operands(operands: &[Operand; 2]) -> Option<Value> {
    operands.iter().find_map(|operand| match operand {
        Operand::Walked { part, .. } => Some(part.type_()),
        Operand::Node(_) | Operand::LeftOut(_) | Operand::Value { .. } | Operand::Values { .. } => {
            None
        }
    })
}

/// The result of an operator of the machine: the first field of its
/// call, which is bound in front of its statement where code runs.
fn machine_result(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    node: Node,
    began: luminus_rules::Began,
    typed: Typed,
) -> Stopping<Typed> {
    // In what the checker computes, the top level among it, the call
    // stands in place; and where nothing runs, but in a statement of its
    // own there: in a type or an erased argument it is the call in
    // place, and its equation is no hypothesis (`language/values.md`,
    // Hoisting).
    let here = check.checker.rules.count_kept().position_here();
    let in_place = match here.erased() {
        true => !luminus_checker_tokens::in_front::erased_statement_here(&check.tokens()),
        false => !here.in_code(),
    } || !check
        .tokens
        .token_frames()
        .any::<luminus_checker_tokens::in_front::Front>();
    let typed = if in_place {
        check.checker.rules.counting().began_unused(began)?;
        typed
    } else {
        match luminus_checker_tokens::in_front::bound(&mut check.tokens(), node, began, typed)?
            .answer()
        {
            Some(name) => name,
            None => {
                return Err(crate::front::bound_in_front::no_statement_takes(
                    check.checker(),
                    node,
                    "an operator of the machine where no statement stands in front",
                    "values.md#operators",
                ));
            }
        }
    };
    field_written(check, |_| Ok(typed), 0)
}

/// An operand taken out of its place, which holds its node until it is
/// put back.
pub(super) fn taken(place: &mut Operand) -> Operand {
    let node = place.node();
    std::mem::replace(place, Operand::Node(node))
}

/// A word where a `Natural` or an `Integer` is expected is read by
/// `natural` or `integer`, wherever it stands; none for any other pair
/// of types. A signed word where a `Natural` is expected is LUS2001, and
/// one whose sign waits is read once the sign is fixed.
pub(crate) fn read_as_number(
    check: &mut Walking<'_>,
    node: Node,
    typed: Typed,
    expected: Expected,
) -> Stopping<Result<Typed, Typed>> {
    let found = typed.type_();
    if check
        .checker
        .rules
        .converting()
        .waits_on(expected.type_())?
        .is_some()
        || check.checker.rules.converting().waits_on(found)?.is_some()
    {
        return Ok(Err(typed));
    }
    let Numeric::Fixed { signed, .. } = check.checker.rules.converting().numeric(found)? else {
        return Ok(Err(typed));
    };
    let asked = check.checker.rules.converting().numeric(expected.type_())?;
    // A word whose sign waits is read where the sign is fixed: unsigned,
    // it is a `Natural`, and signed, LUS2001.
    if signed.is_none()
        && asked == Numeric::Natural
        && let Some(on) = check.typing().numeric_waits(found)?
    {
        let step = Step::Word {
            node,
            word: typed,
            expected,
        };
        return postpone(check, step, Some(expected), on, at_node(node)).map(Ok);
    }
    let reading = match asked {
        Numeric::Natural if signed != Some(false) => {
            return Err(check.checker.error_found_by(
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
    let word = Operand::Walked { node, part: typed };
    let read = call_written(
        check,
        node,
        |check| library(check.asking().checker, node, reading, form),
        vec![(Some("x"), word)],
    )?;
    checked(&mut check.tokens(), node, read, expected).map(Ok)
}
