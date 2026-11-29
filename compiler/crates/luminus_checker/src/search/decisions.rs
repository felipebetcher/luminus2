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
//! (`walk/expression.rs`, `call_written`): what the function owes is a binder
//! the call leaves out, which the end of the statement fills. Where the
//! run has no trait of the operation's role, the operator is LUS1004,
//! naming the form.
//!
//! The decision of a goal by the head of `P`, which `decide(P)` and the
//! deciders read (`decision_value`, `decision_by_head`; `walk/decide.rs`), is
//! the field of the instance that decides it.
//!
//! Time: three lookups of the table for an operation and, the first time
//! in a run, one read of the instance's field; one step of computing for
//! each head read, and one application for each decision.

use crate::asking::instances::{is_former, key_of, role_key};
use crate::search::layer::Searching;
use crate::state::checker::{Stop, Stopping};
use crate::state::layer::Layer;
use crate::state::resolve::InTable;
use crate::state::roles::plays;
use crate::walk::decide::Head;
use crate::walk::operators::{Admitted, MemberOf, Operation, Relation};
use luminus_names::names::{At, Key};
use luminus_names::role_table::Role;
use luminus_rules::{EliminationShape, HeadShape, Shape, Value};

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
pub(crate) const HELD: [(Role, &str, Held); 16] = [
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

/// The member at the head of a field of an instance, at its binders as
/// variables.
pub(crate) fn field_member<'s>(
    check: &mut Searching<'s>,
    target: luminus_rules::terms::Target,
    own: Option<&std::sync::Arc<luminus_rules::terms::Block>>,
    field: &str,
) -> Stopping<Option<MemberOf<'s>>> {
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
            Ok::<_, crate::state::checker::Stop>(Some(check.result(&telescope)?))
        },
        &mut |check, head| Ok(check.judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_rules::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_rules::GoalHead::Result(result) => result,
        luminus_rules::GoalHead::Waits(_) => declared,
    };
    let value =
        crate::asking::unify::applied(check, luminus_rules::Callee::Member(target), &arguments)?.0;
    // The instance is opened to its record, and its field read as it is.
    let mut value = check.weak_head(value)?;
    while let Some(neutral) =
        crate::asking::shapes::stuck(check, crate::asking::shapes::Stands::AsItStands, value)?
    {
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
    let Some((_, Some(parameters))) =
        crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(None);
    };
    let Some((_, Some(fields))) =
        crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, value)?
    else {
        return Ok(None);
    };
    let held = check.argument_at(fields, parameters.count() + index as u32)?;
    head_member(check, held, own)
}

/// The number of the field of that name of a record type.
pub(crate) fn field_index(
    check: &mut Searching<'_>,
    type_: Value,
    field: &str,
) -> Stopping<Option<usize>> {
    let Some((_, signs)) = crate::report::printer::field_signs(check, type_)? else {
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
pub(crate) fn instance_field<'s>(
    check: &mut Searching<'s>,
    former: Key,
    held: Held,
) -> Stopping<Option<Field<'s>>> {
    let Some(&(role, field, _)) = HELD.iter().find(|(_, _, what)| *what == held) else {
        return Ok(None);
    };
    let Some(trait_) = role_key(check, role) else {
        return Ok(None);
    };
    let InTable::Declared(Some(block), member) = check.state.instance((trait_, former)) else {
        return Ok(None);
    };
    let target = check.rules.import(block, member);
    // The field is read off the instance's type, and what reading did is
    // taken back.
    let tried = crate::state::checker::attempt(check, |check| {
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
        Ok(crate::state::checker::Tried::<(), _>::GivenUp(read))
    })?;
    let read = match tried {
        crate::state::checker::Tried::GivenUp(read) => read,
        crate::state::checker::Tried::Kept(()) => Ok(None),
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
pub(crate) fn decides<'s>(
    check: &mut Searching<'s>,
    former: Key,
    held_: Held,
) -> Stopping<Option<Decides<'s>>> {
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
pub(crate) fn head_member<'s>(
    check: &mut Searching<'s>,
    value: Value,
    own: Option<&std::sync::Arc<luminus_rules::terms::Block>>,
) -> Stopping<Option<MemberOf<'s>>> {
    let is_own = |block: Option<&std::sync::Arc<luminus_rules::terms::Block>>| match (block, own) {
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
                        luminus_rules::EliminationShape::Match(_)
                        | luminus_rules::EliminationShape::Take(..),
                    ) = read.elimination
                    {
                        return Ok(None);
                    }
                    eliminated = read.of;
                }
                let found = match check.neutral(neutral).head {
                    luminus_rules::HeadShape::Definition(mentioned) => {
                        Some((mentioned.block, mentioned.member))
                    }
                    luminus_rules::HeadShape::Member(member) => match check.shape(member)?.0 {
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
/// field calls no member. Read once in a run (`CheckerState::held`).
/// O(1) expected past the first read.
pub(crate) fn held<'s>(
    check: &mut Searching<'s>,
    former: Key,
    held: Held,
) -> Stopping<
    Option<(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
    )>,
> {
    if crate::state::kept::reads_kept(check)
        && let Some(found) = check.state.held.get(&(former, held))
    {
        return Ok(found.map(|(block, member, _)| (block, member)));
    }
    let Some(&(role, field, _)) = HELD.iter().find(|(_, _, what)| *what == held) else {
        return Ok(None);
    };
    let Some(trait_) = role_key(check, role) else {
        return Ok(None);
    };
    let found = match check.state.instance((trait_, former)) {
        InTable::Declared(Some(block), member) => {
            let target = check.rules.import(block, member);
            let tried = crate::state::checker::attempt(check, |check| {
                Ok(crate::state::checker::Tried::<(), _>::GivenUp(
                    field_member(check, target, Some(block), field),
                ))
            })?;
            let found = match tried {
                crate::state::checker::Tried::GivenUp(found) => found,
                crate::state::checker::Tried::Kept(()) => Ok(None),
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
    check.state.held.insert((former, held), found);
    Ok(found.map(|(block, member, _)| (block, member)))
}

/// Whether a member gives a tuple: the result and its equation, as an
/// operation of the machine does, which is no operator where it is
/// printed.
pub(crate) fn gives_tuple<'s>(
    check: &mut Searching<'s>,
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
) -> Stopping<bool> {
    let target = check.rules.import(block, member);
    let mut type_ = check.declared_type_of(target)?;
    while let Value::FunctionType(_) = check.weak_head(type_)? {
        let mut telescope = check.telescope(type_)?;
        while telescope.given() < telescope.count() {
            check.bind(&mut telescope)?;
        }
        type_ = check.result(&telescope)?;
    }
    Ok(
        crate::asking::shapes::kind(check, crate::asking::shapes::Stands::AsItStands, type_)?
            == crate::asking::shapes::Kind::TupleType,
    )
}

/// What a member is the field of, where it is one: the field and the
/// former, of the instance at the head of the type of its last binder
/// that `HELD` reads. For the printer, which writes an operator in its
/// place. O(the fields `HELD` names).
pub(crate) fn held_by<'s>(
    check: &mut Searching<'s>,
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
) -> Stopping<Option<(Held, Key)>> {
    let target = check.rules.import(block, member);
    let mut type_ = check.declared_type_of(target)?;
    let mut last = None;
    while let Value::FunctionType(_) = check.weak_head(type_)? {
        let mut telescope = check.telescope(type_)?;
        while telescope.given() < telescope.count() {
            let parameter = check.parameter(&telescope)?;
            if let Some((former, _)) = crate::asking::shapes::called(
                check,
                crate::asking::shapes::Stands::AsItStands,
                parameter,
            )? && is_former(check, &former)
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

/// The decision of a comparison at a former: the field of its
/// `DecidableOrder` or `DecidableEquality` that runs, and where it has
/// none, the `ghost` one of its `Order` (`language/tokens.md`, Operators).
/// `!=` with no decision of its own is the negation of `==`: the second
/// says so. None where the former has neither.
pub(crate) fn decision_at<'s>(
    check: &mut Searching<'s>,
    former: Key,
    relation: Relation,
) -> Stopping<Option<(Decides<'s>, bool)>> {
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
    check: &mut Searching<'s>,
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    arguments: Option<luminus_rules::Arguments>,
) -> Stopping<Option<Decides<'s>>> {
    if let Some(arguments) = arguments
        && arguments.count() == 3
        && plays(check, block, member, Role::Equal)
    {
        let type_ = check.argument_at(arguments, 0)?;
        let Some((former, _)) =
            crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, type_)?
        else {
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
    check: &mut Searching<'s>,
    equal: Value,
) -> Stopping<Option<Decides<'s>>> {
    let Some((mentioned, Some(arguments))) =
        crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, equal)?
    else {
        return Ok(None);
    };
    let Some(block) = mentioned.block else {
        return Ok(None);
    };
    if arguments.count() != 3 || !plays(check, block, mentioned.member, Role::Equal) {
        return Ok(None);
    }
    let type_ = check.argument_at(arguments, 0)?;
    let Some((former, _)) =
        crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(None);
    };
    if !is_former(check, &former) {
        return Ok(None);
    }
    decides(check, key_of(&former), Held::Decision(Relation::NotEqual))
}

/// The head of a proposition, read before each step of computing it: a
/// `Not`, or a head the table decides (`search/decisions.rs`,
/// `decision_by_head`). A loop over the steps. O(the steps).
pub(crate) fn head<'s>(check: &mut Searching<'s>, proposition: Value) -> Stopping<Head<'s>> {
    let read = check.goal_head(
        proposition,
        &mut |_, _| Ok::<_, crate::state::checker::Stop>(None),
        &mut |check, value| at_head(check, value),
    )?;
    Ok(match read {
        luminus_rules::GoalHead::Stopped(head, _) => head,
        luminus_rules::GoalHead::Waits(_) | luminus_rules::GoalHead::Result(_) => Head::Undecided,
    })
}

/// What a head a proposition is read to says: a `Not`, or a head the table
/// decides; none for any other, which is opened a step.
pub(crate) fn at_head<'s>(check: &mut Searching<'s>, value: Value) -> Stopping<Option<Head<'s>>> {
    let (shape, _) = check.shape(value)?;
    let (head, arguments) = match shape {
        Shape::Rigid(mentioned, arguments) => (
            mentioned.block.map(|block| (block, mentioned.member)),
            arguments,
        ),
        Shape::Neutral(neutral) => {
            let read = check.neutral(neutral);
            match (read.head, read.elimination) {
                (HeadShape::Definition(mentioned), Some(EliminationShape::Apply(arguments))) => (
                    mentioned.block.map(|block| (block, mentioned.member)),
                    Some(arguments),
                ),
                _ => (None, None),
            }
        }
        _ => (None, None),
    };
    let Some((block, member)) = head else {
        return Ok(None);
    };
    if let Some(arguments) = arguments
        && arguments.count() == 1
        && crate::state::roles::plays(check, block, member, Role::Not)
    {
        return Ok(Some(Head::Not(check.argument_at(arguments, 0)?)));
    }
    Ok(
        crate::search::decisions::decision_by_head(check, block, member, arguments)?
            .map(|decides| Head::Decided(decides, value)),
    )
}

/// The decision the table gives a proposition, as a value, with its type
/// `Decision(P)`, for a decider that writes a proof of values. The
/// decision is applied to the arguments of the head read: an order of a
/// number is decided at its own arguments, its keys and its operands,
/// and `Equal(T, a, b)` at the keys of `T` and its operands, as the
/// expected type of each decision's role fixes (`state/roles.rs`). None where
/// the head is none the table decides, and at a `Not` but that of `Equal`
/// at an integer type: `decide_not` is written as a call (`decision`).
pub(crate) fn decision_value(
    check: &mut Searching<'_>,
    _at: At,
    proposition: Value,
) -> Stopping<Option<(Value, Value)>> {
    let (decides, read) = match head(check, proposition)? {
        Head::Decided(decides, read) => (decides, read),
        Head::Not(inner) => match crate::search::decisions::negated_equality(check, inner)? {
            Some(found) => (found, inner),
            None => return Ok(None),
        },
        Head::Undecided => return Ok(None),
    };
    let Some(arguments) = decided_at(check, read)? else {
        return Ok(None);
    };
    let value = match decides {
        crate::search::decisions::Decides::Member((block, member)) => {
            let target = check.rules.import(block, member);
            crate::asking::unify::applied(check, luminus_rules::Callee::Member(target), &arguments)?
                .0
        }
        // The instance at the first arguments, its keys, and its field at
        // the rest, the operands.
        crate::search::decisions::Decides::Field(field) => {
            let (block, member) = field.instance;
            let Some((keys, operands)) = arguments.split_at_checked(field.binders) else {
                return Ok(None);
            };
            let target = check.rules.import(block, member);
            let instance =
                crate::asking::unify::applied(check, luminus_rules::Callee::Member(target), keys)?
                    .0;
            let decision = check.field_of(instance, field.index)?;
            crate::asking::unify::applied(check, luminus_rules::Callee::Value(decision), operands)?
                .0
        }
    };
    let Some(type_) = crate::asking::library::library_value(check, Role::Decision, &[proposition])?
    else {
        return Ok(None);
    };
    Ok(Some((value, type_)))
}

/// What a decision is applied to: the arguments of the head read, and
/// for `Equal(T, a, b)` the arguments of the former of `T` and then `a`
/// and `b`. O(the arguments).
pub(crate) fn decided_at(check: &mut Searching<'_>, read: Value) -> Stopping<Option<Vec<Value>>> {
    let (shape, _) = check.shape(read)?;
    let (mentioned, arguments) = match shape {
        Shape::Rigid(mentioned, Some(arguments)) => (mentioned, arguments),
        Shape::Neutral(neutral) => match check.neutral(neutral) {
            luminus_rules::NeutralShape {
                head: HeadShape::Definition(mentioned),
                elimination: Some(EliminationShape::Apply(arguments)),
                ..
            } => (mentioned, arguments),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let values = (0..arguments.count())
        .map(|position| check.argument_at(arguments, position))
        .collect::<Result<Vec<_>, _>>()?;
    let equal = mentioned.block.is_some_and(|block| {
        crate::state::roles::plays(check, block, mentioned.member, Role::Equal)
    });
    if !equal {
        return Ok(Some(values));
    }
    let [type_, a, b] = values[..] else {
        return Ok(None);
    };
    let mut keys = match crate::asking::shapes::called(
        check,
        crate::asking::shapes::Stands::AsItStands,
        type_,
    )? {
        Some((_, Some(arguments))) => (0..arguments.count())
            .map(|position| check.argument_at(arguments, position))
            .collect::<Result<Vec<_>, _>>()?,
        _ => Vec::new(),
    };
    keys.extend([a, b]);
    Ok(Some(keys))
}
