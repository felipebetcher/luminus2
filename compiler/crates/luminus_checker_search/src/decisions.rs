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
//! `Callee::Field`). At a type that is no number of the table the
//! operation is always the field (`Written::Field`): a field there need
//! not call a member on its own binders by their names. A comparison
//! that decides is the field of the `DecidableOrder` or
//! `DecidableEquality` the table gives, and where it gives none, the
//! `ghost` decision of the `Order`; in tracked code the `ghost` one is
//! asked first (`decision_at`, `Decided`). What a
//! field holds is read where it is asked, from the instance admitted, and
//! kept for the run, which the printer reads to write an operator back
//! (`operator_of_member`). The call is then written as any call
//! (`luminus_checker`, `expression.rs`, `call_written`): what the function owes is a binder
//! the call leaves out, which the end of the statement fills. Where the
//! run has no trait of the operation's role, the operator is LUS1004,
//! naming the form.
//!
//! The decision of a goal by the head of `P`, which `decide(P)` and the
//! deciders read (`decision_value`, `decision_by_head`; `luminus_checker`, `decide.rs`), is
//! the field of the instance that decides it.
//!
//! Time: three lookups of the table for an operation and, the first time
//! in a run, one read of the instance's field; one step of computing for
//! each head read, and one application for each decision.

use crate::layer::Searching;
use luminus_checker_asking::instances::{is_former, key_of, role_key};
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::layer::CheckerLayer;
use luminus_checker_state::resolve::InTable;
use luminus_checker_state::roles::plays;
use luminus_names::names::Key;
use luminus_names::operations::{HELD, Held, Relation};
use luminus_names::role_table::Role;
use luminus_rules::{EliminationShape, HeadShape, Shape, Value};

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
    let read = check.read_goal_head(
        declared,
        &mut |check, function| {
            let mut telescope = check.telescope(function)?;
            while telescope.given() < telescope.count() {
                arguments.push(Value::from(check.bind(&mut telescope)?));
            }
            Ok::<_, luminus_checker_state::checker::Stop>(Some(check.result(&telescope)?))
        },
        &mut |check, head| Ok(check.judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_rules::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_rules::GoalHead::Result(result) => result,
        luminus_rules::GoalHead::Waits(_) => declared,
    };
    let value = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(target),
        &arguments,
    )?
    .0;
    // The instance is opened to its record, and its field read as it is.
    let mut value = check.weak_head(value)?;
    while let Some(neutral) = luminus_checker_asking::shapes::stuck(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        value,
    )? {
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
    let Some((_, Some(parameters))) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let Some((_, Some(fields))) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        value,
    )?
    else {
        return Ok(None);
    };
    let held = check.argument_at(fields, parameters.count() + index as u32)?;
    head_member(check, held, own)
}

/// The number of the field of that name of a record type.
pub fn field_index(
    check: &mut Searching<'_>,
    type_: Value,
    field: &str,
) -> Stopping<Option<usize>> {
    let Some((_, signs)) = luminus_checker_report::printer::field_signs(check, type_)? else {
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
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let read = (|| {
            let mut type_ = check.declared_type_of(target)?;
            let mut binders = 0;
            while check.settled_head(type_)?.function_type().is_some() {
                let mut telescope = check.telescope(type_)?;
                while telescope.given() < telescope.count() {
                    check.bind(&mut telescope)?;
                    binders += 1;
                }
                type_ = check.result(&telescope)?;
            }
            Ok::<_, Stop>(field_index(check, type_, field)?.map(|index| (index, binders)))
        })();
        Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp(
            read,
        ))
    })?;
    let read = match tried {
        luminus_checker_state::checker::Tried::GivenUp(read) => read,
        luminus_checker_state::checker::Tried::Kept(()) => Ok(None),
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
pub struct Field<'s> {
    pub instance: Admitted<'s>,
    pub binders: usize,
    pub index: u32,
}

/// What decides a relation at a former: the member the field of the
/// instance holds where the field is a call of one, and the field itself
/// otherwise.
#[derive(Clone, Copy)]
pub enum Decides<'s> {
    Member(Admitted<'s>),
    Field(Field<'s>),
}

/// How an operation at a former is written (`language/tokens.md`,
/// Operators).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Written {
    /// As the member the instance's field calls, where it calls one: at
    /// a number of the table, whose instances' fields call the member of
    /// the operation on their own binders.
    Member,
    /// As the instance's field, at any other type, as the fix of LUS2016
    /// writes the call (`instance.sum(a = a, b = b)`): a field read as
    /// the member it calls would be given the operands by the names of
    /// the field's binders, which that member need not have.
    Field,
}

/// What a field of the instance at a former decides, by the member it
/// holds or as the field, as `written` says. None where the table gives
/// no instance there.
pub(crate) fn decides<'s>(
    check: &mut Searching<'s>,
    former: Key,
    held_: Held,
    written: Written,
) -> Stopping<Option<Decides<'s>>> {
    if written == Written::Member
        && let Some(found) = held(check, former, held_)?
    {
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
            Shape::Rigid(mentioned, _) | Shape::Constructed(mentioned, _) => {
                return Ok(Some((mentioned.block, mentioned.member)));
            }
            Shape::Neutral(neutral) => {
                let mut eliminated = Some(neutral);
                while let Some(at) = eliminated {
                    let read = check.neutral(at);
                    if read
                        .elimination
                        .and_then(luminus_rules::EliminationShape::case)
                        .is_some()
                    {
                        return Ok(None);
                    }
                    eliminated = read.of;
                }
                let found = match check.neutral(neutral).head {
                    luminus_rules::HeadShape::Definition(mentioned) => {
                        Some((mentioned.block, mentioned.member))
                    }
                    luminus_rules::HeadShape::Member(member) => check
                        .shape(member)?
                        .0
                        .member_applied()
                        .map(|(mentioned, _)| (mentioned.block, mentioned.member)),
                    HeadShape::Local(_)
                    | HeadShape::Unknown { .. }
                    | HeadShape::Cast { .. }
                    | HeadShape::Unopened(_)
                    | HeadShape::Ap { .. }
                    | HeadShape::Join { .. }
                    | HeadShape::Decided(_) => None,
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
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_) => return Ok(None),
        }
    }
}

/// The member the field of the instance at a former holds, of a block
/// admitted (`language/tokens.md`, Operators): the instance the table
/// gives at the slot of the field's trait and the former, read at its
/// binders as variables. None where the table gives none there, or its
/// field calls no member. Read once in a run (`CheckerState::held`).
/// O(1) expected past the first read.
pub fn held<'s>(
    check: &mut Searching<'s>,
    former: Key,
    held: Held,
) -> Stopping<
    Option<(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
    )>,
> {
    Ok(held_giving(check, former, held)?.map(|(found, _)| found))
}

/// The member the field of the instance at a former holds, as `held`,
/// with whether it gives a tuple (`gives_tuple`), which the run keeps
/// beside it.
fn held_giving<'s>(
    check: &mut Searching<'s>,
    former: Key,
    held: Held,
) -> Stopping<Option<(Admitted<'s>, bool)>> {
    if luminus_checker_state::kept::reads_kept(check)
        && let Some(found) = check.state.held().get(&(former, held))
    {
        return Ok(found.map(|(block, member, tuple)| ((block, member), tuple)));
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
            let tried = luminus_checker_state::checker::attempt(check, |check| {
                Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp(
                    field_member(check, target, Some(block), field),
                ))
            })?;
            let found = match tried {
                luminus_checker_state::checker::Tried::GivenUp(found) => found,
                luminus_checker_state::checker::Tried::Kept(()) => Ok(None),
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
    check.state.hold((former, held), found);
    Ok(found.map(|(block, member, tuple)| ((block, member), tuple)))
}

/// What an operation is at a former (`language/tokens.md`, Operators):
/// the member the field of the instance of its trait holds, where
/// `written` asks for it, with whether it gives a tuple, the result and
/// its equation, as an operation of the machine does; or the field
/// itself, which gives the value. None where the table gives the former no
/// instance of the trait. The one reading of an operation at a former,
/// a number of the table or any other type.
pub fn operation_at<'s>(
    check: &mut Searching<'s>,
    former: Key,
    held_: Held,
    written: Written,
) -> Stopping<Option<(Decides<'s>, bool)>> {
    if written == Written::Member
        && let Some((found, tuple)) = held_giving(check, former, held_)?
    {
        return Ok(Some((Decides::Member(found), tuple)));
    }
    Ok(instance_field(check, former, held_)?.map(|field| (Decides::Field(field), false)))
}

/// Whether a member gives a tuple: the result and its equation, as an
/// operation of the machine does, which is no operator where it is
/// printed.
pub fn gives_tuple<'s>(
    check: &mut Searching<'s>,
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
) -> Stopping<bool> {
    let target = check.rules.import(block, member);
    let mut type_ = check.declared_type_of(target)?;
    while check.settled_head(type_)?.function_type().is_some() {
        let mut telescope = check.telescope(type_)?;
        while telescope.given() < telescope.count() {
            check.bind(&mut telescope)?;
        }
        type_ = check.result(&telescope)?;
    }
    Ok(luminus_checker_asking::shapes::kind(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )? == luminus_checker_asking::shapes::Kind::TupleType)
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
    while check.settled_head(type_)?.function_type().is_some() {
        let mut telescope = check.telescope(type_)?;
        while telescope.given() < telescope.count() {
            let parameter = check.parameter(&telescope)?;
            if let Some((former, _)) = luminus_checker_asking::shapes::called(
                check,
                luminus_checker_asking::shapes::Stands::AsItStands,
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

/// Which decision of a comparison is asked first (`language/tokens.md`,
/// Operators; `language/values.md`, Where an operator stands).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Decided {
    /// The field of the `DecidableOrder` or the `DecidableEquality` that
    /// runs, where the operands may hold values: where code runs, where
    /// nothing is counted and in what the checker computes.
    Running,
    /// The `ghost` one of the `Order`, where the operation is erased and
    /// its operands are held `ghost`: in tracked code, which holds every
    /// `free` value so, and a type with a decision that runs is `free`.
    Ghost,
}

/// The decision of a comparison at a former: the one `decided` asks
/// first, and where the former has none, the other: the field of its
/// `DecidableOrder` or `DecidableEquality` that runs, or the `ghost` one
/// of its `Order` (`language/tokens.md`, Operators). `!=` with no
/// decision of its own is the negation of `==`: the second says so. None
/// where the former has neither.
pub fn decision_at<'s>(
    check: &mut Searching<'s>,
    former: Key,
    relation: Relation,
    (decided, written): (Decided, Written),
) -> Stopping<Option<(Decides<'s>, bool)>> {
    let order = |check: &mut Searching<'s>| {
        let (relation, negated) = match relation {
            Relation::NotEqual => (Relation::Equal, true),
            other @ (Relation::Less | Relation::LessOrEqual | Relation::Equal) => (other, false),
        };
        Ok::<_, Stop>(
            decides(check, former, Held::Ghost(relation), written)?.map(|found| (found, negated)),
        )
    };
    if decided == Decided::Ghost
        && let Some(found) = order(check)?
    {
        return Ok(Some(found));
    }
    if let Some(found) = decides(check, former, Held::Decision(relation), written)? {
        return Ok(Some((found, false)));
    }
    match decided {
        Decided::Running => order(check),
        Decided::Ghost => Ok(None),
    }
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
        let Some((former, _)) = luminus_checker_asking::shapes::called(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            type_,
        )?
        else {
            return Ok(None);
        };
        if !is_former(check, &former) {
            return Ok(None);
        }
        return Ok(
            match decision_at(
                check,
                key_of(&former),
                Relation::Equal,
                (Decided::Running, Written::Member),
            )? {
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
    Ok(
        match decision_at(check, former, relation, (Decided::Running, Written::Member))? {
            Some((found, false)) => Some(found),
            _ => None,
        },
    )
}

/// The decision of `Not(Equal(a, b))` at a type whose `!=` runs, a field
/// of its `DecidableEquality`: `decide_not` of a decision that runs reads
/// its proposition as a key, which an operand of the program is not.
/// None elsewhere.
pub(crate) fn negated_equality<'s>(
    check: &mut Searching<'s>,
    equal: Value,
) -> Stopping<Option<Decides<'s>>> {
    let Some((mentioned, Some(arguments))) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        equal,
    )?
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
    let Some((former, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    if !is_former(check, &former) {
        return Ok(None);
    }
    decides(
        check,
        key_of(&former),
        Held::Decision(Relation::NotEqual),
        Written::Member,
    )
}

/// The head of a proposition, read before each step of computing it: a
/// `Not`, or a head the table decides (`decisions.rs`,
/// `decision_by_head`). A loop over the steps. O(the steps).
pub fn head<'s>(check: &mut Searching<'s>, proposition: Value) -> Stopping<Head<'s>> {
    let read = check.read_goal_head(
        proposition,
        &mut |_, _| Ok::<_, luminus_checker_state::checker::Stop>(None),
        &mut |check, value| at_head(check, value),
    )?;
    Ok(match read {
        luminus_rules::GoalHead::Stopped(head, _) => head,
        // A head not known yet is no head the table has no decision for:
        // whoever reads it waits for it (`language/syntax.md`,
        // Unification).
        luminus_rules::GoalHead::Waits(on) => {
            return Err(luminus_checker_state::checker::waits(on));
        }
        luminus_rules::GoalHead::Result(_) => Head::Undecided,
    })
}

/// What a head a proposition is read to says: a `Not`, or a head the table
/// decides; none for any other, which is opened a step.
pub(crate) fn at_head<'s>(check: &mut Searching<'s>, value: Value) -> Stopping<Option<Head<'s>>> {
    let (shape, _) = check.shape(value)?;
    let (head, arguments) = match shape.member_applied() {
        Some((mentioned, arguments)) => (
            mentioned.block.map(|block| (block, mentioned.member)),
            arguments,
        ),
        None => match shape {
            Shape::Neutral(neutral) => {
                let read = check.neutral(neutral);
                match (read.head, read.elimination) {
                    (
                        HeadShape::Definition(mentioned),
                        Some(EliminationShape::Apply(arguments)),
                    ) => (
                        mentioned.block.map(|block| (block, mentioned.member)),
                        Some(arguments),
                    ),
                    _ => (None, None),
                }
            }
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..) => (None, None),
        },
    };
    let Some((block, member)) = head else {
        return Ok(None);
    };
    if let Some(arguments) = arguments
        && arguments.count() == 1
        && luminus_checker_state::roles::plays(check, block, member, Role::Not)
    {
        return Ok(Some(Head::Not(check.argument_at(arguments, 0)?)));
    }
    Ok(
        crate::decisions::decision_by_head(check, block, member, arguments)?
            .map(|decides| Head::Decided(decides, value)),
    )
}

/// The decision the table gives a proposition, as a value, with its type
/// `Decision(P)`, for a decider that writes a proof of values. The
/// decision is applied to the arguments of the head read: an order of a
/// number is decided at its own arguments, its keys and its operands,
/// and `Equal(T, a, b)` at the keys of `T` and its operands, as the
/// expected type of each decision's role fixes (`luminus_checker_state`, `roles.rs`). None where
/// the head is none the table decides, and at a `Not` but that of `Equal`
/// at an integer type: `decide_not` is written as a call (`decision`).
pub fn decision_value(
    check: &mut Searching<'_>,
    _at: impl luminus_checker_state::checker::Where,
    proposition: Value,
) -> Stopping<Option<(Value, Value)>> {
    let (decides, read) = match head(check, proposition)? {
        Head::Decided(decides, read) => (decides, read),
        Head::Not(inner) => match crate::decisions::negated_equality(check, inner)? {
            Some(found) => (found, inner),
            None => return Ok(None),
        },
        Head::Undecided => return Ok(None),
    };
    let Some(arguments) = decided_at(check, read)? else {
        return Ok(None);
    };
    let value = match decides {
        crate::decisions::Decides::Member((block, member)) => {
            let target = check.rules.import(block, member);
            luminus_checker_asking::unify::applied(
                check,
                luminus_rules::Callee::Member(target),
                &arguments,
            )?
            .0
        }
        // The instance at the first arguments, its keys, and its field at
        // the rest, the operands.
        crate::decisions::Decides::Field(field) => {
            let (block, member) = field.instance;
            let Some((keys, operands)) = arguments.split_at_checked(field.binders) else {
                return Ok(None);
            };
            let target = check.rules.import(block, member);
            let instance = luminus_checker_asking::unify::applied(
                check,
                luminus_rules::Callee::Member(target),
                keys,
            )?
            .0;
            let decision = check.field_of(instance, field.index)?;
            luminus_checker_asking::unify::applied(
                check,
                luminus_rules::Callee::Value(decision),
                operands,
            )?
            .0
        }
    };
    let Some(type_) =
        luminus_checker_asking::library::library_value(check, Role::Decision, &[proposition])?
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
    let (mentioned, arguments) = match shape.member_applied() {
        Some((mentioned, Some(arguments))) => (mentioned, arguments),
        Some((_, None)) | None => match shape {
            Shape::Neutral(neutral) => match check.neutral(neutral) {
                luminus_rules::NeutralShape {
                    head: HeadShape::Definition(mentioned),
                    elimination: Some(EliminationShape::Apply(arguments)),
                    ..
                } => (mentioned, arguments),
                _ => return Ok(None),
            },
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_) => return Ok(None),
        },
    };
    let values = (0..arguments.count())
        .map(|position| check.argument_at(arguments, position))
        .collect::<Result<Vec<_>, _>>()?;
    let equal = mentioned.block.is_some_and(|block| {
        luminus_checker_state::roles::plays(check, block, mentioned.member, Role::Equal)
    });
    if !equal {
        return Ok(Some(values));
    }
    let [type_, a, b] = values[..] else {
        return Ok(None);
    };
    let mut keys = match luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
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

/// What the head of a proposition is, read a step at a time.
pub enum Head<'s> {
    /// `Not(Q)`, and `Q`.
    Not(Value),
    /// A head the table decides: what decides it, and the proposition as
    /// read.
    Decided(crate::decisions::Decides<'s>, Value),
    /// None the table decides, and it computes no further.
    Undecided,
}

/// A member of a block admitted.
pub(crate) type Admitted<'s> = (
    &'s std::sync::Arc<luminus_rules::terms::Block>,
    luminus_rules::terms::Member,
);

/// A member of a block, admitted or the block in work (none).
pub(crate) type MemberOf<'s> = (
    Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
    luminus_rules::terms::Member,
);

/// What the field of the instance at the former of a domain holds.
pub fn domain_held<'s>(
    check: &mut Searching<'s>,
    domain: luminus_checker_state::operations::Domain,
    what: luminus_names::operations::Held,
) -> Stopping<Option<Admitted<'s>>> {
    let Some(former) = luminus_checker_asking::instances::role_key(check, domain.former()) else {
        return Ok(None);
    };
    held(check, former, what)
}
