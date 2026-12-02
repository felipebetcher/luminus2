//! The readers that take a value apart by its shape, one for each
//! question (`language/values.md`, `loop`, The carried type).
//!
//! The rules read a value one level deep (`Check::shape`), and an
//! unknown at the head is one of its answers. A reader that matches the
//! shapes it wants and sends the rest to an `else` takes an unknown head
//! for "none": no former, no constructor, no sort. Where the unknown is
//! a part of a loop's head not decided yet, that answer is wrong once the
//! head keeps the part, and nothing said so. So the checker asks the
//! rules' `shape` in these readers and in the walks that read every
//! shape (unification, meetings, the printer, a value written back), each
//! listed with why (`luminus_cli/tests/structure.rs`, `DECIDERS`).
//!
//! Each reader is told where it reads (`Stands`), a value its caller
//! must give:
//!
//! - **As it stands**: the type an expression is checked against, or a
//!   reading whose "no" only proves less or leaves a choice to a later
//!   step. A part read there is left open: the rule's own answer at an
//!   unknown is "no" (a `T` where a `Content(T)` is expected is no
//!   content), and a later step does not reopen it.
//! - **Where the step stands**: a value a step takes apart, or a move
//!   it chooses by, where the rest of its block is read under the answer.
//!   Such a step cannot wait (`luminus_checker`, `steps.rs`: a step waits before its rule
//!   begins, never inside it), so a part of a loop's head the reading
//!   rests on is kept, as every such step keeps it, and the value is read
//!   again (`heads::where_it_stands`).
//!
//! An unknown that is no part of a head is answered "none" by either:
//! the step that could wait on it asks before its rule begins
//! (`Check::waits_on`), and a refusal that leaves a rule's walk is a
//! fault of the compiler (`luminus_checker_report`, `blame.rs`), not a wait.
//!
//! The questions, each with its one reader: the former, constructor or
//! declared member a value is at its weak head, with its arguments
//! (`called`), and so the constructors of the `type` it is
//! (`CheckerState::constructors`), its declaration, and whether two
//! values are one (`same_member`); the member a value is a call of,
//! rigid or waiting (`member_called`); whether it is a call of the member
//! a role names (`library::library_call`, and `roles::plays` of a
//! member read); the kind of a type (`kind`); the neutral a value is
//! (`stuck`); and whether it is a literal (`literal`). A reader of a
//! rule that answers the rules' refusal reads the head as it stands
//! (`called_as_it_stands`).
//!
//! Time: a weak head and one reading of the rules, and where the step
//! stands one more for each part kept, at most the parts of the heads
//! that wait. Space: O(1).

use luminus_rules::{Arguments, Check, Mentioned, Neutral, Shape, Value, Wrong};

use crate::layer::Asking;
use luminus_checker_report::printer::called_as_it_stands;
use luminus_checker_state::checker::Stopping;
use luminus_rules::terms::Read as _;

/// A member called: its block, none for the block in work, the member
/// and its arguments, none where it is not called.
pub(crate) type Called<'s> = (
    Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
    luminus_rules::terms::Member,
    Option<Arguments>,
);

/// Where a reader reads a value (the top of this module).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stands {
    /// As the value stands: a part of a loop's head is left open.
    AsItStands,
    /// Where the step stands: a part of a loop's head the reading rests
    /// on is kept, and the value read again.
    WhereTheStepStands,
}

/// The kind of a type at its weak head, as a step that builds or reads a
/// value of it asks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Sort,
    FunctionType,
    TupleType,
    /// A former called, a variable, a value that waits, an unknown.
    Other,
}

/// `value` read by `reading`, where `stands` says.
fn read<'s, T>(
    check: &mut Asking<'s>,
    stands: Stands,
    value: Value,
    reading: impl Fn(&mut Check<'s>, Value) -> Result<T, Wrong>,
) -> Stopping<T> {
    match stands {
        Stands::AsItStands => Ok(reading(check, value)?),
        Stands::WhereTheStepStands => {
            crate::heads::where_it_stands(check, |check| Ok(reading(check, value)?))
        }
    }
}

/// The former, constructor or declared member `value` is at its weak
/// head, with its arguments once it is called; none for any other value.
pub fn called<'s>(
    check: &mut Asking<'s>,
    stands: Stands,
    value: Value,
) -> Stopping<Option<(Mentioned<'s>, Option<Arguments>)>> {
    read(check, stands, value, called_as_it_stands)
}

/// The member `value` is a call of at its weak head, rigid, or waiting
/// as a call of a definition with no value yet (`roles::called`):
/// its block, none for the block in work, the member and its arguments,
/// none where it is not called. None for any other value.
pub fn member_called<'s>(
    check: &mut Asking<'s>,
    stands: Stands,
    value: Value,
) -> Stopping<Option<Called<'s>>> {
    read(check, stands, value, |check, value| {
        let weak = check.weak_head(value)?;
        Ok({
            let shape = check.shape(weak)?.0;
            match shape.member_applied() {
                Some((mentioned, arguments)) => {
                    Some((mentioned.block, mentioned.member, arguments))
                }
                None => match shape {
                    Shape::Neutral(neutral) => luminus_checker_state::roles::called(check, neutral)
                        .map(|(block, member, arguments)| (block, member, Some(arguments))),
                    Shape::Sort(..)
                    | Shape::FunctionType
                    | Shape::Function
                    | Shape::TupleType
                    | Shape::Tuple(_)
                    | Shape::Local(_)
                    | Shape::Unknown { .. }
                    | Shape::Literal(_)
                    | Shape::Rigid(..)
                    | Shape::Constructed(..) => None,
                },
            }
        })
    })
}

/// Whether `value` is a literal at its weak head, a number or a list.
pub fn literal(check: &mut Asking<'_>, stands: Stands, value: Value) -> Stopping<bool> {
    read(check, stands, value, |check, value| {
        let weak = check.weak_head(value)?;
        Ok(check.shape(weak)?.0.literal().is_some())
    })
}

/// The kind of the type `type_` at its weak head.
pub fn kind(check: &mut Asking<'_>, stands: Stands, type_: Value) -> Stopping<Kind> {
    read(check, stands, type_, |check, type_| {
        let weak = check.weak_head(type_)?;
        Ok(match check.shape(weak)?.0 {
            Shape::Sort(..) => Kind::Sort,
            Shape::FunctionType => Kind::FunctionType,
            Shape::TupleType => Kind::TupleType,
            Shape::Function
            | Shape::Tuple(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Neutral(_)
            | Shape::Literal(_) => Kind::Other,
        })
    })
}

/// The neutral `value` is, forced: a call or an elimination that waits
/// on a variable, on a member with no body or on another such; none for
/// any other value. It is read before a step of a rule that compares
/// opens it (`Check::weak_head`), so a call of an order is read as that
/// call and not as what its definition says: a reader that wants the weak
/// head gives it.
pub fn stuck(check: &mut Asking<'_>, stands: Stands, value: Value) -> Stopping<Option<Neutral>> {
    read(check, stands, value, |check, value| {
        Ok(match check.shape(value)?.0 {
            Shape::Neutral(neutral) => Some(neutral),
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_) => None,
        })
    })
}

/// Whether two mentions name one member of one block.
pub fn same_member(one: &Mentioned<'_>, other: &Mentioned<'_>) -> bool {
    one.member == other.member
        && match (one.block, other.block) {
            (Some(one), Some(other)) => std::sync::Arc::ptr_eq(one, other),
            (None, None) => true,
            _ => false,
        }
}

/// The former at the weak head of a type, by the address of its block
/// and its place there.
pub fn former_of(check: &mut Asking<'_>, type_: Value) -> Stopping<Option<Former>> {
    Ok(
        match crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)? {
            Some((mentioned, _)) => Some((
                luminus_checker_state::checker::address(mentioned.block).unwrap_or(0),
                mentioned.member.index() as u32,
            )),
            _ => None,
        },
    )
}

/// The constructor a value is written with at its weak head, a list
/// literal read as its constructors; none for any other value.
pub fn constructor_head(check: &mut Asking<'_>, value: Value) -> Stopping<Option<ConstructorHead>> {
    let mut weak = check.weak_head(value)?;
    if let Some(literal) = check.shape(weak)?.0.literal()
        && let Some(_) = check.literal(literal).list()
    {
        weak = check.constructor_written(weak)?;
    }
    let Some((mentioned, _)) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, weak)?
    else {
        return Ok(None);
    };
    let declaration = match mentioned.block {
        Some(block) => block.declaration(mentioned.member),
        None => check.writer().declaration(mentioned.member),
    };
    let Some((_, former, number, _)) =
        declaration.and_then(luminus_rules::terms::Declaration::constructor)
    else {
        return Ok(None);
    };
    let block = mentioned
        .block
        .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize);
    Ok(Some((block, former, number)))
}

/// The former of a type, as the hypotheses are kept by head
/// (`unify.rs`, `head_of`).
pub type Former = (usize, u32);

/// A constructor head: the block of its former, its former and its
/// number.
pub type ConstructorHead = (
    usize,
    luminus_rules::terms::Member,
    luminus_rules::terms::ConstructorNumber,
);
