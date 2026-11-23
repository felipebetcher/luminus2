//! An operand and its call, and `.Name` (`language/syntax.md`, Calls and
//! Constructors).
//!
//! - **A call** `f(a, b)` is the application of a hole for its callee to
//!   a hole for each entry, in the order written; `Self(a)` applies the
//!   former itself.
//! - **`.Name(a, b)`** and **`.Name`** are read against the type expected:
//!   its head, read with `Final`, is a `type`, and `Name` one of its
//!   constructors, applied to a hole for each parameter of the `type`,
//!   which unification decides, then to the entries.
//!
//! Time: O(the entries), a hole for each, and a lookup of the
//! constructor by its name among those of its `type`.

use luminus_checker::{Value, Wrong, type_former};
use luminus_rules::{Acting, Array, Feature, Refusal, Rules, Within, indices, waits};
use luminus_syntax::{Expression, Node, NodeKind, Postfix, Token};
use luminus_terms::{Declaration, Read as _, Target, Term};

use crate::forms::{At, at, expected, left_out, node_kinds, part, written};
use crate::holes::{Elaborate, Reading, TypeOfHole};
use crate::{Elaborating, Laying};

pub struct Calls;
impl Feature for Calls {}

node_kinds!(Calls: OperandForm, ConstructorForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Calls, R>,
) -> Within<'w, Elaborating<'b>, Calls, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<OperandForm, _, _, _>(operand)
        .perform_for::<ConstructorForm, _, _, _>(constructor)
}

#[waits]
pub(crate) fn operand<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = operand_written(at, acting, world).await?;
    written(at, term, acting, world).await
}

/// The call an operand writes.
#[waits]
fn operand_written<'w, 'b>(
    at: At<'b>,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let written = world.world.growing();
    let Expression::Operand { primary, postfixes } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let call = {
        let postfixes: Vec<Node> = postfixes.collect();
        let [call] = postfixes[..] else {
            return Err(at.fault(world, Wrong::Unwritten("an operand of several postfixes")));
        };
        call
    };
    let Postfix::Call(entries) = at.statement.postfix(call) else {
        return Err(at.fault(world, Wrong::Unwritten("a postfix other than a call")));
    };
    let mut values = Array::new();
    for entry in entries {
        let entry = at.statement.entry(entry);
        if entry.name.is_some() || entry.public {
            return Err(at.fault(world, Wrong::Unwritten("an entry by name")));
        }
        values = values.with(entry.value, world);
    }
    let (callee, mut arguments) = match at.statement.kind(primary) {
        NodeKind::Constructor => {
            let Expression::Constructor { name } = at.statement.expression(primary) else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let expected = expected(at, world).await?;
            let (callee, parameters) = constructor_of(at, (name, expected), world).await?;
            let mut arguments = Array::new();
            for index in indices(0..parameters as usize) {
                let left = left_out(
                    (at, acting),
                    (at.node, index as u32),
                    (at.scope, at.locals),
                    world,
                )
                .await?;
                arguments = arguments.with(left, world);
            }
            (callee, arguments)
        }
        // A `Self` that is called is its former, applied to what the call
        // writes.
        NodeKind::SelfType => {
            let former = world
                .syntax
                .frame
                .named(at.index)
                .ok_or_else(|| at.fault(world, Wrong::Malformed))?;
            (written.mention_at(Target::Own(former), None), Array::new())
        }
        _ => {
            let (_, callee) = part(
                (at, acting),
                (primary, Reading::Value),
                (at.scope, at.locals, TypeOfHole::Made),
                world,
            )
            .await?;
            (callee, Array::new())
        }
    };
    for index in indices(0..values.len()) {
        let node = values.read(world)[index];
        let (_, argument) = part(
            (at, acting),
            (node, Reading::Value),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        arguments = arguments.with(argument, world);
    }
    Ok(written.application(callee, arguments.read(world)))
}

#[waits]
pub(crate) fn constructor<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = constructor_written(at, acting, world).await?;
    written(at, term, acting, world).await
}

/// The constructor `.Name` writes, applied to a hole for each parameter
/// of its `type`.
#[waits]
fn constructor_written<'w, 'b>(
    at: At<'b>,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let written = world.world.growing();
    let Expression::Constructor { name } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let expected = expected(at, world).await?;
    let (callee, parameters) = constructor_of(at, (name, expected), world).await?;
    if parameters == 0 {
        return Ok(callee);
    }
    let mut arguments = Array::new();
    for index in indices(0..parameters as usize) {
        let left = left_out(
            (at, acting),
            (at.node, index as u32),
            (at.scope, at.locals),
            world,
        )
        .await?;
        arguments = arguments.with(left, world);
    }
    Ok(written.application(callee, arguments.read(world)))
}

/// The constructor named `name` of the `type` at the head of `expected`,
/// read with `Final`: its mention, and how many parameters its `type`
/// has.
#[waits]
fn constructor_of<'w, 'b>(
    at: At<'b>,
    (name, expected): (Token, Option<Value>),
    world: &'w Elaborating<'b>,
) -> Result<(Term, u32), Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let Some(expected) = expected else {
        return Err(at.fault(
            world,
            Wrong::Unwritten("a constructor with no type expected"),
        ));
    };
    let asked = checker.asked_at(at.scope, written.sort_at(None, None));
    let Some(former) = type_former(asked, expected, checker).await? else {
        return Err(at.fault(world, Wrong::Unwritten("a constructor of what is no type")));
    };
    let text = at.statement.token_text(name);
    match checker.imported_block(former.source) {
        None => {
            let frame = world.syntax.frame;
            let Laying::Former { parameters, .. } = frame.members[former.member.index()].kind
            else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let member = frame.constructor(former.member, text).ok_or_else(|| {
                at.fault(world, Wrong::Unwritten("a constructor its type has not"))
            })?;
            Ok((written.mention_at(Target::Own(member), None), parameters))
        }
        Some(block) => {
            let Some(Declaration::Former { parameters, .. }) = block.declaration(former.member)
            else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let constructor = world
                .syntax
                .names
                .constructors(block, former.member)
                .iter()
                .find(|constructor| constructor.name.as_deref() == Some(text))
                .ok_or_else(|| {
                    at.fault(world, Wrong::Unwritten("a constructor its type has not"))
                })?;
            let target = written.import(block, constructor.member);
            Ok((
                written.mention(target, crate::forms::mentions::written_at(at)),
                parameters,
            ))
        }
    }
}
