//! An operand and its call, and `.Name` (`language/syntax.md`, Calls and
//! Constructors).
//!
//! - **A call** `f(a, b)` is a hole for its callee, or the former a
//!   called `Self` names, applied over the binders of its type, which the
//!   entries fill (`entries.rs`).
//! - **`.Name(a, b)`** and **`.Name`** are read against the type expected:
//!   its head, read with `Final`, is a `type`, and `Name` one of its
//!   constructors, applied over its binders: the parameters of its `type`
//!   left out, which unification decides, then its fields, which the
//!   entries fill.
//!
//! Time: O(the entries and the binders), a hole for each binder, and a
//! lookup of the constructor by its name among those of its `type`.

use luminus_checker::{EntriesWrong, Global, Value, Wrong, type_former};
use luminus_rules::{Acting, Array, Feature, Refusal, Rules, Within, waits};
use luminus_syntax::{Expression, Node, NodeKind, Postfix, Token};
use luminus_terms::{Declaration, Member, Read as _, Target, Term};

use crate::forms::entries::{One, applied, built, called, callee_of_kind};
use crate::forms::mentions::Named;
use crate::forms::{At, at, expected, node_kinds, part, written};
use crate::holes::{Elaborate, Reading, TypeOfHole};
use crate::{Elaborating, Laying, Syntax};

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

/// The call an operand writes: its callee, a hole for the callee written
/// or the constructor its name gives, applied over its binders
/// (`entries.rs`).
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
    let entries = Array::of(entries, world);
    if entries
        .read(world)
        .iter()
        .any(|&entry| at.statement.entry(entry).public)
    {
        return Err(at.fault(world, Wrong::Unwritten("a public entry")));
    }
    match at.statement.kind(primary) {
        NodeKind::Constructor => {
            let Expression::Constructor { name } = at.statement.expression(primary) else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            constructed((at, acting), (name, entries), world).await
        }
        kind => {
            let callee = match kind {
                // A `Self` that is called is its former.
                NodeKind::SelfType => {
                    let former = world
                        .syntax
                        .frame
                        .named(at.index)
                        .ok_or_else(|| at.fault(world, Wrong::Malformed))?;
                    written.mention_at(Target::Own(former), None)
                }
                _ => {
                    if entries.len() == 2 && of_an_operation(at, primary, world) {
                        let wrong = Wrong::Unwritten("a function of an operation");
                        return Err(at.fault(world, wrong));
                    }
                    part(
                        (at, acting),
                        (primary, Reading::Value),
                        (at.scope, at.locals, TypeOfHole::Made),
                        world,
                    )
                    .await?
                    .1
                }
            };
            let called = called(at, callee, world).await?;
            let Some(type_) = called.type_ else {
                return Err(at.fault(world, Wrong::Entries(EntriesWrong::NotAFunction)));
            };
            let checker = &world.world;
            let asked = checker.asked_at(at.scope, written.sort_at(None, None));
            let kind = luminus_checker::kind_of(asked, type_.kind, checker).await?;
            let callee = callee_of_kind(kind);
            applied(
                (at, acting),
                (called, entries, 0),
                (callee, One::ByPlace),
                world,
            )
            .await
        }
    }
}

/// Whether `primary`, the callee of a call of the node of `at`, names the
/// function of an operation, which a call of it whose entries are its two
/// operands is read as (`luminus_elaborator`, `operators.rs`): a form
/// chosen by the type of its operands, the next mechanism's.
fn of_an_operation<'b>(at: At<'b>, primary: Node, world: &Elaborating<'b>) -> bool {
    let Expression::Name(name) = at.statement.expression(primary) else {
        return false;
    };
    match world.named(at, at.statement.token_text(name)) {
        Ok(Named::Imported(block, member)) => {
            let Syntax { names, program, .. } = world.syntax;
            names
                .played(program, block, member)
                .is_some_and(luminus_elaborator::of_an_operation)
        }
        _ => false,
    }
}

/// The constructor named `name` of the type expected of the node of `at`,
/// applied over its binders: its `type`'s parameters left out, then its
/// fields, which `entries` fill.
#[waits]
fn constructed<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (name, entries): (Token, Array<Node>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let expected = expected(at, world).await?;
    let (callee, parameters) = constructor_of(at, (name, expected), world).await?;
    let called = called(at, callee, world).await?;
    let callee = built(at, (called, entries), world).await?;
    applied(
        (at, acting),
        (called, entries, parameters),
        (callee, One::Field),
        world,
    )
    .await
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

/// The constructor `.Name` writes, with every entry left out.
#[waits]
fn constructor_written<'w, 'b>(
    at: At<'b>,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Expression::Constructor { name } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    constructed((at, acting), (name, Array::new()), world).await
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
    let (mention, parameters, _) = constructor_in(at, (former, Some(name)), world)?;
    Ok((mention, parameters))
}

/// The constructor named `name` of the `type` `former`, or the one with no
/// name where `name` is none, written at the node of `at`: its mention,
/// how many parameters its `type` has, and the constructor.
pub(crate) fn constructor_in<'b>(
    at: At<'b>,
    (former, name): (Global, Option<Token>),
    world: &Elaborating<'b>,
) -> Result<(Term, u32, Member), Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let text = name.map(|name| at.statement.token_text(name));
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
            Ok((
                written.mention_at(Target::Own(member), None),
                parameters,
                member,
            ))
        }
        Some(block) => {
            let Some(Declaration::Former { parameters, .. }) = block.declaration(former.member)
            else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let Syntax { names, program, .. } = world.syntax;
            let constructor = names
                .constructors_of(program, block, former.member)
                .iter()
                .find(|constructor| constructor.name.as_deref() == text)
                .ok_or_else(|| {
                    at.fault(world, Wrong::Unwritten("a constructor its type has not"))
                })?;
            if !names.may_write(program, block, constructor) {
                return Err(at.fault(world, Wrong::NotExported));
            }
            let target = Target::Imported(written.import(block, constructor.member));
            Ok((
                written.mention(target, crate::forms::mentions::written_at(at)),
                parameters,
                constructor.member,
            ))
        }
    }
}
