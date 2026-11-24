//! A form chosen by the role of the head of a type
//! (`scratchpad/kernel-on-machine/design.md`, step 8.4, the second
//! mechanism): the form reads the head of the type it is written at with
//! `Final`, through the checker's reading of what that head is to it
//! (`played_at`), and writes the member of the library that plays the
//! role there (`language/library.md`, Roles). An operator and a comparison
//! read it the same way, then the table of instances (`operators.rs`).
//!
//! - **A number** (`language/values.md`, Literals) is read at the type
//!   expected of it: at the `Natural` and at an integer type of a closed
//!   sign and width that holds it, one node that states its type as the
//!   mention of its type hole, which its member's attempt reads through
//!   at the value the hole is settled at; at the `Integer`, the
//!   constructor of its sign over a number of the `Natural`.
//! - **Where nothing tells the type**, a number takes the `Natural`, or
//!   the `Integer` below zero, in an action of the last stage
//!   (`DefaultTerm`), which requires it in a trial: where anything else
//!   told the type, the requirement is entailed or the trial is given up.
//!
//! Not in it, each counted apart with what it needs: a number whose fit
//! is decided (an integer type of a sign or a width not closed, or one
//! that does not hold it) and a part or a rational, which decided holes
//! give; a float, which reads its precision.
//!
//! Time: O(the digits of a number); each read of a head one weak head.

use luminus_checker::{NumberType, Played, Scope, Wrong, fits_word, played_at, value_at};
use luminus_elaborator::Role;
use luminus_rules::{
    Acting, Action, Array, Feature, Refusal, Rules, Value, ValueId, Within, attempt, indices, post,
    require, waits,
};
use luminus_structures::Handle;
use luminus_syntax::Expression;
use luminus_terms::{Target, Term};

use crate::Elaborating;
use crate::forms::entries::{DEFAULT, applied_to, called};
use crate::forms::mentions::written_at;
use crate::forms::{At, at, node_kinds, part, written};
use crate::holes::{Elaborate, Reading, TypeOfHole};

pub struct Roles;
impl Feature for Roles {}

node_kinds!(Roles: NumberForm, ListForm, RepeatedForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Roles, R>,
) -> Within<'w, Elaborating<'b>, Roles, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<NumberForm, _, _, _>(number)
        .perform_for::<ListForm, _, _, _>(list)
        .perform_for::<RepeatedForm, _, _, _>(repeated)
        .perform(defaulted_term)
}

/// A number, at the role of the head of the type expected of it.
#[waits]
pub(crate) fn number<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Number(token) = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let negative = at.statement.token_text(token).starts_with('-');
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let type_ = at.mention(world, type_hole)?;
    let default = if negative {
        Role::Integer
    } else {
        Role::Natural
    };
    if let Some(default) = role_written(at, default, world) {
        post(world.defaulted_term(at.scope, type_, default)).await;
    }
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, type_);
    let value = value_at(asked, type_, checker).await?;
    let number_type = match played_at(asked, value, checker).await? {
        Played::Number(number_type) => number_type,
        _ => NumberType::Other,
    };
    let term = match number_type {
        NumberType::Part | NumberType::Rational => {
            fraction_written((at, acting), token, number_type, world).await?
        }
        _ => number_written(at, (token, type_), number_type, world)?,
    };
    written(at, term, acting, world).await
}

/// The term of the number `token` at `type_`, a type that is
/// `number_type` to it.
fn number_written(
    at: At<'_>,
    (token, type_): (luminus_syntax::Token, Term),
    number_type: NumberType,
    world: &Elaborating<'_>,
) -> Result<Term, Refusal> {
    let writer = world.world.growing();
    let (negative, magnitude) = luminus_syntax::number_value(at.statement.token_text(token));
    Ok(match number_type {
        NumberType::Natural(_) => writer.number(type_, negative, &magnitude),
        NumberType::Fixed { signed, bits } if fits_word(signed, bits, negative, &magnitude) => {
            writer.number(type_, negative, &magnitude)
        }
        NumberType::Fixed { .. } | NumberType::Open => {
            return Err(at.fault(world, Wrong::Unwritten("a number whose fit is decided")));
        }
        NumberType::Integer { integer, natural } => {
            // `-(p + 1)` is `.Negative(p)`; any other is `.NonNegative`.
            let (constructor, field) = match negative {
                true => match luminus_structures::natural::difference(&magnitude, &[1]) {
                    Some(predecessor) => (1, predecessor),
                    None => return Err(at.fault(world, Wrong::Malformed)),
                },
                false => (0, magnitude),
            };
            let Some(constructor) = constructor_written(at, integer, constructor, world) else {
                return Err(at.fault(world, Wrong::Unwritten("a number of the block's Integer")));
            };
            let field = writer.number(
                crate::table::mention_written(at, natural, world),
                false,
                &field,
            );
            writer.application(constructor, &[field])
        }
        NumberType::Part | NumberType::Rational => {
            unreachable!("a fraction is written by `fraction_written`")
        }
        NumberType::Float => {
            return Err(at.fault(world, Wrong::Unwritten("a number at a float")));
        }
        NumberType::Other => return Err(at.fault(world, Wrong::NoNumber)),
    })
}

/// The number `token` where a `Part` or a `Rational` is expected
/// (`language/values.md`, Parts and rationals): the fraction of the
/// number over `1`, `part_fraction` of two numbers of the `Natural` or
/// `rational_fraction` of a number of the `Integer` over one of the
/// `Natural`, which computes its one spelling. A part not above zero is
/// LUS2039.
#[waits]
fn fraction_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    token: luminus_syntax::Token,
    number_type: NumberType,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let (role, top, bottom) = fraction_parts(at, token, number_type, world)?;
    let given = Array::of([("top", top), ("bottom", bottom)], world);
    role_applied((at, acting), role, given, world).await
}

/// The role of the fraction `token` is at `number_type`, and the terms
/// of its top and its bottom.
fn fraction_parts(
    at: At<'_>,
    token: luminus_syntax::Token,
    number_type: NumberType,
    world: &Elaborating<'_>,
) -> Result<(Role, Term, Term), Refusal> {
    let writer = world.world.growing();
    let (negative, magnitude) = luminus_syntax::number_value(at.statement.token_text(token));
    let natural = natural_mention(at, world)?;
    let bottom = writer.number(natural, false, &[1]);
    match number_type {
        NumberType::Part if negative || magnitude.is_empty() => {
            Err(at.fault(world, Wrong::PartNotAboveZero))
        }
        NumberType::Part => Ok((
            Role::PartFraction,
            writer.number(natural, false, &magnitude),
            bottom,
        )),
        _ => {
            let played = |role| {
                let missing = at.fault(world, Wrong::Unwritten(missing_role(role)));
                let (block, member) = world
                    .syntax
                    .names
                    .role_played(world.syntax.program, role)
                    .ok_or(missing)?;
                Ok(world.world.imported_global(block, member))
            };
            let integer = NumberType::Integer {
                integer: played(Role::Integer)?,
                natural: played(Role::Natural)?,
            };
            let top = number_written(at, (token, natural), integer, world)?;
            Ok((Role::RationalFraction, top, bottom))
        }
    }
}

/// The mention of the `Natural`, written where the node of `at` stands.
fn natural_mention(at: At<'_>, world: &Elaborating<'_>) -> Result<Term, Refusal> {
    role_written(at, Role::Natural, world)
        .ok_or_else(|| at.fault(world, Wrong::Unwritten(missing_role(Role::Natural))))
}

/// A list, `[a, b]`, at the role of the head of the type expected of it:
/// at the `List`, one node of that type over a hole for each value, which
/// the checker checks at the type of the values. Each value's hole is made
/// before the head is read, with a type hole of its own the checker's
/// question of it tells.
#[waits]
pub(crate) fn list<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::List { items: nodes } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let nodes = Array::of(nodes, world);
    let mut items: Array<Term> = Array::new();
    for index in indices(0..nodes.len()) {
        let node = nodes.read(world)[index];
        let (_, item) = part(
            (at, acting),
            (node, Reading::Value),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        items = items.with(item, world);
    }
    let checker = &world.world;
    let type_ = at.mention(world, type_hole)?;
    let asked = checker.asked_at(at.scope, type_);
    let value = value_at(asked, type_, checker).await?;
    let term = match played_at(asked, value, checker).await? {
        Played::Array => {
            return Err(at.fault(world, Wrong::Unwritten("a list where an array is expected")));
        }
        // Anywhere else the list of that type, which the checker refuses
        // where the type is no `List`.
        _ => checker.growing().list(type_, items.read(world)),
    };
    written(at, term, acting, world).await
}

/// `[e; n]` at the role of the head of the type expected of it: at the
/// `List`, `replicate(count = n, item = e)`. Its parts' holes are made
/// before the head is read.
#[waits]
pub(crate) fn repeated<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Array { item, count } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let mut given: Array<(&'static str, Term)> = Array::new();
    for (name, node) in [("count", count), ("item", item)] {
        let (_, mention) = part(
            (at, acting),
            (node, Reading::Value),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        given = given.with((name, mention), world);
    }
    let checker = &world.world;
    let type_ = at.mention(world, type_hole)?;
    let asked = checker.asked_at(at.scope, type_);
    let value = value_at(asked, type_, checker).await?;
    let term = match played_at(asked, value, checker).await? {
        Played::Array => {
            let wrong = Wrong::Unwritten("a value repeated where an array is expected");
            return Err(at.fault(world, wrong));
        }
        // Anywhere else the list, which the checker refuses where the
        // type is no `List`.
        _ => role_applied((at, acting), Role::Replicate, given, world).await?,
    };
    written(at, term, acting, world).await
}

/// The mention, written where the node of `at` stands, of the member that
/// plays `role` for the file; none where none does.
pub(crate) fn role_written(at: At<'_>, role: Role, world: &Elaborating<'_>) -> Option<Term> {
    let (block, member) = world.syntax.names.role_played(world.syntax.program, role)?;
    let written = world.world.growing();
    Some(written.mention(
        Target::Imported(written.import(block, member)),
        written_at(at),
    ))
}

/// The member that plays `role` for the file, applied to `given`, for the
/// node of `at`.
#[waits]
pub(crate) fn role_applied<'w, 'b>(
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

/// What a form that reads a role no declaration of the run plays for the
/// file is counted as.
pub(crate) fn missing_role(role: Role) -> &'static str {
    match role {
        Role::Equal => "a comparison where no Equal is played",
        Role::Same => "a comparison where no Same is played",
        Role::Not => "a comparison where no Not is played",
        _ => "a form whose role is not played",
    }
}

/// The mention of the constructor `number` of `former`, a `type` of
/// another block, written where the node of `at` stands; none for a `type`
/// of the block in work.
fn constructor_written(
    at: At<'_>,
    former: luminus_checker::Global,
    number: usize,
    world: &Elaborating<'_>,
) -> Option<Term> {
    let block = world.world.imported_block(former.source)?;
    let (names, program) = (world.syntax.names, world.syntax.program);
    let constructor = names
        .constructors_of(program, block, former.member)
        .get(number)
        .filter(|constructor| names.may_write(program, block, constructor))?;
    let written = world.world.growing();
    Some(written.mention(
        Target::Imported(written.import(block, constructor.member)),
        written_at(at),
    ))
}

/// That `term`, at a scope, is `default` where nothing else decides it: an
/// action of the last stage, which requires it in a trial. Interned in the
/// world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DefaultTerm(pub(crate) Handle<(Scope, Term, Term)>);

impl Value for DefaultTerm {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> DefaultTerm {
        DefaultTerm(Handle::of(id))
    }
}

impl Action for DefaultTerm {
    type Owner = Roles;
    fn stage(self) -> luminus_rules::Stage {
        DEFAULT
    }
}

impl Elaborating<'_> {
    /// That `term`, written at `scope`, is `default` where nothing else
    /// decides it.
    pub(crate) fn defaulted_term(&self, scope: Scope, term: Term, default: Term) -> DefaultTerm {
        DefaultTerm(self.term_defaults.intern((scope, term, default)))
    }
}

/// The default, required in a trial: given up where the term was decided
/// otherwise.
#[waits]
pub(crate) fn defaulted_term<'w, 'b>(
    action: DefaultTerm,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let _ = attempt(acting, term_required(action, world)).await;
    Ok(())
}

/// That the term of `action` is its default.
#[waits]
fn term_required<'w, 'b>(action: DefaultTerm, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
    let checker = &world.world;
    let (scope, term, default) = *world.term_defaults.get(action.0);
    let asked = checker.asked_at(scope, term);
    let value = value_at(asked, term, checker).await?;
    let default = value_at(checker.asked_at(scope, default), default, checker).await?;
    let same = (
        asked.context(),
        value,
        default,
        luminus_checker::Comparison::Same,
    );
    require(checker.converts(asked, same), &[], ()).await;
    Ok(())
}
