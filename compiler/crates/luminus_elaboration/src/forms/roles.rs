//! A form chosen by the role of the head of a type
//! (`scratchpad/kernel-on-machine/design.md`, step 8.4, the second
//! mechanism). The form makes the holes of its parts, then reads the head
//! of the type it is written at with `Final`, through the checker's one
//! reading of what that head plays (`played_at`), and writes the member
//! of the library that plays the role there (`language/library.md`,
//! Roles), applied to its parts by the loop that writes a call's entries
//! (`role_applied`). A binder of that member the form does not give is
//! left out, found by unification from the type expected. An operator and
//! a comparison read the head the same way, then the table of instances
//! (`operators.rs`).
//!
//! - **A number** (`language/values.md`, Literals): at the `Natural` and
//!   at an integer type of a closed sign and width that holds it, one node
//!   that states its type as the mention of its type hole, which its
//!   member's attempt reads through at the value the hole is settled at;
//!   at the `Integer`, the constructor of its sign over a number of the
//!   `Natural`; at an integer type of a sign or a width not closed, or one
//!   that does not hold it, `convert(x = n).to`, its fit two holes left
//!   out that decided holes give, and `absurd()` where no word holds it;
//!   at a `Part` or a `Rational`, the fraction of it over `1`, LUS2039 for
//!   a part not above zero; at a float, the float of it.
//! - **A float**: `from_bits(bits).x` at a closed precision,
//!   `float_literal(single, double)` at a key.
//! - **A list** at the `List`: one node over a hole for each value.
//!   **`[e; n]`** there: `replicate(count = n, item = e)`. At an `Array`
//!   each is written by where it stands, which no form reads yet: counted
//!   apart.
//! - **Where nothing tells the type**, a number takes the `Natural`, or
//!   the `Integer` below zero, in an action of the last stage
//!   (`DefaultTerm`), which requires it in a trial: where anything else
//!   told the type, the requirement is entailed or the trial is given up.
//!
//! Time: O(the digits of a number), O(the values) of a list; each read of
//! a head one weak head.

use luminus_checker::{NumberType, Played, Scope, Wrong, fits_word, played_at, value_at};
use luminus_elaborator::Role;
use luminus_rules::{
    Acting, Action, Array, Choice, ContentOrder, Datum, Feature, Refusal, Rules, Stage, Within,
    indices, post, require, waits,
};
use luminus_structures::Handle;
use luminus_syntax::Expression;
use luminus_terms::{Target, Term};

use crate::Elaborating;
use crate::forms::entries::{DEFAULT, Named, applied_to, called};
use crate::forms::mentions::written_at;
use crate::forms::{At, at, node_kinds, part, written};
use crate::holes::{Elaborate, Reading, TypeOfHole};

pub struct Roles;
impl Feature for Roles {}

node_kinds!(Roles: NumberForm, FloatForm, ListForm, RepeatedForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Roles, R>,
) -> Within<'w, Elaborating<'b>, Roles, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<NumberForm, _, _, _>(number)
        .perform_for::<FloatForm, _, _, _>(float)
        .perform_for::<ListForm, _, _, _>(list)
        .perform_for::<RepeatedForm, _, _, _>(repeated)
        .choose(term_required)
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
    let fits = match number_type {
        NumberType::Fixed { signed, bits } => {
            let (negative, magnitude) =
                luminus_syntax::number_value(at.statement.token_text(token));
            fits_word(signed, bits, negative, &magnitude)
        }
        _ => false,
    };
    let term = match number_type {
        NumberType::Part | NumberType::Rational => {
            fraction_written((at, acting), token, number_type, world).await?
        }
        NumberType::Float { double } => float_written((at, acting), token, double, world).await?,
        NumberType::Fixed { .. } | NumberType::Open if !fits => {
            converted((at, acting), token, world).await?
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
            unreachable!("a number whose fit is decided is written by `converted`")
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
        NumberType::Float { .. } => unreachable!("a float is written by `float_written`"),
        NumberType::Other => return Err(at.fault(world, Wrong::NoNumber)),
    })
}

/// A float, `1.5` or `6.02e23`, at the role of the head of the type
/// expected of it (`language/values.md`, Literals, Floats): at a float,
/// the float of its decimal; anywhere else a type error.
#[waits]
pub(crate) fn float<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Float(token) = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let checker = &world.world;
    let type_ = at.mention(world, type_hole)?;
    let asked = checker.asked_at(at.scope, type_);
    let value = value_at(asked, type_, checker).await?;
    let term = match played_at(asked, value, checker).await? {
        Played::Number(NumberType::Float { double }) => {
            float_written((at, acting), token, double, world).await?
        }
        _ => {
            let wrong = Wrong::Mismatch {
                found: None,
                expected: value,
            };
            return Err(at.fault(world, wrong));
        }
    };
    written(at, term, acting, world).await
}

/// The float nearest the decimal `token`, ties to the even last digit and
/// an infinity past the largest, as Rust reads `f32` and `f64`: at a
/// precision of single or of double (`double`), `from_bits(bits).x` of
/// its bits; at a precision not closed, `float_literal(single, double)`,
/// one literal for each value of the key. The precision is left out:
/// unification reads it off the type expected. A value form, so the
/// checker reads nothing of the decimal.
#[waits]
fn float_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    token: luminus_syntax::Token,
    double: Option<bool>,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let (role, given) = float_parts(at, token, double, world)?;
    let called = role_applied((at, acting), role, given, world).await?;
    Ok(match double {
        Some(_) => world.world.growing().projection(called, 0),
        None => called,
    })
}

/// The role a float is written by at a precision `double`, and its
/// entries: its bits, at the unsigned word of the precision's width.
fn float_parts(
    at: At<'_>,
    token: luminus_syntax::Token,
    double: Option<bool>,
    world: &Elaborating<'_>,
) -> Result<(Role, Named), Refusal> {
    let text: String = at
        .statement
        .token_text(token)
        .chars()
        .filter(|&character| character != '_')
        .collect();
    let (Ok(single), Ok(wide)) = (text.parse::<f32>(), text.parse::<f64>()) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let (single, wide) = (u64::from(single.to_bits()), wide.to_bits());
    let bits = |bits: u64, width: usize| {
        let word = word_type_written(at, (false, width), world)?;
        let magnitude = luminus_structures::natural::from_word(bits);
        Ok::<_, Refusal>(world.world.growing().number(word, false, &magnitude))
    };
    Ok(match double {
        Some(true) => (
            Role::FromBits,
            Array::of([("bits", bits(wide, WIDEST)?)], world),
        ),
        Some(false) => (
            Role::FromBits,
            Array::of([("bits", bits(single, WIDEST - 1)?)], world),
        ),
        None => (
            Role::FloatLiteral,
            Array::of(
                [
                    ("single", bits(single, WIDEST - 1)?),
                    ("double", bits(wide, WIDEST)?),
                ],
                world,
            ),
        ),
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

/// The number `token` at an integer type whose sign or width is not
/// closed, or that it does not fit (`language/values.md`, Literals):
/// `convert(x = n).to`, `n` the number at `u64`, or `i64` below zero. The
/// two holes `convert` owes are its fit, decided as any decided hole; the
/// sign and the width it converts to are left out, read off the type
/// expected by unification. A number no word holds is `absurd()`, of no
/// integer type: its `Empty` is decided only by a contradiction in scope.
#[waits]
fn converted<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    token: luminus_syntax::Token,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Some(number) = at_word(at, token, world)? else {
        return role_applied((at, acting), Role::Absurd, Array::new(), world).await;
    };
    let given = Array::of([("x", number)], world);
    let converted = role_applied((at, acting), Role::Convert, given, world).await?;
    Ok(world.world.growing().projection(converted, 0))
}

/// The number `token` at `u64`, or at `i64` below zero; none where no
/// word holds it.
fn at_word(
    at: At<'_>,
    token: luminus_syntax::Token,
    world: &Elaborating<'_>,
) -> Result<Option<Term>, Refusal> {
    let (negative, magnitude) = luminus_syntax::number_value(at.statement.token_text(token));
    if !fits_word(negative, 64, negative, &magnitude) {
        return Ok(None);
    }
    let word = word_type_written(at, (negative, WIDEST), world)?;
    Ok(Some(
        world.world.growing().number(word, negative, &magnitude),
    ))
}

/// The number of the constructor of `Width` of 64 bits, the widest word.
const WIDEST: usize = 3;

/// `FixedInteger(sign, width)`, written where the node of `at` stands:
/// the sign `.Signed` where `signed` and `.Unsigned` else, and the
/// constructor number `width` of `Width`.
pub(crate) fn word_type_written(
    at: At<'_>,
    (signed, width): (bool, usize),
    world: &Elaborating<'_>,
) -> Result<Term, Refusal> {
    let missing = |role| at.fault(world, Wrong::Unwritten(missing_role(role)));
    let played = |role| {
        let (block, member) = world
            .syntax
            .names
            .role_played(world.syntax.program, role)
            .ok_or_else(|| missing(role))?;
        Ok::<_, Refusal>(world.world.imported_global(block, member))
    };
    let former =
        role_written(at, Role::FixedInteger, world).ok_or_else(|| missing(Role::FixedInteger))?;
    let sign = constructor_written(at, played(Role::Sign)?, usize::from(signed), world)
        .ok_or_else(|| missing(Role::Sign))?;
    let width = constructor_written(at, played(Role::Width)?, width, world)
        .ok_or_else(|| missing(Role::Width))?;
    Ok(world.world.growing().application(former, &[sign, width]))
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
    let mut given: Named = Array::new();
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
    given: Named,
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
pub(crate) fn constructor_written(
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct DefaultTerm(pub(crate) Handle<TermDefault>);

/// What a `DefaultTerm` carries, terms of the store that grows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct TermDefault {
    #[store]
    terms: luminus_checker::GrownTerms,
    pub(crate) scope: Scope,
    pub(crate) term: Term,
    pub(crate) default: Term,
}

impl Action for DefaultTerm {
    type Owner = Roles;
}

impl<'b> Choice<Elaborating<'b>> for DefaultTerm {
    const STAGE: Stage = DEFAULT;
}

impl Elaborating<'_> {
    /// That `term`, written at `scope`, is `default` where nothing else
    /// decides it.
    pub(crate) fn defaulted_term(&self, scope: Scope, term: Term, default: Term) -> DefaultTerm {
        DefaultTerm(self.term_defaults.intern(TermDefault {
            terms: luminus_checker::GrownTerms,
            scope,
            term,
            default,
        }))
    }
}

/// That the term of `action` is its default: in the trial the engine
/// opens, given up where the term was decided otherwise.
#[waits]
pub(crate) fn term_required<'w, 'b>(
    action: DefaultTerm,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let TermDefault {
        scope,
        term,
        default,
        ..
    } = *world.term_defaults.get(action.0);
    let asked = checker.asked_at(scope, term);
    let value = value_at(asked, term, checker).await?;
    let default = value_at(checker.asked_at(scope, default), default, checker).await?;
    let same = (
        asked.context(),
        value,
        default,
        luminus_checker::Comparison::Same,
    );
    require(checker.converts(asked, same), ()).await;
    Ok(())
}
