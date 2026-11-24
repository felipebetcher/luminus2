//! A form chosen by the role of the head of a type
//! (`scratchpad/kernel-on-machine/design.md`, step 8.4, the second
//! mechanism): the form reads the head of the type it is written at with
//! `Final`, through the checker's reading of what that head is to it
//! (`number_type_at`), and writes the member of the library that plays the
//! role there (`language/library.md`, Roles). An operator and a comparison
//! read it the same way, then the table of instances (`operators.rs`).
//!
//! - **A number** (`language/values.md`, Literals) is read at the type
//!   expected of it: at the `Natural` and at an integer type of a closed
//!   sign and width that holds it, one node that states its type as its
//!   type hole was told, every hole that reaches read through, so the
//!   checker asks no question of a hole's solution; at the `Integer`, the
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

use luminus_checker::{NumberType, Scope, Solution, Wrong, fits_word, number_type_at, value_at};
use luminus_elaborator::Role;
use luminus_rules::{
    Acting, Action, FactRef, Feature, Refusal, Rules, Value, ValueId, Within, attempt, final_value,
    post, require, waits,
};
use luminus_structures::Handle;
use luminus_syntax::Expression;
use luminus_terms::{Target, Term};

use crate::Elaborating;
use crate::block::read_through;
use crate::forms::entries::DEFAULT;
use crate::forms::mentions::written_at;
use crate::forms::{At, at, node_kinds, written};
use crate::holes::Elaborate;

pub struct Roles;
impl Feature for Roles {}

node_kinds!(Roles: NumberForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Roles, R>,
) -> Within<'w, Elaborating<'b>, Roles, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<NumberForm, _, _, _>(number)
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
    let number_type = number_type_at(asked, value, checker).await?;
    // The number states its type as the type hole was told, every hole it
    // reaches read through: no question is asked of a hole's solution.
    let Solution::Scoped(told, _) = checker.solution(final_value(FactRef::Made(type_hole)).await)
    else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let depth = world.locals(at.locals).len() as u32;
    let member = checker.scope_member(at.scope);
    let type_ = read_through(member, (depth, told), world).await?;
    let term = number_written(at, (token, type_), number_type, world)?;
    written(at, term, acting, world).await
}

/// The term of the number `token` at `type_`, a type that is
/// `number_type` to it, which mentions no hole.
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
        NumberType::Fraction => {
            return Err(at.fault(world, Wrong::Unwritten("a number at a part or a rational")));
        }
        NumberType::Float => {
            return Err(at.fault(world, Wrong::Unwritten("a number at a float")));
        }
        NumberType::Other => return Err(at.fault(world, Wrong::NoNumber)),
    })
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
