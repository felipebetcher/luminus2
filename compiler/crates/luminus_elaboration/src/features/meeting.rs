//! A value meeting the type expected of it (`language/values.md`,
//! Numbers; `scratchpad/kernel-on-machine/features.md`, The questions):
//! the end of every form with a type of its own, read where a type is
//! expected, posts `Meet` (`features/mod.rs`, `written`), and its rule here
//! writes the node's hole: a word where the `Natural` is expected is read
//! by `natural`, and where the `Integer` is by `integer`; anything else is
//! written as it is. A signed word where the `Natural` is expected is
//! written as it is, and its check says it is LUS2001.
//!
//! Every form ends there, so this is the one place a value meets its type,
//! as Lean's `ensureHasType` is the one place a coercion is inserted
//! (`Lean.Elab.Term`), and Coq's `inh_conv_coerce_to`
//! (`pretyping/coercion.ml`). Both unify first and coerce where the two
//! types are both known and differ; a type still open takes the value's as
//! it is. Here the term's own type is read first, off its head as Lean's
//! `inferType` reads it, and the type expected only where the term is a
//! word: a type not known waits, where unification would have guessed.
//! What tells neither a meeting through an open type nor a type found
//! through the type expected (an argument at a binder whose type only it
//! gives, a call whose result only the type expected gives) is not known
//! by the meeting's stage, the first (`Meeting`): the node is then written
//! as it is, which is unification's guess, and the types then flow as they
//! would have. Lean forces a postponed elaborator so, plainly
//! (`synthesizeSyntheticMVars`, postponement disabled).
//!
//! Time: one run for each node that meets a type; in it, the type of the
//! term read off its head and one weak head of it; where it is a word, one
//! weak head of the type expected, and the view.

use luminus_checker::{NumberType, Played, played_at, played_unopened_at, type_written, value_at};
use luminus_names::Role;
use luminus_rules::{
    Acting, Action, ContentOrder, Datum, DecidedHole, Fallback, Feature, Hole, Refusal, Rules,
    Stage, Until, Within, known_by, waits,
};
use luminus_structures::Handle;
use luminus_terms::Term;

use crate::Elaborating;
use crate::features::{At, at_of, view_written, written_as_it_stands};
use crate::ways::Way;

/// The feature of a value meeting the type expected of it.
pub struct Meetings;
impl Feature for Meetings {}

/// `feature` with the rule of `Meet`.
pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Meetings, R>,
) -> Within<'w, Elaborating<'b>, Meetings, impl Rules<'w, Elaborating<'b>>> {
    feature.perform(meet)
}

/// That the node of a hole, written `term` by its form, meets the type
/// expected of it, which fills its hole. Interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Meet(pub(crate) Handle<Met>);

/// What a `Meet` carries: the node's hole, and what its form wrote, a term
/// of the store that grows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Met {
    #[store]
    terms: luminus_checker::GrownTerms,
    pub(crate) hole: DecidedHole,
    pub(crate) term: Term,
}

impl Action for Meet {
    type Owner = Meetings;
}

impl Elaborating<'_> {
    /// That the node of `hole`, written `term`, meets the type expected of
    /// it.
    pub(crate) fn meet(&self, hole: DecidedHole, term: Term) -> Meet {
        Meet(self.meets.intern(Met {
            terms: luminus_checker::GrownTerms,
            hole,
            term,
        }))
    }

    /// The hole of the node a `Meet` fills.
    pub(crate) fn met_hole(&self, action: Meet) -> Hole {
        self.meets.get(action.0).hole.hole()
    }
}

/// The stage at which a node whose types are not known but through
/// itself is written as its form wrote it (`meet`).
pub struct Meeting;

impl Fallback for Meeting {
    const STAGE: Stage = Way::Meeting.stage();
}

/// The node of `action` written where it meets the type expected of it.
#[waits]
pub(crate) fn meet<'w, 'b>(
    action: Meet,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let Met { hole, term, .. } = *world.meets.get(action.0);
    let Some(at) = at_of(hole.hole(), world).await? else {
        let scope = crate::holes::entry(hole.hole(), world).await.scope;
        return written_as_it_stands(acting, (hole, scope), term, world).await;
    };
    let Some(type_hole) = at.type_ else {
        return written_as_it_stands(acting, (hole, at.scope), term, world).await;
    };
    let meets = known_by(
        acting,
        Until::fallback::<Meeting>(),
        meets(at, (type_hole, term), world),
    )
    .await
    .transpose()?;
    let term = match meets.unwrap_or(Meets::Written) {
        Meets::Written => term,
        Meets::Natural => view_written((at, acting), (term, Role::NaturalOf), world).await?,
        Meets::Integer => view_written((at, acting), (term, Role::IntegerOf), world).await?,
    };
    written_as_it_stands(acting, (hole, at.scope), term, world).await
}

/// How a node meets the type expected of it (`meet`): as it is written,
/// or read by `natural` or `integer`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub enum Meets {
    Written,
    Natural,
    Integer,
}

/// How a node meets the type expected of it, where both are known
/// (`meet`). The term's own type first, read off its head with its parts
/// not checked (they are checked once, by the term's check): a term of no
/// word is written as it is at once, whatever type is expected of it, and
/// so is one whose type is not read so, whose check says what is wrong
/// with it.
#[waits]
fn meets<'w, 'b>(
    at: At<'b>,
    (type_hole, term): (Hole, Term),
    world: &'w Elaborating<'b>,
) -> Result<Meets, Refusal> {
    let checker = &world.world;
    let expected = at.mention(world, type_hole)?;
    let asked = checker.asked_at(at.scope, expected);
    let expected = value_at(asked, expected, checker).await?;
    let wanted = played_unopened_at(asked, expected, checker).await?;
    let own = at.standing(world, checker.asked_at(at.scope, term));
    let Ok(Some(found)) = type_written(own, checker).await else {
        return Ok(Meets::Written);
    };
    let signed = match played_at(own, found, checker).await? {
        Played::Number(NumberType::Fixed { signed, .. }) => Some(signed),
        Played::Number(NumberType::Open) => None,
        _ => return Ok(Meets::Written),
    };
    Ok(match (wanted, signed) {
        (Played::Number(NumberType::Natural(_)), Some(true)) => Meets::Written,
        (Played::Number(NumberType::Natural(_)), _) => Meets::Natural,
        (Played::Number(NumberType::Integer { .. }), _) => Meets::Integer,
        _ => Meets::Written,
    })
}
