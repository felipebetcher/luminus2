//! A block (`language/theory.md`, Universes): each member declared, in
//! the order of the text, then each defined. A member's declared type is
//! a type, read where the members before it are declared, of the shape
//! its declaration asks (`declarations.rs`); its body has
//! that type, read where the clock stands at its definition; what both
//! reach of its cycle ends as the block states (`termination/`); and
//! it is an action as the block states (`actions.rs`).
//!
//! The block awaits its members in that order, so the fault it reports is
//! the first in it, whichever member was checked first; then that no
//! instance binder grows around a cycle (`termination/instances.rs`), that each
//! member stated a name the rules know has its shape (`known.rs`), and
//! that what it states of its levels holds together (`levels.rs`).
//!
//! The members are checked in the block's try, where the facts of its
//! levels are told, by a task of their own (`Walk`): a try makes its
//! choices once its own rule has answered, and the walk may wait on the
//! choices of the levels. What the block comes to, its table or its
//! fault, is a fact of the block (`Outcome`), read once the machine has
//! run, as its verdict is.

use luminus_rules::{
    Fact, Feature, Join, Question, Reason, Refusal, Value, ValueId, ask, attempt, require, rule,
    tells,
};
use luminus_terms::{Declaration, Member, Read};

use crate::World;
use crate::compile_time::value_form;
use crate::evaluate::Reader;
use crate::features::answers::{Hold, Parts, Stands, hold_of, place};
use crate::features::declarations::Shape;
use crate::features::known::StatedKnown;
use crate::features::levels::{FieldsFit, Settle, Settled, Together};
use crate::features::properties::positivity::Constructed;
use crate::features::properties::stated::Stated;
use crate::features::{Here, actions, computed, sort_level, termination};
use crate::values::{Environment, Instance, Refinements, Source};
use crate::waiting::{Budget, Work, settled};
use crate::world::{Asked, Clock, Context, Standing, Wrong};

pub struct Blocks;
impl Feature for Blocks {}

/// The block in work.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AdmitBlock;

impl Value for AdmitBlock {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> AdmitBlock {
        AdmitBlock
    }
}

impl Question for AdmitBlock {
    type Answer = ();
    type Owner = Blocks;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// The block's members checked, each in the order of the text, and the
/// table of its levels.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Members;

impl Value for Members {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> Members {
        Members
    }
}

impl Question for Members {
    type Answer = Settled;
    type Owner = Blocks;
    fn join(self, first: Settled, second: Settled) -> Option<Settled> {
        (first == second).then_some(first)
    }
}

/// Whether a member's declared type is a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Declare(pub Member);

/// Whether a member's body has its declared type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Define(pub Member);

impl Value for Declare {
    fn id(self) -> ValueId {
        ValueId(self.0.index() as u64)
    }
    fn of(id: ValueId) -> Declare {
        Declare(member(id))
    }
}

impl Value for Define {
    fn id(self) -> ValueId {
        ValueId(self.0.index() as u64)
    }
    fn of(id: ValueId) -> Define {
        Define(member(id))
    }
}

fn member(id: ValueId) -> Member {
    Member::of_index(id.0 as usize)
}

impl Question for Declare {
    type Answer = ();
    type Owner = Blocks;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

impl Question for Define {
    type Answer = ();
    type Owner = Blocks;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// The block, in its try, which asks that its members be checked.
#[rule]
pub(crate) fn admit_block<'b>(_: AdmitBlock, world: &World<'b>) -> Result<(), Refusal> {
    attempt(walked(world)).await
}

#[rule]
fn walked<'b>(world: &World<'b>) -> Result<(), Refusal> {
    require(Walk, &[], ()).await;
    Ok(())
}

/// The block's members checked, and what the block comes to told.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Walk;

impl Value for Walk {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> Walk {
        Walk
    }
}

impl Question for Walk {
    type Answer = ();
    type Owner = Blocks;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// What the block comes to: the table of its levels, or why it is
/// refused. Told once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Outcome;

impl Value for Outcome {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> Outcome {
        Outcome
    }
}

/// The table of a block that stands, or the refusal of one that does not.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Came(pub Result<Settled, Refusal>);

impl Value for Came {
    fn id(self) -> ValueId {
        ValueId(match self.0 {
            Ok(settled) => settled.id().0 << 2,
            Err(Refusal::Data(data)) => data.0 << 2 | 1,
            Err(Refusal::Reason(reason)) => (reason as u64) << 2 | 2,
        })
    }
    fn of(id: ValueId) -> Came {
        let word = ValueId(id.0 >> 2);
        Came(match id.0 & 3 {
            0 => Ok(Settled::of(word)),
            1 => Err(Refusal::Data(word)),
            _ => Err(Refusal::Reason(reason(word.0))),
        })
    }
}

/// The engine's reason numbered `number`.
fn reason(number: u64) -> Reason {
    [
        Reason::NoEntry,
        Reason::Conflicted,
        Reason::AlreadyKnown,
        Reason::AsksItself,
        Reason::LaterStage,
        Reason::NotAdmitted,
    ]
    .into_iter()
    .find(|reason| *reason as u64 == number)
    .expect("a reason of the engine")
}

impl Fact for Outcome {
    type Holds = Came;
}

impl<W: ?Sized> Join<W> for Outcome {
    fn join(self, old: Came, new: Came, _: &W) -> Option<Came> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: Came, _: &W) -> bool {
        true
    }
}

#[rule]
pub(crate) fn walk<'b>(_: Walk, world: &World<'b>) -> Result<(), Refusal> {
    // Whether the pairs of the block are one, all at once.
    require(Together, &[], ()).await;
    let came = ask(Members).await;
    tells::<Outcome>()
        .tell(AdmitBlock, Outcome, Came(came))
        .await;
    Ok(())
}

#[rule]
pub(crate) fn members<'b>(_: Members, world: &World<'b>) -> Result<Settled, Refusal> {
    if let Err(wrong) = world.rules {
        return Err(world.block_fault(None, wrong));
    }
    let count = world.block.members().count();
    for index in 0..count {
        ask(Declare(Member::of_index(index))).await?;
    }
    for index in 0..count {
        ask(Define(Member::of_index(index))).await?;
    }
    // No instance binder grows around a cycle (`termination/instances.rs`).
    let mut bodies = Vec::new();
    for index in 0..count {
        let member = Member::of_index(index);
        if let Some(body) = body_asked(member, world).await? {
            let typed = ask(world.check(body)).await?;
            bodies.push((member, body.term, typed));
        }
    }
    termination::instances::grows(world, &bodies)?;
    // Each copy the block reaches stands (`copies.rs`).
    for index in 0..count {
        if let Some(copy) = world.own_copy(Member::of_index(index)) {
            ask(copy).await?;
        }
    }
    for index in 0..count {
        let member = Member::of_index(index);
        if world.block.known(member).is_some() {
            ask(StatedKnown(member)).await?;
        }
    }
    ask(Settle).await
}

/// The question of a member's term, at the clock.
fn asked(member: Member, term: luminus_terms::Term, clock: Clock) -> Asked {
    Asked {
        term,
        context: Context::EMPTY,
        expected: None,
        member,
        clock,
        standing: Standing::Erased,
    }
}

#[rule]
pub(crate) fn declare<'b>(question: Declare, world: &World<'b>) -> Result<(), Refusal> {
    let member = question.0;
    let written = world
        .block
        .written(member)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    let declaration = world
        .block
        .declaration(member)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    let type_ = asked(member, declaration.type_(), clock);
    // A declared type is erased: it stands as a part of no rule.
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(type_)).await?;
        parts.part(answered)
    };
    let type_type = typed.type_(world);
    place(type_, (parts, typed, Stands::Erased), world).await?;
    sort_level(type_, Budget::new(), type_type, world).await?;
    ask(Stated(member)).await?;
    match declaration {
        Declaration::Former { .. } | Declaration::External { .. } => ask(Shape(member)).await?,
        Declaration::Constructor { .. } => {
            ask(Shape(member)).await?;
            ask(FieldsFit(member)).await?;
            ask(Constructed(member)).await?;
        }
        _ => {}
    }
    Ok(())
}

/// The question of the body of `member`, a definition, against its
/// declared type, at the clock of its definition; none for a member that
/// is no definition.
#[rule]
fn body_asked<'b>(member: Member, world: &World<'b>) -> Result<Option<Asked>, Refusal> {
    let written = world
        .block
        .written(member)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    let Some(Declaration::Definition { type_, body }) = world.block.declaration(member) else {
        return Ok(None);
    };
    let clock = Clock {
        declared: world.block.members().count() as u32,
        position: written.defined,
    };
    let reader = Reader {
        world,
        clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let step = move |work: &mut Work<'_>| {
        reader.evaluate(work, Source::Work, Instance::OWN, Environment::EMPTY, type_)
    };
    let (_, type_value) = settled(None, Budget::new(), step, world).await?;
    let type_value = type_value.map_err(|wrong| world.member_fault(member, wrong))?;
    let mut body_asked = asked(member, body, clock);
    body_asked.expected = Some(type_value);
    // The checker computes the value of a definition of a `free` type
    // that is no function: nothing is counted in it (`uses.rs`).
    let computed = !matches!(world.block.form(body), luminus_terms::Form::Function { .. })
        && hold_of(
            body_asked,
            (type_value, Context::EMPTY, None, Standing::Runs),
            world,
        )
        .await?
            == Hold::Free;
    if !computed {
        body_asked.standing = Standing::Runs;
    }
    Ok(Some(body_asked))
}

#[rule]
pub(crate) fn define<'b>(question: Define, world: &World<'b>) -> Result<(), Refusal> {
    let member = question.0;
    let Some(body_asked) = body_asked(member, world).await? else {
        return Ok(());
    };
    let body_typed = ask(world.check(body_asked)).await?;
    // The value the checker computes is a value form (`constants.rs`).
    if body_asked.standing == Standing::Erased {
        let here = Here::new(world, body_asked);
        let step = move |work: &mut Work<'_>| {
            let value = here.evaluate(work, Context::EMPTY, body_asked.term)?;
            value_form(here.reader(), work, value, body_asked.expected)
        };
        computed(body_asked, Budget::new(), step, world).await?;
    }
    let body = body_asked.term;
    let type_ = world
        .block
        .declaration(member)
        .map(Declaration::type_)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    let written = world
        .block
        .written(member)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    // What its declared type reached is its question's answer again.
    let declared = asked(
        member,
        type_,
        Clock {
            declared: member.index() as u32,
            position: written.declared,
        },
    );
    let declared_typed = ask(world.infer(declared)).await?;
    termination::member_ends(world, member, (type_, declared_typed), (body, body_typed))?;
    let type_value = body_asked
        .expected
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    actions::member_acts(body_asked, (member, type_value, body_typed), world).await
}
