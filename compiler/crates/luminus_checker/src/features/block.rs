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
//! instance binder grows around a cycle (`termination/instances.rs`), and
//! that each member stated a name the rules know has its shape
//! (`known.rs`).
//!
//! Last, the block reads whole what its rules told of its levels
//! (`table.rs`, `LevelsTold`): the engine answers once nothing in the
//! block's try can move and no choice is left in it, so every tell of the
//! block is in what it reads, and none can come after. The table found
//! from it, or the fault that refuses it, is the block's answer.

use luminus_rules::Root;
use luminus_rules::waits;
use luminus_rules::{
    Array, Feature, Order, Question, Refusal, Value, ValueId, ask, final_value, indices, owned,
    rule,
};
use luminus_structures::Handle;
use luminus_terms::{Declaration, Member, Read};

use crate::World;
use crate::compile_time::value_form;
use crate::evaluate::Reader;
use crate::features::answers::{Hold, Parts, Stands, hold_of, place};
use crate::features::declarations::Shape;
use crate::features::known::StatedKnown;
use crate::features::levels::FieldsFit;
use crate::features::properties::positivity::Constructed;
use crate::features::properties::stated::Stated;
use crate::features::{Here, actions, computed, sort_level, termination};
use crate::table::{self, LevelsTold, Table, ToldSet};
use crate::values::{Environment, Instance, Refinements, Source};
use crate::waiting::{Budget, driven};
use crate::world::{Asked, Clock, Context, Standing, Wrong};

pub struct Blocks;
impl Feature for Blocks {}

/// The block in work, with the order its try takes its steps in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AdmitBlock(pub(crate) Order);

impl Value for AdmitBlock {
    fn id(self) -> ValueId {
        (self.0 == Order::Source).id()
    }
    fn of(id: ValueId) -> AdmitBlock {
        AdmitBlock(if bool::of(id) {
            Order::Source
        } else {
            Order::Any
        })
    }
}

impl Question for AdmitBlock {
    type Answer = Settled;
    type Owner = Blocks;
    const BLOCK: bool = true;
    fn order(self) -> Order {
        self.0
    }
    fn join(self, first: Settled, second: Settled) -> Option<Settled> {
        (first == second).then_some(first)
    }
}

/// The table of the levels of a block that stands (`table.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Settled(pub(crate) Handle<Table>);

impl Value for Settled {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Settled {
        Settled(Handle::of(id))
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
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> Declare {
        Declare(member(id))
    }
}

impl Value for Define {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> Define {
        Define(member(id))
    }
}

fn member(id: ValueId) -> Member {
    Member::of_index(u64::of(id) as usize)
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

/// The block in its try, the space where its own facts are told.
#[rule]
pub(crate) fn admit_block<'w, 'b>(_: AdmitBlock, world: &'w World<'b>) -> Result<Settled, Refusal> {
    if let Err(wrong) = world.rules {
        return Err(world.block_fault(None, wrong));
    }
    let count = world.block.members().count();
    for index in indices(0..count) {
        ask(Declare(Member::of_index(index))).await?;
    }
    for index in indices(0..count) {
        ask(Define(Member::of_index(index))).await?;
    }
    // No instance binder grows around a cycle (`termination/instances.rs`).
    let mut bodies = Array::new();
    for index in indices(0..count) {
        let member = Member::of_index(index);
        if let Some(body) = body_asked(member, world).await? {
            let typed = ask(world.check(body)).await?;
            bodies = bodies.with((member, body.term, typed), world);
        }
    }
    termination::instances::grows(world, bodies.read(world))?;
    // Each copy the block reaches stands (`copies.rs`).
    for index in indices(0..count) {
        if let Some(copy) = world.own_copy(Member::of_index(index)) {
            ask(copy).await?;
        }
    }
    for index in indices(0..count) {
        let member = Member::of_index(index);
        if world.block.known(member).is_some() {
            ask(StatedKnown(member)).await?;
        }
    }
    let told: ToldSet = final_value(owned(world.admitting(), LevelsTold)).await;
    match table::settle(world, told) {
        Ok(table) => Ok(Settled(world.tables.push(table))),
        Err((Some(at), wrong)) => Err(world.blamed(at, wrong)),
        Err((None, wrong)) => Err(world.block_fault(None, wrong)),
    }
}

/// The question of a member's term, at the clock.
fn asked(member: Member, term: luminus_terms::Term, clock: Clock) -> Asked {
    Asked {
        term,
        source: Source::Work,
        context: Context::EMPTY,
        expected: None,
        member,
        clock,
        standing: Standing::Erased,
    }
}

#[rule]
pub(crate) fn declare<'w, 'b>(question: Declare, world: &'w World<'b>) -> Result<(), Refusal> {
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
fn body_asked<'w, 'b>(member: Member, world: &'w World<'b>) -> Result<Option<Asked>, Refusal> {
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
        region: (),
        clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(reader.in_run(region).evaluate(
            Source::Work,
            Instance::OWN,
            Environment::EMPTY,
            type_,
        ))
    };
    let (_, type_value) = driven(None, Budget::new(), step, world).await?;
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
pub(crate) fn define<'w, 'b>(question: Define, world: &'w World<'b>) -> Result<(), Refusal> {
    let member = question.0;
    let Some(body_asked) = body_asked(member, world).await? else {
        return Ok(());
    };
    let body_typed = ask(world.check(body_asked)).await?;
    // The value the checker computes is a value form (`constants.rs`).
    if body_asked.standing == Standing::Erased {
        let here = Here::new(world, body_asked);
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(body_form(here.in_run(region), body_asked))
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

/// That the value of the body `body_asked` asks is of the form its type
/// allows.
#[waits]
fn body_form<'w, 'b>(here: Here<'w, 'b>, body_asked: Asked) -> Result<(), Wrong> {
    let value = here.evaluate(Context::EMPTY, body_asked.term).await?;
    value_form(here.reader(), value, body_asked.expected).await
}
