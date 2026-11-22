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

/// The block in work as the elaborator writes it, with the order its try
/// takes its steps in. The checker gives it no rule: the elaborator's
/// language does, its terms written as its try runs (`World::in_work`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ElaborateBlock(pub Order);

impl Value for ElaborateBlock {
    fn id(self) -> ValueId {
        (self.0 == Order::Source).id()
    }
    fn of(id: ValueId) -> ElaborateBlock {
        ElaborateBlock(if bool::of(id) {
            Order::Source
        } else {
            Order::Any
        })
    }
}

impl Question for ElaborateBlock {
    type Answer = Elaborated;
    type Owner = Blocks;
    const BLOCK: bool = true;
    fn order(self) -> Order {
        self.0
    }
    fn join(self, first: Elaborated, second: Elaborated) -> Option<Elaborated> {
        (first == second).then_some(first)
    }
}

/// What the elaborator's block says of each member, in the order of the
/// text: that it stands, or its refusal; and the table of its levels.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Elaborated(Handle<(Box<[Option<Refusal>]>, Handle<Table>)>);

impl Value for Elaborated {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Elaborated {
        Elaborated(Handle::of(id))
    }
}

impl World<'_> {
    /// What the elaborator's block answers: each member's refusal, where
    /// it has one, and its levels.
    pub fn elaborated(&self, members: &[Option<Refusal>], levels: Settled) -> Elaborated {
        Elaborated(self.elaborations.intern((members.into(), levels.0)))
    }

    /// Each member's refusal, where it has one, in the order of the text.
    pub fn members_said(&self, elaborated: Elaborated) -> &[Option<Refusal>] {
        &self.elaborations.get(elaborated.0).0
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
    let ends = world.block_ends(&world.block.members().collect::<Vec<_>>());
    ask(ends).await?;
    let told: ToldSet = final_value(world.levels_fact()).await;
    settle(world, told)
}

/// What a block asks once its members stand, of the members that stood:
/// that no instance binder grows around a cycle, that each copy the block
/// reaches stands, and that each member that states a name the rules know
/// has its shape. Each block's rule asks it, then reads its levels whole
/// (`settle`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BlockEnds(Handle<Box<[Member]>>);

impl Value for BlockEnds {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> BlockEnds {
        BlockEnds(Handle::of(id))
    }
}

impl Question for BlockEnds {
    type Answer = ();
    type Owner = Blocks;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

impl World<'_> {
    /// The ends of the block over `members`, those that stood, in the
    /// order of the text.
    pub fn block_ends(&self, members: &[Member]) -> BlockEnds {
        BlockEnds(self.stood.intern(members.into()))
    }
}

#[rule]
pub(crate) fn block_ends<'w, 'b>(question: BlockEnds, world: &'w World<'b>) -> Result<(), Refusal> {
    let count = world.stood.get(question.0).len();
    let member_at = move |index: usize| world.stood.get(question.0)[index];
    // No instance binder grows around a cycle (`termination/instances.rs`).
    let mut bodies = Array::new();
    for index in indices(0..count) {
        let member = member_at(index);
        if let Some(body) = body_asked(member, world).await? {
            let typed = ask(world.check(body)).await?;
            bodies = bodies.with((member, body.term, typed), world);
        }
    }
    termination::instances::grows(world, bodies.read(world))?;
    // Each copy the block reaches stands (`copies.rs`).
    for index in indices(0..count) {
        if let Some(copy) = world.own_copy(member_at(index)) {
            ask(copy).await?;
        }
    }
    for index in indices(0..count) {
        let member = member_at(index);
        if world.block.known(member).is_some() {
            ask(StatedKnown(member)).await?;
        }
    }
    Ok(())
}

/// The table of the block's levels, found from what its rules told of
/// them (`told`, the block's `LevelsTold` read whole), or the fault that
/// refuses the block.
pub fn settle(world: &World<'_>, told: ToldSet) -> Result<Settled, Refusal> {
    match table::settle(world, told) {
        Ok(table) => Ok(Settled(world.tables.push(table))),
        Err((Some(at), wrong)) => Err(world.blamed(at, wrong)),
        Err((None, wrong)) => Err(world.block_fault(None, wrong)),
    }
}

impl World<'_> {
    /// Tells the block's levels `told`, in the block's try: the fact of
    /// the block's question, the checker's or the elaborator's.
    pub(crate) fn tell_levels(&self, told: ToldSet) -> luminus_rules::Once<()> {
        let tells = luminus_rules::tells::<LevelsTold>();
        match self.elaborating() {
            true => tells.tell(ElaborateBlock(self.order), LevelsTold, told),
            false => tells.tell(self.admitting(), LevelsTold, told),
        }
    }
}

/// The fact of `block`'s levels, which its try reads whole.
pub(crate) fn levels_told<B: Question>(block: B) -> luminus_rules::FactRef {
    owned(block, LevelsTold)
}

/// The table of the block's levels, read whole once its try settles: what
/// a block's rule reads after its ends.
#[rule]
pub fn levels_settled<'b>(world: &World<'b>) -> Result<Settled, Refusal> {
    let told: ToldSet = final_value(world.levels_fact()).await;
    settle(world, told)
}

/// The declaration of `member`, with the source its terms are in.
fn declared(member: Member, world: &World<'_>) -> Result<(Declaration, Source), Refusal> {
    world
        .declaration(member)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))
}

/// The question of a member's term, in `source`, at the clock.
fn asked(member: Member, (term, source): (luminus_terms::Term, Source), clock: Clock) -> Asked {
    Asked {
        term,
        source,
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
    let (declaration, source) = declared(member, world)?;
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    let type_ = asked(member, (declaration.type_(), source), clock);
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
    let (Declaration::Definition { type_, body }, source) = declared(member, world)? else {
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
        root.begin(
            reader
                .in_run(region)
                .evaluate(source, Instance::OWN, Environment::EMPTY, type_),
        )
    };
    let (_, type_value) = driven(None, Budget::new(), step, world).await?;
    let type_value = type_value.map_err(|wrong| world.member_fault(member, wrong))?;
    let mut body_asked = asked(member, (body, source), clock);
    body_asked.expected = Some(type_value);
    // The checker computes the value of a definition of a `free` type
    // that is no function: nothing is counted in it (`uses.rs`).
    let computed = !matches!(
        world.source(source).form(body),
        luminus_terms::Form::Function { .. }
    ) && hold_of(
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
    let (declaration, source) = declared(member, world)?;
    let type_ = declaration.type_();
    let written = world
        .block
        .written(member)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    // What its declared type reached is its question's answer again.
    let declared = asked(
        member,
        (type_, source),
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
