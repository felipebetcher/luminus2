//! A block (`language/theory.md`, Universes): each member declared, in
//! the order of the text, then each defined. A member's declared type is
//! a type, read where the members before it are declared, of the shape
//! its declaration asks (`declarations.rs`); its body has
//! that type, read where the clock stands at its definition; what both
//! reach of its cycle ends as the block states (`termination/`); and
//! it is an action as the block states (`actions.rs`).
//!
//! The block awaits its members in that order, so the fault it reports is
//! the first in it, whichever member was checked first. Each member is
//! read at its own clock, which never shows its own facts (`Clock`).
//! What needs the block whole is asked at its end (`BlockEnds`), which
//! alone holds the whole clock (`Ends`): what a `type`'s declarations
//! owed of a class while it lacked constructors, positivity, what the
//! checker computes, that no instance binder grows around a cycle
//! (`termination/instances.rs`), the copies, and that each member stated
//! a name the rules know has its shape (`known.rs`).
//!
//! Last, the block reads whole what its rules told of its levels
//! (`table.rs`, `LevelsTold`): the engine answers once nothing in the
//! block's try can move and no choice is left in it, so every tell of the
//! block is in what it reads, and none can come after. The table found
//! from it, or the fault that refuses it, is the block's answer.

use luminus_rules::{
    Acting, Array, Feature, Half, Order, Question, Refusal, Value, ValueId, ask, indices, owned,
    region, waits, whole_value,
};
use luminus_structures::Handle;
use luminus_terms::{Declaration, Member};

use crate::World;
use crate::evaluate::Reader;
use crate::features::answers::{Hold, Parts, Stands, hold_of, place};
use crate::features::declarations::Shape;
use crate::features::known::StatedKnown;
use crate::features::levels::FieldsFit;
use crate::features::properties::positivity::{Constructed, Positive};
use crate::features::properties::stated::Stated;
use crate::features::{Here, actions, sort_level, termination};
use crate::table::{self, LevelsTold, Table, ToldSet};
use crate::values::{Environment, Instance, Refinements, Source};
use crate::world::{Asked, Clock, Context, Standing, WholeIs, Wrong};

pub struct Blocks;
impl Feature for Blocks {}

/// The block in work, with the order its try takes its steps in, and
/// whether its try finds the ranks of its levels, for a block written by
/// hand, or checks those it states (`World::proposing`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AdmitBlock {
    pub(crate) order: Order,
    pub(crate) proposes: bool,
}

impl Value for AdmitBlock {
    fn id(self) -> ValueId {
        (self.order == Order::Source, self.proposes).id()
    }
    fn of(id: ValueId) -> AdmitBlock {
        let (in_order, proposes) = <(bool, bool)>::of(id);
        AdmitBlock {
            order: if in_order { Order::Source } else { Order::Any },
            proposes,
        }
    }
}

impl Question for AdmitBlock {
    type Answer = Settled;
    type Owner = Blocks;
    const BLOCK: bool = true;
    fn order(self) -> Order {
        self.order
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

impl Half for ElaborateBlock {
    fn half(self) -> u32 {
        (self.0 == Order::Source).half()
    }
    fn of_half(half: u32) -> ElaborateBlock {
        ElaborateBlock(if bool::of_half(half) {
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
pub struct Elaborated(Handle<ElaboratedBlock>);

/// What `Elaborated` holds, interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ElaboratedBlock {
    said: Said,
    levels: Option<Handle<Table>>,
    actions: Handle<Box<[luminus_terms::Acts]>>,
}

/// Each member's refusal, where it has one, in the order of the text.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Said(Handle<Box<[Option<Refusal>]>>);

impl Value for Elaborated {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Elaborated {
        Elaborated(Handle::of(id))
    }
}

impl World<'_> {
    /// Each member's refusal, where it has one, kept for the answer of
    /// the elaborator's block.
    pub fn elaborations_said(&self, members: &[Option<Refusal>]) -> Said {
        Said(self.members_said.intern(members.into()))
    }

    /// What the elaborator's block answers: each member's refusal, where
    /// it has one, its levels, where they settle, and which members are
    /// actions, in the order of the block.
    pub fn elaborated(
        &self,
        said: Said,
        levels: Option<Settled>,
        actions: &[luminus_terms::Acts],
    ) -> Elaborated {
        Elaborated(self.elaborations.intern(ElaboratedBlock {
            said,
            levels: levels.map(|levels| levels.0),
            actions: self.statements.intern(actions.into()),
        }))
    }

    /// Which members of the elaborator's block are actions, and at what
    /// rank, in the order of the block, for freezing to state.
    pub fn elaborated_actions(&self, elaborated: Elaborated) -> &[luminus_terms::Acts] {
        self.statements
            .get(self.elaborations.get(elaborated.0).actions)
    }

    /// The table of the levels the elaborator's block settled, where they
    /// settle (`levels_settled`), for freezing to state.
    pub fn elaborated_levels(&self, elaborated: Elaborated) -> Option<&Table> {
        let levels = self.elaborations.get(elaborated.0).levels?;
        Some(self.tables.get(levels))
    }

    /// Each member's refusal, where it has one, in the order of the text.
    pub fn members_said(&self, elaborated: Elaborated) -> &[Option<Refusal>] {
        self.members_said
            .get(self.elaborations.get(elaborated.0).said.0)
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

/// Whether a member's declared type is a type, the member with its
/// declaration and the source its terms are in: a question names what it
/// checks, so the elaborator, whose terms are new at each run of a member,
/// asks it of each.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Declare(Handle<Declaring>);

/// Whether a member's body has its declared type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Define(Handle<Declaring>);

/// A member, its declaration, the source its terms are in, and the clock
/// its declared type is read at: the member's own, or the block's whole
/// at its end.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Declaring {
    pub(crate) member: Member,
    pub(crate) declaration: Declaration,
    pub(crate) source: Source,
    pub(crate) clock: Clock,
}

/// What reads the block whole: its try, which reads each member's
/// declaration to ask its questions, and its ends, asked once every
/// member's facts are told. No member's work holds one, so no rule it
/// runs reads the block past its own clock, where it would wait on its
/// own member's facts (`Clock`): a check that needs the block whole is
/// asked at its end, as positivity is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ends(());

/// A question only the block's end asks, whose rule reads the block
/// whole: each is made from an `Ends`.
pub(crate) trait AtTheEnd: Question {}

impl Ends {
    /// The block's end, in the rule of a question it asked.
    pub(crate) fn of<Q: AtTheEnd>(_: Q) -> Ends {
        Ends(())
    }
}

impl Value for Declare {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Declare {
        Declare(Handle::of(id))
    }
}

impl Value for Define {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Define {
        Define(Handle::of(id))
    }
}

impl World<'_> {
    /// Whether `member`'s declared type, of `declaration` in `source`, is a
    /// type, read at the member's clock.
    pub fn declare_question(
        &self,
        member: Member,
        (declaration, source): (Declaration, Source),
    ) -> Declare {
        let clock = self
            .block
            .written(member)
            .map_or(Clock::FINISHED, |written| {
                self.members_clock(Clock::of_type(member, written))
            });
        Declare(self.declarings.intern(Declaring {
            member,
            declaration,
            source,
            clock,
        }))
    }

    /// Whether `member`'s body, of `declaration` in `source`, has its
    /// declared type.
    pub fn define_question(
        &self,
        member: Member,
        (declaration, source): (Declaration, Source),
    ) -> Define {
        let clock = self
            .block
            .written(member)
            .map_or(Clock::FINISHED, |written| {
                self.members_clock(Clock::of_body(written))
            });
        Define(self.declarings.intern(Declaring {
            member,
            declaration,
            source,
            clock,
        }))
    }

    /// The clock a member's own work reads at, `clock`: in the
    /// elaborator's try, before the block's actions are found, which only
    /// its end sees (`Clock::before_actions`).
    fn members_clock(&self, clock: Clock) -> Clock {
        match self.elaborating() {
            true => clock.before_actions(),
            false => clock,
        }
    }

    /// The declaration and the definition of `member` asked where the
    /// block's actions are stated, at its end: the questions a block
    /// handed in asks of it, which its try asked already, and the
    /// elaborator's attempt asked before the actions were found.
    fn stated_questions(
        &self,
        member: Member,
        declared: (Declaration, Source),
        written: luminus_terms::Written,
    ) -> (Declare, Define) {
        let declaring = |clock| Declaring {
            member,
            declaration: declared.0,
            source: declared.1,
            clock,
        };
        (
            Declare(
                self.declarings
                    .intern(declaring(Clock::of_type(member, written))),
            ),
            Define(self.declarings.intern(declaring(Clock::of_body(written)))),
        )
    }

    /// The declaration of a `type`'s member asked again where the block is
    /// whole, at its end: what its checks owed of a class where the
    /// `type` lacked constructors is judged there (`World::declaring`).
    fn declare_at_end(
        &self,
        member: Member,
        (declaration, source): (Declaration, Source),
        ends: Ends,
    ) -> Declare {
        Declare(self.declarings.intern(Declaring {
            member,
            declaration,
            source,
            clock: Clock::whole(ends),
        }))
    }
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
#[waits]
pub(crate) fn admit_block<'w, 'b>(
    question: AdmitBlock,
    acting: Acting,
    world: &'w World<'b>,
) -> Result<Settled, Refusal> {
    if let Err(wrong) = world.rules {
        return Err(world.block_fault(None, wrong));
    }
    let ends = Ends(());
    let count = world.block.members().count();
    for index in indices(0..count) {
        let member = Member::of_index(index);
        let declared = declared(member, ends, world).await?;
        ask(world.declare_question(member, declared)).await?;
    }
    for index in indices(0..count) {
        let member = Member::of_index(index);
        let declared = declared(member, ends, world).await?;
        ask(world.define_question(member, declared)).await?;
    }
    let ends = world.block_ends(&world.block.members().collect::<Vec<_>>(), &[]);
    ask(ends).await?;
    let told: ToldSet = whole_value(acting, world.levels_fact()).await;
    match question.proposes {
        true => settle(world, told).await,
        false => checked(world, told).await,
    }
}

/// What a block asks once its members stand, of the members that stood,
/// where the block is whole (`Ends`): the questions of each member the
/// elaborator's attempt asked before the block's actions were found,
/// where it read a member found an action as none (`again`), asked where
/// they are stated; what the declarations of its
/// `type`s owed of a class while a `type` lacked constructors, that the
/// `type`s being declared stand in each constructor only positively, that
/// the value the checker computes of each definition is a value form,
/// that no instance binder grows around a cycle, that each copy the block
/// reaches stands, and that each member that states a name the rules know
/// has its shape. Each block's rule asks it, then reads its levels whole
/// (`settle`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BlockEnds {
    stood: Handle<Box<[Member]>>,
    again: Handle<Box<[Member]>>,
}

impl Value for BlockEnds {
    fn id(self) -> ValueId {
        (self.stood, self.again).id()
    }
    fn of(id: ValueId) -> BlockEnds {
        let (stood, again) = <(Handle<Box<[Member]>>, Handle<Box<[Member]>>)>::of(id);
        BlockEnds { stood, again }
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
    /// order of the text, with the questions of the members of `again`
    /// asked where the block's actions are stated.
    pub fn block_ends(&self, members: &[Member], again: &[Member]) -> BlockEnds {
        BlockEnds {
            stood: self.stood.intern(members.into()),
            again: self.stood.intern(again.into()),
        }
    }
}

impl AtTheEnd for BlockEnds {}

#[waits]
pub(crate) fn block_ends<'w, 'b>(question: BlockEnds, world: &'w World<'b>) -> Result<(), Refusal> {
    let ends = Ends::of(question);
    let count = world.stood.get(question.stood).len();
    let member_at = move |index: usize| world.stood.get(question.stood)[index];
    // The questions a member's attempt asked before the block's actions
    // were found, where it read as none a member found an action, asked
    // again where they are stated: what the block handed in asks of it.
    for index in indices(0..world.stood.get(question.again).len()) {
        let member = world.stood.get(question.again)[index];
        let Some(written) = world.block.written(member) else {
            continue;
        };
        let declared = declared(member, ends, world).await?;
        let (declare, define) = world.stated_questions(member, declared, written);
        ask(declare).await?;
        ask(define).await?;
    }
    // What the declarations of a `type` owed of a class while it lacked
    // constructors (`World::declaring`), each declaration asked again.
    for index in indices(0..count) {
        let member = member_at(index);
        let Some(written) = world.block.written(member) else {
            continue;
        };
        if world.declaring(Clock::of_type(member, written)) {
            let declared = declared(member, ends, world).await?;
            ask(world.declare_at_end(member, declared, ends)).await?;
        }
    }
    // The `type`s being declared stand in each constructor that stood only
    // positively (`positivity.rs`), read where every body is told.
    for index in indices(0..count) {
        ask(Positive::at_end(member_at(index), ends)).await?;
    }
    // The value the checker computes of a definition is a value form
    // (`constants.rs`), computed where the block is whole, as a copy is.
    for index in indices(0..count) {
        let member = member_at(index);
        let declared = declared(member, ends, world).await?;
        if let Some(body) = body_asked(member, declared, Clock::whole(ends), world).await?
            && body_standing(body, world).await? == Standing::Erased
        {
            let whole = Asked {
                clock: Clock::whole(ends),
                ..body
            };
            let here = Here::new(world, whole).in_run(region().await);
            here.formed(body.expected)
                .await
                .map_err(|wrong| here.refuse(wrong))?;
        }
    }
    // No instance binder grows around a cycle (`termination/instances.rs`).
    let mut bodies = Array::new();
    for index in indices(0..count) {
        let member = member_at(index);
        let declared = declared(member, ends, world).await?;
        if let Some(body) = body_asked(member, declared, Clock::whole(ends), world).await? {
            let question = world.check(body);
            let typed = ask(question).await?;
            let standing = body_standing(body, world).await?;
            ask(world.count(question.into(), typed, standing)).await?;
            bodies = bodies.with((member, (body.source, body.term), typed), world);
        }
    }
    termination::instances::grows(world, bodies.read(world))?;
    // Each copy the block reaches stands (`copies.rs`).
    for index in indices(0..count) {
        if let Some(copy) = crate::features::copies::own_copy(member_at(index), ends, world).await?
        {
            ask(copy).await?;
        }
    }
    for index in indices(0..count) {
        let member = member_at(index);
        if world.block.known(member).is_some() {
            ask(StatedKnown::at_end(member, ends)).await?;
        }
    }
    Ok(())
}

/// The table of the block's levels the elaborator hands the block in
/// with, found from what its rules told of them (`told`, the block's
/// `LevelsTold` read whole), or the fault that refuses the block. The
/// kinds its sites found are checked first against what each comparison
/// inside a member needed of them.
#[waits]
fn settle<'w, 'b>(world: &'w World<'b>, told: ToldSet) -> Result<Settled, Refusal> {
    let items = luminus_rules::Array::of(told.items(world), world);
    for index in luminus_rules::indices(0..items.len()) {
        let item = items.read(world)[index];
        let (holds, at) = match item {
            crate::table::Told::KindIs { site, kind, at } => {
                (ask(crate::KindAt(site)).await?.0 == kind, at)
            }
            crate::table::Told::KindsOne { one, other, at } => {
                let one = ask(crate::KindAt(one)).await?.0;
                let other = ask(crate::KindAt(other)).await?.0;
                (one == other, at)
            }
            _ => continue,
        };
        if !holds {
            return Err(world.blamed(at, Wrong::KindDiffers));
        }
    }
    let definable = table::formers_definable(world, Ends(())).await?;
    table::settle(world, told, definable.read(world))
        .map(|table| Settled(world.tables.intern(table)))
        .map_err(|refused| world.levels_refused(refused))
}

/// The table the block in work states, as what its rules told of its
/// levels (`told`) reads it, where it holds all of it; or the fault that
/// refuses the block.
#[waits]
fn checked<'w, 'b>(world: &'w World<'b>, told: ToldSet) -> Result<Settled, Refusal> {
    let definable = table::formers_definable(world, Ends(())).await?;
    table::check(world, told, definable.read(world))
        .map(|table| Settled(world.tables.intern(table)))
        .map_err(|refused| world.levels_refused(refused))
}

impl World<'_> {
    /// The refusal of a fault of the block's levels: the question's that
    /// needed the fact, or the block's.
    fn levels_refused(&self, (at, wrong): table::Refused) -> Refusal {
        match at {
            Some(at) => self.blamed(at, wrong),
            None => self.block_fault(None, wrong),
        }
    }
}

/// The fact of `block`'s levels, which its try reads whole.
pub(crate) fn levels_told<B: Question>(
    block: B,
) -> luminus_rules::BlockFact<crate::table::LevelsTold> {
    owned(block, LevelsTold)
}

/// The table of the block's levels, read whole once its try settles: what
/// a block's try reads after its ends, with what acts there.
#[waits]
pub fn levels_settled<'w, 'b>(acting: Acting, world: &'w World<'b>) -> Result<Settled, Refusal> {
    let told: ToldSet = whole_value(acting, world.levels_fact()).await;
    settle(world, told).await
}

/// What of a member a hole is made for, which says the clock it is read
/// at.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemberPart {
    /// Its declared type, where the members before it are declared.
    Type,
    /// Its body, where it is defined.
    Body,
    /// Its value, read to find its type where none is written: where it is
    /// defined, its own member not declared, since its type is what is
    /// being found (`Clock::of_found`).
    Found,
}

impl World<'_> {
    /// Where `part` of `member` is read: the scope of a hole made for it,
    /// with no variable.
    pub fn member_scope(&self, member: Member, part: MemberPart) -> Option<crate::holes::Scope> {
        let written = self.block.written(member)?;
        let clock = match part {
            MemberPart::Type => Clock::of_type(member, written),
            MemberPart::Body => Clock::of_body(written),
            MemberPart::Found => Clock::of_found(member, written),
        };
        Some(self.scope_where(Context::EMPTY, self.members_clock(clock), member))
    }
}

/// The declaration of `member`, its body where it has one, with the
/// source its terms are in, read where the block is whole.
#[waits]
fn declared<'w, 'b>(
    member: Member,
    ends: Ends,
    world: &'w World<'b>,
) -> Result<(Declaration, Source), Refusal> {
    let global = crate::values::Global {
        source: Source::Work,
        member,
    };
    let body = crate::member_facts::MemberFact::Body;
    crate::member_facts::whole_declaration_of(Clock::whole(ends), global, body, world)
        .await?
        .map_err(|wrong| world.member_fault(member, wrong))?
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
        whole: None,
    }
}

#[waits]
pub(crate) fn declare<'w, 'b>(question: Declare, world: &'w World<'b>) -> Result<(), Refusal> {
    let Declaring {
        member,
        declaration,
        source,
        clock,
    } = *world.declarings.get(question.0);
    let type_ = asked(member, (declaration.type_(), source), clock);
    // A constructor's declared type says so to the rules that read it.
    let type_ = match declaration {
        Declaration::Constructor { former, .. } => {
            let former = crate::values::Global {
                source: Source::Work,
                member: former,
            };
            let signature = crate::member_facts::MemberFact::Signature;
            let declared =
                crate::member_facts::whole_declaration_of(clock, former, signature, world)
                    .await?
                    .map_err(|wrong| world.member_fault(member, wrong))?;
            let Some((Declaration::Former { parameters, .. }, _)) = declared else {
                return Err(world.member_fault(member, Wrong::Malformed));
            };
            type_.whole_as(WholeIs::ConstructorType { parameters })
        }
        _ => type_,
    };
    // A declared type is erased: it stands as a part of no rule.
    let mut parts = Parts::default();
    let typed = {
        let part_question = world.infer(type_);
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let type_type = typed.type_(world);
    place(type_, (parts, typed, Stands::Erased), world).await?;
    sort_level(type_, type_type, world).await?;
    let declaring = question.0;
    ask(Stated(declaring)).await?;
    match declaration {
        Declaration::Former { .. } | Declaration::External { .. } => {
            ask(Shape(declaring)).await?;
        }
        Declaration::Constructor { .. } => {
            ask(Shape(declaring)).await?;
            ask(FieldsFit(declaring)).await?;
            ask(Constructed(declaring)).await?;
        }
        _ => {}
    }
    Ok(())
}

/// The question of the body of `member`, a definition, against its
/// declared type, at the clock of its definition, which sees the block's
/// actions where `sees` does; none for a member that is no definition.
#[waits]
fn body_asked<'w, 'b>(
    member: Member,
    (declaration, source): (Declaration, Source),
    sees: Clock,
    world: &'w World<'b>,
) -> Result<Option<Asked>, Refusal> {
    let written = world
        .block
        .written(member)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    let Declaration::Definition { type_, body } = declaration else {
        return Ok(None);
    };
    let clock = Clock::of_body(written).seeing_actions_as(sees);
    let reader = Reader {
        world,
        region: region().await,
        clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
        reading: crate::evaluate::Reading::Opened,
    };
    let type_value = reader
        .evaluate(source, Instance::OWN, Environment::EMPTY, type_)
        .await
        .map_err(|wrong| world.member_fault(member, wrong))?;
    let mut body_asked = asked(member, (body, source), clock).whole_body();
    body_asked.expected = Some(type_value);
    Ok(Some(body_asked))
}

/// Where the body `body` asks of stands: the checker computes the value of
/// a definition of a `free` type that is no function, and nothing is
/// counted in it (`uses.rs`); any other runs. What the body is reads
/// through a hole the elaborator wrote it as, filled once the body is
/// typed.
#[waits]
fn body_standing<'w, 'b>(body: Asked, world: &'w World<'b>) -> Result<Standing, Refusal> {
    let here = Here::new(world, body).in_run(region().await);
    let form = here
        .reader()
        .form_through(body.source, body.term)
        .await
        .map_err(|wrong| world.member_fault(body.member, wrong))?;
    if let luminus_terms::Form::Function { .. } = form {
        return Ok(Standing::Runs);
    }
    let type_ = body.expected.ok_or_else(|| here.refuse(Wrong::Malformed))?;
    let held = (type_, Context::EMPTY, None, Standing::Runs);
    match hold_of(body, held, world).await? {
        Hold::Free => Ok(Standing::Erased),
        _ => Ok(Standing::Runs),
    }
}

#[waits]
pub(crate) fn define<'w, 'b>(question: Define, world: &'w World<'b>) -> Result<(), Refusal> {
    let Declaring {
        member,
        declaration,
        source,
        clock,
    } = *world.declarings.get(question.0);
    let Some(body_asked) = body_asked(member, (declaration, source), clock, world).await? else {
        return Ok(());
    };
    let body_question = world.check(body_asked);
    let body_typed = ask(body_question).await?;
    // What the body uses, counted where it stands, once it is typed.
    let standing = body_standing(body_asked, world).await?;
    ask(world.count(body_question.into(), body_typed, standing)).await?;
    let body = body_asked.term;
    let type_ = declaration.type_();
    let written = world
        .block
        .written(member)
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    // What its declared type reached is its question's answer again.
    let declared = asked(
        member,
        (type_, source),
        Clock::of_type(member, written).seeing_actions_as(clock),
    );
    let declared_typed = ask(world.infer(declared)).await?;
    let here = Here::new(world, body_asked).in_run(region().await);
    let declared_binders = termination::written_binders(here, (source, type_)).await?;
    let body_binders = termination::written_binders(here, (source, body)).await?;
    termination::member_ends(
        world,
        member,
        (declared_typed, declared_binders),
        (body_typed, body_binders),
    )?;
    let type_value = body_asked
        .expected
        .ok_or_else(|| world.member_fault(member, Wrong::Malformed))?;
    actions::member_acts(body_asked, (member, type_value, body_typed), world).await
}
