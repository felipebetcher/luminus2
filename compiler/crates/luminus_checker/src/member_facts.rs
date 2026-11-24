//! Members read each other through facts of the block
//! (`scratchpad/kernel-on-machine/design.md`, The elaborator's core):
//! the one read of a declaration, and the facts it waits on where the
//! block's terms are written as its try runs.
//!
//! - **The facts.** Once a member's signature attempt is kept, the block's
//!   try tells `Signature(member)` its declared type, every hole read
//!   through; once its body attempt is kept, `Body(member)` its
//!   definition, or only its declared type where the body failed. A
//!   member whose signature failed is told no declaration: a reader of it
//!   is not checked, naming it (`Wrong::RestsOn`). Each is told once, and
//!   mentions no hole.
//! - **The one read of a declaration** (`Reader::declaration`): what the
//!   clock lets the reader see, then the declaration. A block whose terms
//!   are all written answers at once, from the world's table; the block
//!   in work of the elaborator waits on the fact: `Body` where the clock
//!   lets the reader unfold the member (`World::unfolds_on_clock`),
//!   `Signature` elsewhere. A computation reads it as a reply
//!   (`Wanted::Member`), a rule as the fact's `Final`, through the one
//!   function that names the fact.
//! - A cycle closes after its bodies are written, so no two bodies wait
//!   on each other.
//!
//! Time: O(1) for each read, besides the wait.

use luminus_rules::{Fact, Join, Once, Refusal, Value, ValueId, final_value, owned, waits};
use luminus_structures::Handle;
use luminus_terms::{Declaration, Member};

use crate::World;
use crate::evaluate::Reader;
use crate::features::block::ElaborateBlock;
use crate::values::Global;
use crate::values::Source;
use crate::world::{Clock, Wrong};

/// A fact of the block in work about one of its members.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum MemberFact {
    /// Its declared type.
    Signature(Member),
    /// Its definition, or its declared type where its body failed.
    Body(Member),
}

impl Value for MemberFact {
    fn id(self) -> ValueId {
        let (member, body) = match self {
            MemberFact::Signature(member) => (member, false),
            MemberFact::Body(member) => (member, true),
        };
        (member.index() as u32 * 2 + u32::from(body)).id()
    }
    fn of(id: ValueId) -> MemberFact {
        let word = u32::of(id);
        let member = Member::of_index((word / 2) as usize);
        match word % 2 {
            0 => MemberFact::Signature(member),
            _ => MemberFact::Body(member),
        }
    }
}

/// What a fact of a member holds: its declaration with the source its
/// terms are in, or none where its signature failed; interned in the
/// world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Told(Handle<Option<(Declaration, Source)>>);

impl World<'_> {
    /// The declaration a fact of a member holds, by its value: none where
    /// its signature failed.
    pub fn told_declaration(&self, told: ValueId) -> Option<Declaration> {
        self.told_members
            .get(Told::of(told).0)
            .map(|(declaration, _)| declaration)
    }
}

impl Value for Told {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Told {
        Told(Handle::of(id))
    }
}

impl Fact for MemberFact {
    type Holds = Told;
}

impl<'b> Join<World<'b>> for MemberFact {
    /// Told once.
    fn join(self, old: Told, new: Told, _: &World<'b>) -> Option<Told> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: Told, _: &World<'b>) -> bool {
        true
    }
    /// Written with every hole read through.
    fn holds_a_hole(self, _: Told, _: &World<'b>) -> bool {
        false
    }
}

/// Where the one read of a declaration stands before the declaration is
/// read.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Reading {
    /// Read: the declaration, or none the clock lets the reader see.
    Read(Option<(Declaration, Source)>),
    /// It waits on the fact of a member of the block in work.
    Waits(MemberFact),
}

impl World<'_> {
    /// The fact `fact` of the block in work.
    pub(crate) fn member_fact(&self, fact: MemberFact) -> luminus_rules::BlockFact<MemberFact> {
        owned(ElaborateBlock(self.order), fact)
    }

    /// Tells `fact` the declaration `told` holds, with the source of its
    /// terms, or that the member's signature failed: the block's try,
    /// once for each fact.
    pub fn tell_member(&self, fact: MemberFact, told: Option<(Declaration, Source)>) -> Once<()> {
        luminus_rules::tells::<MemberFact>().tell(
            ElaborateBlock(self.order),
            fact,
            Told(self.told_members.intern(told)),
        )
    }

    /// What a fact of a member holds.
    pub(crate) fn told(&self, told: Told) -> Option<(Declaration, Source)> {
        *self.told_members.get(told.0)
    }

    /// The declaration a member of the block in work is read as, where
    /// its fact holds `told`, and as the clock at `clock` lets it be seen.
    fn seen(
        &self,
        member: Member,
        clock: Clock,
        told: Option<(Declaration, Source)>,
    ) -> Result<(Declaration, Source), Wrong> {
        let (declaration, source) = told.ok_or(Wrong::RestsOn(member))?;
        let written = self.block.written(member).ok_or(Wrong::Undeclared)?;
        Ok(match declaration {
            Declaration::Former { type_, .. } if !clock.defines(written.defined) => {
                (Declaration::Declared { type_ }, source)
            }
            declaration => (declaration, source),
        })
    }
}

impl World<'_> {
    /// The one read of a declaration by a reader at `clock`, up to the
    /// wait: a member not declared yet on the clock has none; a member of
    /// the block in work of the elaborator waits on its fact, `Body` where
    /// the clock lets the reader unfold it and `Signature` elsewhere; any
    /// other is read at once.
    pub(crate) fn reading(&self, clock: Clock, global: Global) -> Reading {
        let block = self.source(global.source);
        if global.source != Source::Work {
            return Reading::Read(block.table_declaration(global.member));
        }
        let Some(written) = block.written(global.member) else {
            return Reading::Read(None);
        };
        if !clock.declares(global.member, written) {
            return Reading::Read(None);
        }
        if self.elaborating() {
            return Reading::Waits(match self.unfolds_on_clock(clock, global) {
                true => MemberFact::Body(global.member),
                false => MemberFact::Signature(global.member),
            });
        }
        Reading::Read(
            block
                .table_declaration(global.member)
                .and_then(|told| self.seen(global.member, clock, Some(told)).ok()),
        )
    }

    /// Whether the clock lets a definition unfold for a reader at
    /// `clock`, whatever it states of being an action
    /// (`Reader::unfolds_now`): one of the block in work only once its cycle
    /// is whole on the clock, and a lemma never (`language/theory.md`,
    /// Lemmas).
    pub(crate) fn unfolds_on_clock(&self, clock: Clock, global: Global) -> bool {
        let block = self.source(global.source);
        if block.gives_proof(global.member) {
            return false;
        }
        if global.source != Source::Work {
            return true;
        }
        self.block
            .termination(global.member)
            .is_some_and(|termination| clock.closes(termination.closed))
    }
}

/// What a read gives at once, with no waiting call: its answer, or the
/// fact of the block it waits on. A waiting caller waits on the fact
/// (`Reader::wait_for`) and reads again, which then finds the fact among
/// the replies of its rule: a block whose terms are all written spends no
/// waiting call on what it reads of its declarations.
pub(crate) type Now<T> = Result<Result<T, Wrong>, MemberFact>;

impl<'w, 'b> Reader<'w, 'b> {
    /// The declaration of a member, as the clock lets the reader see it,
    /// with the source its terms are in: none for a member not declared
    /// yet. In a run, waiting on the fact where `World::reading` says so.
    #[luminus_rules::waits]
    pub fn declaration(self, global: Global) -> Result<Option<(Declaration, Source)>, Wrong> {
        loop {
            match self.declaration_now(global) {
                Ok(read) => return read,
                Err(fact) => self.wait_for(fact).await?,
            }
        }
    }

    /// `declaration`, read at once (`Now`).
    pub(crate) fn declaration_now(self, global: Global) -> Now<Option<(Declaration, Source)>> {
        match self.world.reading(self.clock, global) {
            Reading::Read(read) => Ok(Ok(read)),
            Reading::Waits(fact) => {
                let told = self.held_fact(fact)?;
                Ok(self.world.seen(global.member, self.clock, told).map(Some))
            }
        }
    }

    /// All a block states of a member the clock declares, past what the
    /// clock shows of its definition, with the source its terms are in,
    /// waiting on its signature where it waits (`World::reading_whole`).
    #[luminus_rules::waits]
    pub fn declaration_whole(self, global: Global) -> Result<Option<(Declaration, Source)>, Wrong> {
        loop {
            match self.whole_now(global) {
                Ok(read) => return read,
                Err(fact) => self.wait_for(fact).await?,
            }
        }
    }

    /// `declaration_whole`, read at once (`Now`).
    pub(crate) fn whole_now(self, global: Global) -> Now<Option<(Declaration, Source)>> {
        match self
            .world
            .reading_whole(self.clock, global, MemberFact::Signature)
        {
            Reading::Read(read) => Ok(Ok(read)),
            Reading::Waits(fact) => Ok(self
                .held_fact(fact)?
                .ok_or(Wrong::RestsOn(global.member))
                .map(Some)),
        }
    }

    /// What `fact` holds, where the rule has received it; the fact
    /// otherwise.
    fn held_fact(self, fact: MemberFact) -> Result<Option<(Declaration, Source)>, MemberFact> {
        match self.held(crate::waiting::Wanted::Member(fact)) {
            Some(told) => Ok(self.world.told(Told::of(told))),
            None => Err(fact),
        }
    }

    /// Waits for `fact`, which the rule then holds among its replies.
    #[luminus_rules::waits]
    pub(crate) fn wait_for(self, fact: MemberFact) -> Result<(), Wrong> {
        self.reply(crate::waiting::Wanted::Member(fact)).await?;
        Ok(())
    }
}

impl World<'_> {
    /// All a block states of a member, where the read does not wait: what
    /// reads outside a run, the rules of computation of imported lemmas as
    /// the world is made and the words of a fault, which say nothing of a
    /// member whose fact they would wait on.
    pub(crate) fn declaration_at_once(&self, global: Global) -> Option<(Declaration, Source)> {
        if global.source == Source::Work && self.elaborating() {
            return None;
        }
        self.source(global.source).table_declaration(global.member)
    }

    /// The one read of all a block states of a member, past what `clock`
    /// shows of its definition, up to the wait. A member the clock does
    /// not declare is not read, so no reader sees a member's facts before
    /// its clock does. A member of the block in work of the elaborator
    /// waits on the fact `fact` names: its body only where the clock
    /// closes its cycle, its signature otherwise; any other is read at
    /// once.
    pub(crate) fn reading_whole(
        &self,
        clock: Clock,
        global: Global,
        fact: fn(Member) -> MemberFact,
    ) -> Reading {
        let block = self.source(global.source);
        if global.source == Source::Work {
            let Some(written) = block.written(global.member) else {
                return Reading::Read(None);
            };
            if !clock.declares(global.member, written) {
                return Reading::Read(None);
            }
            if self.elaborating() {
                let closed = block
                    .termination(global.member)
                    .is_none_or(|termination| clock.closes(termination.closed));
                return Reading::Waits(match fact(global.member) {
                    MemberFact::Body(member) if closed => MemberFact::Body(member),
                    _ => MemberFact::Signature(global.member),
                });
            }
        }
        Reading::Read(block.table_declaration(global.member))
    }
}

impl World<'_> {
    /// `Reader::declaration_whole`, in the run of `region`.
    #[luminus_rules::waits]
    pub(crate) fn declaration_whole<'w>(
        &'w self,
        region: luminus_rules::Region<'w>,
        clock: Clock,
        global: Global,
    ) -> Result<Option<(Declaration, Source)>, Wrong> {
        match self.reading_whole(clock, global, MemberFact::Signature) {
            Reading::Read(read) => Ok(read),
            Reading::Waits(fact) => self.told_whole(region, global, fact).await,
        }
    }

    /// What `fact`, a fact of the member `global` past the clock, holds,
    /// waited for in the run of `region`.
    #[luminus_rules::waits]
    pub(crate) fn told_whole<'w>(
        &'w self,
        region: luminus_rules::Region<'w>,
        global: Global,
        fact: MemberFact,
    ) -> Result<Option<(Declaration, Source)>, Wrong> {
        let reply = self
            .reply(region, crate::waiting::Wanted::Member(fact))
            .await?;
        Ok(Some(
            self.told(Told::of(reply))
                .ok_or(Wrong::RestsOn(global.member))?,
        ))
    }
}

/// The declaration of `global` as a reader at `clock` reads it, read by a
/// rule: as `Reader::declaration`, the fact's `Final` where it waits.
#[waits]
pub(crate) fn declaration_of<'w, 'b>(
    clock: Clock,
    global: Global,
    world: &'w World<'b>,
) -> Result<Result<Option<(Declaration, Source)>, Wrong>, Refusal> {
    Ok(match world.reading(clock, global) {
        Reading::Read(read) => Ok(read),
        Reading::Waits(fact) => {
            let told: Told = final_value(world.member_fact(fact)).await;
            world.seen(global.member, clock, world.told(told)).map(Some)
        }
    })
}

/// All a block states of `global`, past what `clock` shows of its
/// definition, read by a rule, the fact `fact` names where it waits
/// (`World::reading_whole`).
#[waits]
pub(crate) fn whole_declaration_of<'w, 'b>(
    clock: Clock,
    global: Global,
    fact: fn(Member) -> MemberFact,
    world: &'w World<'b>,
) -> Result<Result<Option<(Declaration, Source)>, Wrong>, Refusal> {
    Ok(match world.reading_whole(clock, global, fact) {
        Reading::Read(read) => Ok(read),
        Reading::Waits(fact) => {
            let told: Told = final_value(world.member_fact(fact)).await;
            world
                .told(told)
                .ok_or(Wrong::RestsOn(global.member))
                .map(Some)
        }
    })
}
