//! Universe levels (`language/theory.md`, Universes).
//!
//! **The level of each field** of a constructor, which the sort of its
//! `type` stands at the `max` of, its parameters not counting
//! (`FieldsFit`), is told to the block (`table.rs`, `LevelsTold`), as the
//! facts the comparisons need are (`features/conversion.rs`).
//!
//! **The table** is found once the block's members are checked
//! (`Settle`): the set of what was told, closed, read whole, and its
//! least ranks found in this one rule, or the fault that refuses the
//! block (`table.rs`).
//!
//! **Two mentions of one member** whose levels the comparison relates are
//! one where those levels can be equal, and only otherwise do two calls
//! unfold (`IsOne`). Whether they can is a choice of the block, made where
//! nothing else moves, in a trial that makes them one and fails where the
//! levels then refuse the block, as the engine's model of levels does
//! (`luminus_machine/tests/levels.rs`). A trial holds where the levels
//! told by the time it has settled hold (`Holding`, the least stage),
//! read in a trial of its own that leaves nothing, so the set it closes
//! there is closed nowhere else.
//!
//! The block takes every pair one at once first (`Together`): a choice
//! its walk requires where it begins (`features/block.rs`, `Walk`), made
//! where a pair first waits on it, so the rest of the walk runs in its
//! trial, or at the end where none does. Where the levels hold so, they
//! hold with the pairs taken one in turn, in the order of their places:
//! the walk with every pair one tells the same facts, and at each turn
//! the facts told so far are a part of them, which the levels refuse no
//! more than the whole. Only where they refuse is each pair a choice of
//! its own (`Joining`), taken where it waits: one where the levels hold
//! so, otherwise apart where they hold so, otherwise one, the levels
//! refusing the block whatever the pair is.
//!
//! Time: one trial for the block; where the pairs taken together refuse,
//! up to two for each pair. Each holds where a table is found
//! (`table.rs`), in one more trial.

use luminus_rules::{
    Cell, Fact, FactRef, Feature, Join, Question, Refusal, Stage, Value, ValueId, ask, attempt,
    fill, final_value, hole, owned, require, rule, tells,
};
use luminus_structures::Id;
use luminus_terms::{Declaration, Form, Member, Read};

use crate::World;
use crate::convert::Pair;
use crate::evaluate::Reader;
use crate::features::block::AdmitBlock;
use crate::features::{Here, computed};
use crate::table::{self, LevelsTold, Table, ToldSet};
use crate::values::{Environment, Instance, Node, Refinements, Source};
use crate::waiting::{Budget, Work};
use crate::world::{Asked, Clock, Context, Wrong};

pub struct Levels;
impl Feature for Levels {}

/// The level of each field of a constructor of the block, told to the
/// `max` the sort of its `type` stands at.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FieldsFit(pub Member);

impl Value for FieldsFit {
    fn id(self) -> ValueId {
        ValueId(self.0.index() as u64)
    }
    fn of(id: ValueId) -> FieldsFit {
        FieldsFit(Member::of_index(id.0 as usize))
    }
}

impl Question for FieldsFit {
    type Answer = ();
    type Owner = Levels;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

#[rule]
pub(crate) fn fields_fit<'b>(question: FieldsFit, world: &World<'b>) -> Result<(), Refusal> {
    let member = question.0;
    let block = world.block;
    let malformed = || world.member_fault(member, Wrong::Malformed);
    let (Some(Declaration::Constructor { type_, former, .. }), Some(written)) =
        (block.declaration(member), block.written(member))
    else {
        return Err(malformed());
    };
    let Some(Declaration::Former {
        type_: former_type,
        parameters,
        ..
    }) = block.declaration(former)
    else {
        return Err(malformed());
    };
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    let at = move |term, context| Asked {
        term,
        context,
        expected: None,
        member,
        clock,
        standing: crate::world::Standing::Erased,
    };
    let reader = Reader {
        world,
        clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let step = move |work: &mut Work<'_>| {
        let store = &world.store;
        let mut sort = reader.evaluate(
            work,
            Source::Work,
            Instance::OWN,
            Environment::EMPTY,
            former_type,
        )?;
        let mut depth = 0;
        loop {
            sort = reader.weak_head(work, sort)?;
            match store.node(sort) {
                Node::FunctionType { closure, .. } => {
                    let count = reader.binders(closure) as u32;
                    let variables: Vec<_> = (depth..depth + count)
                        .map(|level| store.variable(level))
                        .collect();
                    sort = reader.result(work, closure, &variables)?;
                    depth += count;
                }
                Node::Sort { level, .. } => break Ok(level),
                _ => return Err(Wrong::Malformed),
            }
        }
    };
    let (mut budget, sort) =
        computed(at(type_, Context::EMPTY), Budget::new(), step, world).await?;
    let Form::FunctionType { binders, .. } = block.form(type_) else {
        return Ok(());
    };
    let mut context = Context::EMPTY;
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let part = at(binder.type_, context);
        let here = Here::new(world, part);
        let typed = ask(world.infer(part)).await?;
        let typed_type = world.answer(typed).type_;
        let step = move |work: &mut Work<'_>| {
            let level = here.sort_level(work, typed_type)?;
            Ok((level, here.evaluate(work, context, binder.type_)?))
        };
        let (level, type_);
        (budget, (level, type_)) = computed(part, budget, step, world).await?;
        if index >= parameters as usize {
            let told = ToldSet::of([world.told_field(part, sort, level)], world);
            tells::<LevelsTold>()
                .tell(AdmitBlock, LevelsTold, told)
                .await;
        }
        context = world.bind(context, type_, None);
    }
    Ok(())
}

// ------------------------------------------------------------ the table

/// The table of the block's levels, from all its rules told.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Settle;

impl Value for Settle {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> Settle {
        Settle
    }
}

/// A table of the block's levels (`table.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Settled(pub(crate) Id<Table>);

impl Value for Settled {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> Settled {
        Settled(Id::from_word(id.0 as u32).expect("a table"))
    }
}

impl Question for Settle {
    type Answer = Settled;
    type Owner = Levels;
    fn join(self, first: Settled, second: Settled) -> Option<Settled> {
        (first == second).then_some(first)
    }
}

/// The set told closed, read whole, and its table, or the fault: where
/// nothing of the block tells any more.
#[rule]
pub(crate) fn settle<'b>(_: Settle, world: &World<'b>) -> Result<Settled, Refusal> {
    tells::<LevelsTold>()
        .tell(AdmitBlock, LevelsTold, ToldSet::closing(world))
        .await;
    let told: ToldSet = final_value(owned(AdmitBlock, LevelsTold)).await;
    match table::settle(world, told.items(world)) {
        Ok(table) => Ok(Settled(world.tables.intern(table))),
        Err((Some(at), wrong)) => Err(world.fault(*world.asked.get(at), wrong)),
        Err((None, wrong)) => Err(world.block_fault(None, wrong)),
    }
}

// ------------------------------------------------------------ pairs

/// How the block takes two mentions whose being one it chooses: every
/// pair one at once, or each in turn.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Choosing {
    Together,
    InTurn,
}

impl Value for Choosing {
    fn id(self) -> ValueId {
        ValueId(u64::from(self == Choosing::InTurn))
    }
    fn of(id: ValueId) -> Choosing {
        if id.0 == 1 {
            Choosing::InTurn
        } else {
            Choosing::Together
        }
    }
}

/// How the block chose to take its pairs: told once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct HowChosen;

impl Value for HowChosen {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> HowChosen {
        HowChosen
    }
}

impl Fact for HowChosen {
    type Holds = Choosing;
}

impl<W: ?Sized> Join<W> for HowChosen {
    fn join(self, old: Choosing, new: Choosing, _: &W) -> Option<Choosing> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: Choosing, _: &W) -> bool {
        true
    }
}

/// Whether the two mentions of a pair are one, taken in turn: told once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Joined(pub Id<Pair>);

impl Value for Joined {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> Joined {
        Joined(Id::from_word(id.0 as u32).expect("a pair"))
    }
}

impl Fact for Joined {
    type Holds = bool;
}

impl<W: ?Sized> Join<W> for Joined {
    fn join(self, old: bool, new: bool, _: &W) -> Option<bool> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: bool, _: &W) -> bool {
        true
    }
}

/// Whether the two mentions of a pair are one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct IsOne(pub Id<Pair>);

impl Value for IsOne {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> IsOne {
        IsOne(Id::from_word(id.0 as u32).expect("a pair"))
    }
}

impl Question for IsOne {
    type Answer = bool;
    type Owner = Levels;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        (first == second).then_some(first)
    }
}

/// One where the block takes every pair one; otherwise as the pair's own
/// choice says.
#[rule]
pub(crate) fn is_one<'b>(question: IsOne, world: &World<'b>) -> Result<bool, Refusal> {
    let chosen: Choosing = final_value(owned(AdmitBlock, HowChosen)).await;
    if chosen == Choosing::Together {
        return Ok(true);
    }
    // The unit of the join: either answer agrees with it.
    require(Joining(question.0), &[], false).await;
    Ok(final_value(owned(AdmitBlock, Joined(question.0))).await)
}

/// Whether the block takes every pair one at once: a choice, required
/// where its members begin to be checked, made where a pair first waits
/// on it, or at the end where none does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Together;

impl Value for Together {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> Together {
        Together
    }
}

impl Question for Together {
    type Answer = ();
    type Owner = Levels;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
    fn stage(self) -> Stage {
        Stage(2)
    }
}

/// Every pair one, in a trial that holds where the levels do: the rest of
/// the block is checked in it. Otherwise each pair is taken in turn.
#[rule]
pub(crate) fn together<'b>(_: Together, world: &World<'b>) -> Result<(), Refusal> {
    if attempt(all_one(world)).await.is_err() {
        tells::<HowChosen>()
            .tell(AdmitBlock, HowChosen, Choosing::InTurn)
            .await;
    }
    Ok(())
}

#[rule]
fn all_one<'b>(world: &World<'b>) -> Result<bool, Refusal> {
    tells::<HowChosen>()
        .tell(AdmitBlock, HowChosen, Choosing::Together)
        .await;
    if holds(world).await? {
        Ok(true)
    } else {
        Err(world.block_fault(None, Wrong::Level(None)))
    }
}

/// Whether the two mentions of a pair are one, taken in turn: a choice.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Joining(pub Id<Pair>);

impl Value for Joining {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> Joining {
        Joining(Id::from_word(id.0 as u32).expect("a pair"))
    }
}

impl Question for Joining {
    type Answer = bool;
    type Owner = Levels;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        Some(first || second)
    }
    fn stage(self) -> Stage {
        Stage(3)
    }
}

/// The pair one, in a trial that holds where the levels do; otherwise
/// apart, in a trial that holds where they do. Where neither holds, the
/// levels refuse the block whatever the pair is: it is one, so that the
/// fault is theirs.
#[rule]
pub(crate) fn joining<'b>(question: Joining, world: &World<'b>) -> Result<bool, Refusal> {
    for one in [true, false] {
        if attempt(joined(question.0, one, world)).await.is_ok() {
            return Ok(one);
        }
    }
    // Told where no trial before told the pair otherwise.
    let _ = attempt(told(question.0, true, world)).await;
    Ok(true)
}

/// The pair one or apart, where the levels hold so.
#[rule]
fn joined<'b>(pair: Id<Pair>, one: bool, world: &World<'b>) -> Result<bool, Refusal> {
    tells::<Joined>().tell(AdmitBlock, Joined(pair), one).await;
    if holds(world).await? {
        Ok(true)
    } else {
        Err(world.block_fault(None, Wrong::Level(None)))
    }
}

#[rule]
fn told<'b>(pair: Id<Pair>, one: bool, world: &World<'b>) -> Result<bool, Refusal> {
    tells::<Joined>().tell(AdmitBlock, Joined(pair), one).await;
    Ok(true)
}

/// Whether the levels told hold once the space around has settled: asked
/// as a choice of the least stage, which says so in a hole of its own.
#[rule]
fn holds<'b>(world: &World<'b>) -> Result<bool, Refusal> {
    let said = hole().await;
    require(Holding(said), &[], ()).await;
    Ok(final_value::<bool>(FactRef::Made(said)).await)
}

/// Whether the levels told hold, said in the hole: a choice, made where
/// the trial that asks it has settled.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Holding(Cell);

impl Value for Holding {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Holding {
        Holding(Cell::of(id))
    }
}

impl Question for Holding {
    type Answer = ();
    type Owner = Levels;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
    fn stage(self) -> Stage {
        Stage(1)
    }
}

#[rule]
pub(crate) fn holding<'b>(question: Holding, world: &World<'b>) -> Result<(), Refusal> {
    let holds = matches!(
        attempt(settled_apart(world)).await,
        Err(Refusal::Data(ValueId(1)))
    );
    fill(question.0, holds).await;
    Ok(())
}

/// Whether the table is found, given as the refusal of a trial, so that
/// the set it closes is closed nowhere else.
#[rule]
fn settled_apart<'b>(world: &World<'b>) -> Result<bool, Refusal> {
    let found = ask(Settle).await.is_ok();
    Err(Refusal::Data(ValueId(u64::from(found))))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use luminus_terms::{Binder, Block, Default, Kind, Member, Site, Target, Term, TermBuilder};

    use crate::world::Wrong;
    use crate::{Verdict, admit_stating};

    fn binder(type_: Term) -> Binder {
        Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        }
    }

    /// `Same: function (T: Type@s) -> Type@s = function (T) -> T`,
    /// admitted with its table, and `s`.
    fn same() -> (Arc<Block>, Member, Site) {
        let mut builder = TermBuilder::new();
        let same = builder.reserve();
        let level = builder.site();
        let arrow = |builder: &mut TermBuilder| {
            let sort = builder.sort(None, Some(level));
            let argument = builder.bind();
            let result = builder.sort(None, Some(level));
            builder.function_type(Kind::Erased, &[(argument, binder(sort))], result)
        };
        let type_ = arrow(&mut builder);
        let sort = builder.sort(None, Some(level));
        let argument = builder.bind();
        let body = builder.variable(argument);
        let body = builder.function(Kind::Erased, &[(argument, binder(sort))], body);
        builder.define(same, type_, body);
        builder.close_cycle(&[(same, &[], Box::default())]);
        let mut block = builder.freeze().unwrap();
        let (verdict, described, table) = admit_stating(&block);
        assert_eq!(verdict, Verdict::Admitted, "{described}");
        table.expect("a table").state(&mut block);
        (Arc::new(block), same, level)
    }

    /// The block being built: the builder, `Same`, its `s`, and `Type@x`'s
    /// site.
    struct Building {
        builder: TermBuilder,
        same: Target,
        level: Site,
        low: Site,
    }

    impl Building {
        fn new() -> Building {
            let (block, same, level) = self::same();
            let mut builder = TermBuilder::new();
            let same = builder.import(&block, same);
            let low = builder.site();
            Building {
                builder,
                same,
                level,
                low,
            }
        }

        /// `Same@at(Type@sort)`.
        fn call(&mut self, at: Site, sort: Site) -> Term {
            let mention = self.builder.mention(self.same, Some(at));
            let argument = self.builder.sort(None, Some(sort));
            self.builder.application(mention, &[argument])
        }

        /// `Type@` the `s` of the call of `Same` at `at`.
        fn level_of(&mut self, at: Site) -> Site {
            self.builder.path(at, self.level)
        }

        /// A member `function (p: Same@from(Type@x), q: Same@...(Type@...)
        /// for each of `bounds`) -> Same@to(Type@x) = function (p, ...) ->
        /// p`: `p` fits where `Same@to(Type@x)` is asked, and each bound
        /// `(below, above)` asks the `s` of `below` under that of `above`.
        fn given_back(&mut self, from: Site, to: Site, bounds: &[(Site, Site)]) {
            let member = self.builder.reserve();
            let binders = |building: &mut Building| {
                let low = building.low;
                let taken = building.call(from, low);
                let mut binders = vec![(building.builder.bind(), binder(taken))];
                for (below, above) in bounds {
                    let below = building.level_of(*below);
                    let bound = building.call(*above, below);
                    binders.push((building.builder.bind(), binder(bound)));
                }
                binders
            };
            let declared = binders(self);
            let low = self.low;
            let result = self.call(to, low);
            let type_ = self.builder.function_type(Kind::Erased, &declared, result);
            let written = binders(self);
            let body = self.builder.variable(written[0].0);
            let body = self.builder.function(Kind::Erased, &written, body);
            self.builder.define(member, type_, body);
            self.builder.close_cycle(&[(member, &[], Box::default())]);
        }

        fn admitted(self) -> Block {
            let mut block = self.builder.freeze().unwrap();
            let (verdict, described, table) = admit_stating(&block);
            assert_eq!(verdict, Verdict::Admitted, "{described}");
            table.expect("a table").state(&mut block);
            block
        }

        fn refused(self) -> Verdict {
            let block = self.builder.freeze().unwrap();
            admit_stating(&block).0
        }
    }

    /// `Same@v(Type@x)` fits where `Same@u(Type@x)` is asked, with the `s`
    /// of `v` under that of `u`: the two calls cannot be one, so they
    /// unfold, to `Type@x` each.
    #[test]
    fn two_calls_whose_levels_cannot_be_equal_unfold() {
        let mut building = Building::new();
        let (v, u) = (building.builder.site(), building.builder.site());
        building.given_back(v, u, &[(v, u)]);
        let block = building.admitted();
        assert!(
            block.levels().links().is_empty(),
            "the calls are told one by no trial that failed"
        );
    }

    /// The same with no bound: the calls are one.
    #[test]
    fn two_calls_whose_levels_can_be_equal_are_one() {
        let mut building = Building::new();
        let (v, u) = (building.builder.site(), building.builder.site());
        building.given_back(v, u, &[]);
        let block = building.admitted();
        assert!(!block.levels().links().is_empty());
    }

    /// Two pairs: one taken together with the other closes a cycle, so
    /// each is taken in turn; the first unfolds and the second is one, and
    /// the table keeps the second alone.
    #[test]
    fn pairs_taken_in_turn_keep_what_held() {
        let mut building = Building::new();
        let sites: Vec<Site> = (0..4).map(|_| building.builder.site()).collect();
        let [v, u, w, z] = sites[..] else {
            unreachable!()
        };
        building.given_back(v, u, &[(v, u)]);
        building.given_back(w, z, &[]);
        let block = building.admitted();
        // The links of one pair: each way from each of its two mentions.
        let links = block.levels().links();
        let mut ends: Vec<_> = links.iter().flat_map(|link| [link.from, link.to]).collect();
        ends.sort();
        ends.dedup();
        assert_eq!((links.len(), ends.len()), (4, 2), "{links:?}");
    }

    /// Bounds both ways close a cycle whatever the calls are: refused.
    #[test]
    fn a_cycle_of_levels_is_refused() {
        let mut building = Building::new();
        let (v, u) = (building.builder.site(), building.builder.site());
        building.given_back(v, u, &[(v, u), (u, v)]);
        let verdict = building.refused();
        assert!(
            matches!(verdict, Verdict::Refused(fault) if matches!(fault.wrong, Wrong::Level(_))),
            "{verdict:?}"
        );
    }
}
