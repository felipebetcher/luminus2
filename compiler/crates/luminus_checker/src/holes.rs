//! Holes in the checker's values (`scratchpad/kernel-on-machine/design.md`,
//! Holes): a term of the store that grows mentions a hole, a cell of the
//! engine, and the checker holds it only as a value that waits on it.
//!
//! - **What a hole stands for** is a term of the store that grows, under
//!   the hole's scope, told to the hole's cell (`HoleTerm`). Its value
//!   where it is mentioned is that term read under the values of its
//!   scope there.
//! - **A mention evaluates** to a value that waits on the hole
//!   (`Head::Hole`), with the values of its scope where it stands: for
//!   each variable of the scope, the value of the variable the mention's
//!   renaming gives it.
//! - **A kind may wait on a hole**: a function type or a function whose
//!   term holds a hole for its kind evaluates to a value that waits on it
//!   (`Head::KindHole`), and opens to the function type or the function
//!   of the kind the hole is told (`KindTold`), read as a hole's head is.
//!   The rule of a function type finds the kind where it waits, and the
//!   rule of a function takes the kind of the type expected; each
//!   requires the hole to be that kind by requiring the value with the
//!   hole to be the value with the kind (`features/functions.rs`).
//! - **Its head is read** through the hole's `Final`, which waits in
//!   place until the hole is told (`Wanted::Hole`, `waiting.rs`). A value
//!   kept for every rule is never one that read a hole, nor one that
//!   stopped at one: what a hole stands for is told in the space of an
//!   attempt, and another attempt may tell it another term, while the
//!   store of values is shared by every attempt (`keeps`).
//! - **Conversion that meets a hole** with no head read, in the mode that
//!   requires (`Holes::Require`), needs the pair met to be one
//!   (`convert.rs`, `Need::Unify`), which the rule that compared requires
//!   as a question `Unify` (`features/conversion.rs`). In the mode that
//!   tells nothing (`Holes::Wait`), it reads the hole's head and waits.
//!   Two calls of one definition are compared as written only where
//!   neither mentions a hole (`mentions_hole`, a bit the store keeps with
//!   each value, `values.rs`), so that shortcut never decides one.
//!
//! Time: O(the values of a hole's scope and the variables between the
//! outermost one its mention names and the mention) to read one where it
//! is mentioned; `mentions_hole` O(1).

use luminus_rules::{Cell, Value as RuleValue, ValueId, waits};
use luminus_terms::{Form, GrowingTerms, Kind, Renaming, Term};

use crate::World;
use crate::evaluate::Reader;
use crate::values::{Closure, Environment, Head, Instance, Node, Source, Spine, Value};
use crate::waiting::{Reads, Wanted};
use crate::world::Wrong;

/// What a hole stands for: a term of the store that grows, under the
/// hole's scope. It crosses to the engine as the word of the term,
/// compared for equality alone.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct HoleTerm(pub Term);

impl RuleValue for HoleTerm {
    fn id(self) -> ValueId {
        self.0.structure().id()
    }
    fn of(id: ValueId) -> HoleTerm {
        HoleTerm(GrowingTerms::<Cell>::term_of(u32::of(id)).expect("a hole stands for a term"))
    }
}

/// What a hole that stands for a kind is told: the kind. It crosses to
/// the engine as a word, compared for equality alone.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KindTold(pub Kind);

impl RuleValue for KindTold {
    fn id(self) -> ValueId {
        let word: u32 = match self.0 {
            Kind::Runs => 0,
            Kind::Erased => 1,
            Kind::Tracked => 2,
            Kind::Checked => 3,
        };
        word.id()
    }
    fn of(id: ValueId) -> KindTold {
        KindTold(match u32::of(id) {
            0 => Kind::Runs,
            1 => Kind::Erased,
            2 => Kind::Tracked,
            _ => Kind::Checked,
        })
    }
}

/// What a comparison does where it meets a hole whose head it has not
/// read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Holes {
    /// It needs the two sides to be one, which the rule that compared
    /// requires as `Unify`.
    Require,
    /// It reads the hole's head, and waits until the hole is told: the
    /// mode of a comparison that tests, and tells nothing.
    Wait,
}

/// Whether what a value read lets it be kept for every rule: it read no
/// hole.
pub(crate) fn keeps(world: &World<'_>, reads: Reads) -> bool {
    !world
        .store
        .reads_of(reads)
        .iter()
        .any(|wanted| matches!(wanted, Wanted::Hole(_)))
}

impl<'w, 'b> Reader<'w, 'b> {
    /// The value of a mention of the hole `cell` with `renaming`, in
    /// `environment`.
    pub(crate) fn hole(
        self,
        cell: Cell,
        renaming: Renaming<'_>,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        let store = self.store();
        // The values of the variables out to the outermost one named,
        // innermost first.
        let reach = renaming.iter().max().map_or(0, |index| index + 1);
        let mut around = Vec::with_capacity(reach as usize);
        let mut at = environment;
        for _ in 0..reach {
            let value = store.lookup(at, 0).ok_or(Wrong::Malformed)?;
            around.push(value);
            at = store.outside(at, 1).ok_or(Wrong::Malformed)?;
        }
        let scope = renaming.iter().fold(Environment::EMPTY, |scope, index| {
            store.push(scope, around[index as usize])
        });
        Ok(store.value(Node::Waits {
            head: Head::Hole { cell, scope },
            spine: Spine::NONE,
        }))
    }

    /// The value that waits on the hole `cell`, with the values `scope`
    /// of its scope and the eliminations `spine`, opened: the term the
    /// hole stands for read under them, once the hole is told.
    #[waits]
    pub(crate) fn hole_opened(
        self,
        cell: Cell,
        scope: Environment,
        spine: Spine,
    ) -> Result<Value, Wrong> {
        let HoleTerm(term) = HoleTerm::of(self.reply(Wanted::Hole(cell)).await?);
        let value = self
            .evaluate(Source::Written, Instance::OWN, scope, term)
            .await?;
        self.eliminated(value, spine).await
    }

    /// The function type or the function of `closure`, whose kind waits
    /// on the hole `cell`, with the eliminations `spine`, opened: of the
    /// kind the hole stands for, once it is told.
    #[waits]
    pub(crate) fn kind_opened(
        self,
        cell: Cell,
        closure: Closure,
        spine: Spine,
    ) -> Result<Value, Wrong> {
        let KindTold(kind) = KindTold::of(self.reply(Wanted::Hole(cell)).await?);
        let node = match self.world.source(closure.source).form(closure.term) {
            Form::FunctionType { .. } => Node::FunctionType { kind, closure },
            Form::Function { .. } => Node::Function { kind, closure },
            _ => return Err(Wrong::Malformed),
        };
        let value = self.store().value(node);
        self.eliminated(value, spine).await
    }
}

impl World<'_> {
    /// Whether `value` mentions a hole: kept with it in the store. O(1).
    pub(crate) fn mentions_hole(&self, value: Value) -> bool {
        self.store.mentions_hole(value)
    }
}

#[cfg(test)]
mod tests {
    //! Terms with holes the test makes and tells, read by the checker:
    //! each test is a block question whose try runs it.

    use luminus_machine::{Ending, Machine};
    use luminus_rules::{
        Cell, Feature, Question, Refusal, Root, Rules, Value as RuleValue, ValueId, ask, asked,
        fill, final_value, hole, require, require_that, rule,
    };
    use luminus_structures::Handle;
    use luminus_terms::{Binder, Class, Default, Form, Kind, Kinded, Term, TermBuilder};

    use super::{HoleTerm, KindTold};
    use crate::World;
    use crate::evaluate::Reader;
    use crate::features::conversion::{Conversion, Unify};
    use crate::values::{Environment, Head, Instance, Node, ReadUnder, Source, Value};
    use crate::waiting::{Budget, waited};
    use crate::world::{Asked, Clock, Context, Standing};

    fn binder(type_: Term) -> Binder {
        Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        }
    }

    struct Testing;
    impl Feature for Testing {}

    /// A value of the checker as a value of the engine.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    struct Valued(Value);

    impl RuleValue for Valued {
        fn id(self) -> ValueId {
            self.0.0.id()
        }
        fn of(id: ValueId) -> Valued {
            Valued(Value(Handle::of(id)))
        }
    }

    /// The weak head of a value.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    struct HeadOf(Valued);

    impl RuleValue for HeadOf {
        fn id(self) -> ValueId {
            self.0.id()
        }
        fn of(id: ValueId) -> HeadOf {
            HeadOf(Valued::of(id))
        }
    }

    impl Question for HeadOf {
        type Answer = Valued;
        type Owner = Testing;
        const REQUIRED: bool = true;
        fn join(self, first: Valued, second: Valued) -> Option<Valued> {
            (first == second).then_some(first)
        }
    }

    /// Whether two values convert, as a test that tells nothing.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    struct Converts(Valued, Valued);

    impl RuleValue for Converts {
        fn id(self) -> ValueId {
            (self.0, self.1).id()
        }
        fn of(id: ValueId) -> Converts {
            let (left, right) = <(Valued, Valued)>::of(id);
            Converts(left, right)
        }
    }

    impl Question for Converts {
        type Answer = bool;
        type Owner = Testing;
        const REQUIRED: bool = true;
        fn join(self, first: bool, second: bool) -> Option<bool> {
            (first == second).then_some(first)
        }
    }

    /// What each test does, as the try of a block.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    enum Scenario {
        /// A value read under a binder waits on a hole, and opens to its
        /// term read under the values of its scope once it is told; or
        /// waits for good where it is not.
        Opens { told: bool },
        /// A comparison required of a hole requires `Unify`, which tells
        /// it; a test after reads it told.
        Unifies,
        /// A test comparison of a hole waits until it is told; or for good
        /// where it is not.
        Waits { told: bool },
        /// A term with a hole told a term, given back so that it is
        /// frozen.
        Freezes,
        /// A function type whose kind waits on a hole: a test comparison
        /// with one of a kind waits until the hole is told; or for good
        /// where it is not.
        KindWaits { told: bool },
        /// The rule of a function type whose kind waits finds the kind
        /// and requires the hole to be it, through `Unify`.
        KindFound,
    }

    impl RuleValue for Scenario {
        fn id(self) -> ValueId {
            let word: u32 = match self {
                Scenario::Opens { told } => u32::from(told),
                Scenario::Unifies => 2,
                Scenario::Waits { told } => 3 + u32::from(told),
                Scenario::Freezes => 5,
                Scenario::KindWaits { told } => 6 + u32::from(told),
                Scenario::KindFound => 8,
            };
            word.id()
        }
        fn of(id: ValueId) -> Scenario {
            match u32::of(id) {
                0 => Scenario::Opens { told: false },
                1 => Scenario::Opens { told: true },
                2 => Scenario::Unifies,
                3 => Scenario::Waits { told: false },
                4 => Scenario::Waits { told: true },
                5 => Scenario::Freezes,
                6 => Scenario::KindWaits { told: false },
                7 => Scenario::KindWaits { told: true },
                _ => Scenario::KindFound,
            }
        }
    }

    impl Question for Scenario {
        /// The word of a term of the store that grows, or zero.
        type Answer = u32;
        type Owner = Testing;
        const BLOCK: bool = true;
        fn join(self, first: u32, second: u32) -> Option<u32> {
            (first == second).then_some(first)
        }
    }

    /// A reader of closed values, outside a run.
    fn reader<'w, 'b>(world: &'w World<'b>) -> Reader<'w, 'b, ()> {
        Reader::of(world, ReadUnder::closed(()))
    }

    /// The value of a closed term of the store that grows.
    #[rule]
    fn evaluated<'w, 'b>(term: Term, world: &'w World<'b>) -> Result<Value, Refusal> {
        let reader = reader(world);
        let (_, value) = waited(
            None,
            Budget::new(),
            move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(reader.in_run(region).evaluate(
                    Source::Written,
                    Instance::OWN,
                    Environment::EMPTY,
                    term,
                ))
            },
            world,
        )
        .await?;
        Ok(value.expect("a closed term of the store evaluates"))
    }

    #[rule]
    fn head_of<'w, 'b>(question: HeadOf, world: &'w World<'b>) -> Result<Valued, Refusal> {
        let reader = reader(world);
        let HeadOf(Valued(value)) = question;
        let (_, head) = waited(
            None,
            Budget::new(),
            move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(reader.in_run(region).weak_head(value))
            },
            world,
        )
        .await?;
        Ok(Valued(head.expect("a weak head is read")))
    }

    #[rule]
    fn converts<'w, 'b>(question: Converts, world: &'w World<'b>) -> Result<bool, Refusal> {
        let reader = reader(world);
        let Converts(Valued(left), Valued(right)) = question;
        let (_, same) = waited(
            None,
            Budget::new(),
            move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(reader.in_run(region).compare(
                    0,
                    left,
                    right,
                    crate::convert::Comparison::Same,
                ))
            },
            world,
        )
        .await?;
        Ok(same.expect("a test comparison answers"))
    }

    /// The test's rule for `Unify`: a hole on either side is told the
    /// term `Type`, and a kind hole the kind of the other side.
    #[rule]
    fn unify_by_telling<'w, 'b>(question: Unify, world: &'w World<'b>) -> Result<(), Refusal> {
        let pair = world.unified(question);
        let sort = world.store.written.sort(None, None);
        let (left, right) = pair.subject;
        for index in luminus_rules::indices(0..2) {
            let [one, other] = [[left, right][index], [left, right][1 - index]];
            match (world.store.node(one), world.store.node(other)) {
                (
                    Node::Waits {
                        head: Head::Hole { cell, .. },
                        ..
                    },
                    _,
                ) => fill(cell, HoleTerm(sort)).await,
                (
                    Node::Waits {
                        head: Head::KindHole { cell, .. },
                        ..
                    },
                    Node::FunctionType { kind, .. } | Node::Function { kind, .. },
                ) => fill(cell, KindTold(kind)).await,
                _ => {}
            }
        }
        Ok(())
    }

    /// The question a comparison places its faults at: the type of the
    /// one member of the block in work.
    fn placed(world: &World<'_>) -> Asked {
        let member = luminus_terms::Member::of_index(0);
        let declaration = luminus_terms::Read::declaration(world.block, member)
            .expect("the block in work declares one member");
        Asked {
            term: declaration.type_(),
            source: Source::Work,
            context: Context::EMPTY,
            expected: None,
            member,
            clock: Clock::FINISHED,
            standing: Standing::Erased,
        }
    }

    #[rule]
    fn scenario<'w, 'b>(question: Scenario, world: &'w World<'b>) -> Result<u32, Refusal> {
        let written = &world.store.written;
        let cell: Cell = hole().await;
        let sort = written.sort(None, None);
        let told = HoleTerm(sort);
        match question {
            Scenario::Opens { told: telling } => {
                // `(function (x: Type) => ?h)(Type)`, `?h` of the scope of
                // `x`, told `x`.
                let mention = written.unknown(1, cell, &[0]).expect("under its binder");
                let function = written.function(Kind::Runs, &[binder(sort)], mention);
                let applied = written.application(function, &[sort]);
                let value = evaluated(applied, world).await?;
                let Node::Waits {
                    head: Head::Hole { scope, .. },
                    ..
                } = world.store.node(value)
                else {
                    panic!("a mention of a hole waits on it");
                };
                let type_ = evaluated(sort, world).await?;
                assert_eq!(world.store.environment_values(scope), [type_]);
                require(HeadOf(Valued(value)), &[], Valued(type_)).await;
                if telling {
                    fill(
                        cell,
                        HoleTerm(written.variable(1, 0).expect("under its binder")),
                    )
                    .await;
                }
                Ok(0)
            }
            Scenario::Unifies => {
                let value =
                    evaluated(written.unknown(0, cell, &[]).expect("closed"), world).await?;
                let type_ = evaluated(sort, world).await?;
                let at = placed(world);
                require_that(world.same_as(at, (Context::EMPTY, value, type_))).await;
                require(Converts(Valued(value), Valued(type_)), &[], true).await;
                Ok(0)
            }
            Scenario::Waits { told: telling } => {
                let value =
                    evaluated(written.unknown(0, cell, &[]).expect("closed"), world).await?;
                let type_ = evaluated(sort, world).await?;
                require(Converts(Valued(value), Valued(type_)), &[], true).await;
                if telling {
                    fill(cell, told).await;
                }
                Ok(0)
            }
            Scenario::KindWaits { told: telling } => {
                // `function (x: Type) -> Type`, its kind `?k`, against the
                // one that runs.
                let waits = written.function_type(Kinded::Waits(cell), &[binder(sort)], sort);
                let value = evaluated(waits, world).await?;
                let Node::Waits {
                    head: Head::KindHole { closure, .. },
                    ..
                } = world.store.node(value)
                else {
                    panic!("a function type whose kind waits waits on its hole");
                };
                assert!(world.mentions_hole(value));
                let runs = world.store.value(Node::FunctionType {
                    kind: Kind::Runs,
                    closure,
                });
                require(Converts(Valued(value), Valued(runs)), &[], true).await;
                if telling {
                    fill(cell, KindTold(Kind::Runs)).await;
                }
                Ok(0)
            }
            Scenario::KindFound => {
                // `function (x: Type) -> Type`, its kind `?k`, is a type
                // whose result is a type: erased.
                let waits = written.function_type(Kinded::Waits(cell), &[binder(sort)], sort);
                let asked = Asked {
                    term: waits,
                    source: Source::Written,
                    ..placed(world)
                };
                ask(world.infer(asked)).await?;
                let KindTold(kind) =
                    final_value::<KindTold>(luminus_rules::FactRef::Made(cell)).await;
                assert_eq!(kind, Kind::Erased);
                Ok(0)
            }
            Scenario::Freezes => {
                // `function (A: Type, x: A) -> ?h`, `?h` of the scope of
                // `A`, read under `x`, told `A`.
                let a = written.variable(1, 0).expect("under its binder");
                let mention = written.unknown(2, cell, &[1]).expect("under its binders");
                let type_ = written.function_type(Kind::Runs, &[binder(sort), binder(a)], mention);
                fill(cell, HoleTerm(a)).await;
                let HoleTerm(stands) =
                    final_value::<HoleTerm>(luminus_rules::FactRef::Made(cell)).await;
                assert_eq!(stands, a);
                Ok(type_.structure())
            }
        }
    }

    /// A block of one declared member, `Type`.
    fn block() -> luminus_terms::Block {
        let mut builder = TermBuilder::new();
        let member = builder.reserve();
        let sort = builder.sort(Some(Class::Free), None);
        builder.external(member, sort);
        builder.freeze().expect("a block of one member")
    }

    /// What the try of `scenario` answers, with the rules of the checker
    /// and `language`'s.
    fn run<'w, 'b: 'w, R: Rules<'w, World<'b>>>(
        language: R,
        world: &'w World<'b>,
        scenario: Scenario,
    ) -> Option<Result<u32, Refusal>> {
        let mut machine = Machine::conduct(language, world, &[asked(scenario)]);
        let ending = machine.run(1 << 20);
        assert!(!matches!(ending, Ending::Faulted), "{:?}", machine.fault());
        machine
            .verdict(asked(scenario))
            .map(|answer| answer.map(u32::of))
    }

    fn tested<'w, 'b: 'w>() -> impl Rules<'w, World<'b>> {
        crate::language()
            .feature::<Testing, _>(|feature| feature.block(scenario).rule(head_of).rule(converts))
    }

    fn told(world: &World<'_>, scenario: Scenario) -> Option<Result<u32, Refusal>> {
        run(tested(), world, scenario)
    }

    fn told_with_unify(world: &World<'_>, scenario: Scenario) -> Option<Result<u32, Refusal>> {
        let language = tested().feature::<Conversion, _>(|feature| feature.rule(unify_by_telling));
        run(language, world, scenario)
    }

    #[test]
    fn a_value_waits_on_a_hole_until_it_is_told() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(told(&world, Scenario::Opens { told: true }), Some(Ok(0)));
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(
            told(&world, Scenario::Opens { told: false }),
            Some(Ok(_))
        ));
    }

    #[test]
    fn conversion_that_meets_a_hole_requires_unify() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(told_with_unify(&world, Scenario::Unifies), Some(Ok(0)));
        // The checker gives `Unify` no rule.
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(told(&world, Scenario::Unifies), Some(Ok(_))));
    }

    #[test]
    fn a_test_comparison_waits_on_a_hole() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(told(&world, Scenario::Waits { told: true }), Some(Ok(0)));
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(
            told(&world, Scenario::Waits { told: false }),
            Some(Ok(_))
        ));
    }

    #[test]
    fn a_kind_that_waits_on_a_hole_opens_once_it_is_told() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(
            told(&world, Scenario::KindWaits { told: true }),
            Some(Ok(0))
        );
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(
            told(&world, Scenario::KindWaits { told: false }),
            Some(Ok(_))
        ));
    }

    #[test]
    fn a_function_type_requires_its_kind_hole_to_be_the_kind_it_finds() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(told_with_unify(&world, Scenario::KindFound), Some(Ok(0)));
        // The checker gives `Unify` no rule.
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(told(&world, Scenario::KindFound), Some(Ok(_))));
    }

    #[test]
    fn a_term_with_a_hole_is_frozen_with_the_hole_read_through() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        let Some(Ok(word)) = told(&world, Scenario::Freezes) else {
            panic!("the try gives back its term");
        };
        let written = &world.store.written;
        let type_ = luminus_terms::GrowingTerms::<Cell>::term_of(word).expect("a term");
        let Form::FunctionType { result, .. } = written.form(type_) else {
            panic!("a function type");
        };
        let Form::Unknown { unknown: cell, .. } = written.form(result) else {
            panic!("a hole");
        };
        let a = written.variable(1, 0).expect("under its binder");
        let freeze = |type_: Term, mut builder: TermBuilder| {
            let member = builder.reserve();
            builder.external(member, type_);
            builder.freeze().expect("a block").shape()
        };
        let mut builder = TermBuilder::new();
        let frozen = written
            .write_into(
                &mut builder,
                type_,
                &mut |hole| (hole == cell).then_some(a),
                &mut |_| None,
            )
            .expect("the hole is told");
        let mut direct = TermBuilder::new();
        let sort = direct.sort(None, None);
        let a = direct.bind();
        let a_type = direct.variable(a);
        let x = direct.bind();
        let result = direct.variable(a);
        let expected = direct.function_type(
            Kind::Runs,
            &[(a, binder(sort)), (x, binder(a_type))],
            result,
        );
        assert!(freeze(frozen, builder) == freeze(expected, direct));
    }
}
