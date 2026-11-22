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
//!   neither mentions a hole (`mentions_hole`), so that shortcut never
//!   decides one.
//!
//! Time: O(the values of a hole's scope and the variables between the
//! outermost one its mention names and the mention) to read one where it
//! is mentioned; `mentions_hole` O(the parts of a value) once for each
//! value, kept. Space: one entry for each value asked.

use luminus_rules::{Cell, Value as RuleValue, ValueId, waits};
use luminus_structures::Filled;
use luminus_terms::{Form, GrowingTerms, Renaming, Term};

use crate::World;
use crate::evaluate::Reader;
use crate::values::{
    Closure, Elimination, Environment, Family, Head, Instance, Node, Source, Spine, Value,
};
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

/// Whether each value mentions a hole, kept once asked.
#[derive(Default)]
pub(crate) struct Mentions {
    values: Filled<Value, bool>,
    terms: Filled<Term, bool>,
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
}

impl World<'_> {
    /// Whether `value` mentions a hole: at a head, in a value it holds,
    /// or in a term of the store that grows it reads. One loop over the
    /// parts still to read; kept for each value asked.
    pub(crate) fn mentions_hole(&self, value: Value) -> bool {
        let mentions = &self.hole_mentions;
        if let Some(found) = mentions.values.get(&value) {
            return found;
        }
        let store = &self.store;
        let mut values = vec![value];
        let mut closures: Vec<Closure> = Vec::new();
        let found = 'found: loop {
            if let Some(closure) = closures.pop() {
                if closure.source == Source::Written && self.term_mentions_hole(closure.term) {
                    break 'found true;
                }
                values.extend(store.environment_values(closure.environment));
                continue;
            }
            let Some(at) = values.pop() else {
                break 'found false;
            };
            if let Some(found) = mentions.values.get(&at) {
                if found {
                    break 'found true;
                }
                continue;
            }
            match store.node(at) {
                Node::Sort { .. } | Node::Natural { .. } => {}
                Node::FunctionType { closure, .. }
                | Node::Function { closure, .. }
                | Node::TupleType(closure) => closures.push(closure),
                Node::Tuple(parts)
                | Node::Rigid {
                    arguments: parts, ..
                } => {
                    values.extend_from_slice(store.list(parts));
                }
                Node::Proof { proposition } => values.push(proposition),
                Node::Ap {
                    family,
                    left,
                    right,
                } => values.extend([family, left, right]),
                Node::Family(family) => match store.family_of(family) {
                    Family::Binder { closure, given, .. } => {
                        closures.push(closure);
                        values.extend_from_slice(store.list(given));
                    }
                    Family::Pointwise {
                        closure,
                        left,
                        right,
                        ..
                    } => {
                        closures.push(closure);
                        values.extend([left, right]);
                    }
                    Family::Part {
                        sort, left, right, ..
                    } => {
                        values.push(sort);
                        for (closure, given) in [left, right] {
                            closures.push(closure);
                            values.extend_from_slice(store.list(given));
                        }
                    }
                },
                Node::Offset { rest, .. } => values.push(rest),
                Node::Allocated { call, .. } => values.push(call),
                Node::Word { type_, .. } => values.push(type_),
                Node::Waits { head, spine } => {
                    match head {
                        Head::Hole { .. } => break 'found true,
                        Head::Variable(_) | Head::Global(..) => {}
                        Head::Join(statement) => {
                            closures.push(store.statement_closure(statement).closure);
                        }
                        Head::Cast(cast) => values.extend([cast.from, cast.to, cast.value]),
                        Head::Repeated(closure) | Head::Moved(closure) => closures.push(closure),
                    }
                    for elimination in store.eliminations(spine) {
                        match elimination {
                            Elimination::Apply(arguments) => {
                                values.extend_from_slice(store.list(arguments));
                            }
                            Elimination::Project(_) => {}
                            Elimination::Field { type_, .. } => values.push(type_),
                            Elimination::Match(closure) => closures.push(closure),
                            Elimination::Take(statement) => {
                                closures.push(store.statement_closure(statement).closure);
                            }
                        }
                    }
                }
            }
        };
        mentions.values.fill(value, found);
        found
    }

    /// Whether a term of the store that grows mentions a hole. One loop
    /// over the parts still to read; kept for each term asked.
    fn term_mentions_hole(&self, term: Term) -> bool {
        let mentions = &self.hole_mentions;
        if let Some(found) = mentions.terms.get(&term) {
            return found;
        }
        let written = self.source(Source::Written);
        let mut pending = vec![term];
        let mut found = false;
        while let Some(at) = pending.pop() {
            let form = written.form(at);
            if let Form::Unknown { .. } = form {
                found = true;
                break;
            }
            form.parts(|branch| written.branch_form(branch), &mut |part, _| {
                pending.push(part);
            });
        }
        mentions.terms.fill(term, found);
        found
    }
}

#[cfg(test)]
mod tests {
    //! Terms with holes the test makes and tells, read by the checker:
    //! each test is a block question whose try runs it.

    use luminus_machine::{Ending, Machine};
    use luminus_rules::{
        Cell, Feature, Question, Refusal, Root, Rules, Value as RuleValue, ValueId, asked, fill,
        final_value, hole, require, require_that, rule,
    };
    use luminus_structures::Handle;
    use luminus_terms::{Binder, Class, Default, Form, Kind, Term, TermBuilder};

    use super::HoleTerm;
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
    }

    impl RuleValue for Scenario {
        fn id(self) -> ValueId {
            let word: u32 = match self {
                Scenario::Opens { told } => u32::from(told),
                Scenario::Unifies => 2,
                Scenario::Waits { told } => 3 + u32::from(told),
                Scenario::Freezes => 5,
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
                _ => Scenario::Freezes,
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
    /// term `Type`.
    #[rule]
    fn unify_by_telling<'w, 'b>(question: Unify, world: &'w World<'b>) -> Result<(), Refusal> {
        let pair = world.unified(question);
        let sort = world.written.sort(None, None);
        let (left, right) = pair.subject;
        for index in luminus_rules::indices(0..2) {
            if let Node::Waits {
                head: Head::Hole { cell, .. },
                ..
            } = world.store.node([left, right][index])
            {
                fill(cell, HoleTerm(sort)).await;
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
        let written = &world.written;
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
    fn a_term_with_a_hole_is_frozen_with_the_hole_read_through() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        let Some(Ok(word)) = told(&world, Scenario::Freezes) else {
            panic!("the try gives back its term");
        };
        let written = &world.written;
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
            .write_into(&mut builder, type_, &mut |hole| (hole == cell).then_some(a))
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
