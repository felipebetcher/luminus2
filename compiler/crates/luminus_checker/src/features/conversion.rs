//! Conversion as the rules ask it (`language/theory.md`, Conversion and
//! equality): that a type fits where another is asked (`fits_where`), that
//! two values are one (`same_as`), and what the comparison needs.
//!
//! A comparison is a computation its caller requires (`require_that`), as
//! it requires the question that a type fits its class (`properties`,
//! `Fits`): a mismatch is a conflict of the attempt, which no rule sees.
//! It runs in place, on its caller's frame, and nothing of it is kept for
//! another caller. The refusal the comparison gave stays in the engine's
//! log, and is the block's fault (`lib.rs`, `met`). A rule
//! that tests whether two values are one compares in place
//! (`convert.rs`), and reads the answer.
//!
//! The comparison (`convert.rs`) says the facts about levels it needs
//! (`Need`): a fact `lower <= upper`, and two mentions of one member that
//! are one. The rule that compared tells them to the block, named by the
//! term that needs them, so no rule can compare and drop them: a fact of
//! the engine (`table.rs`, `LevelsTold`), which the block's table holds
//! or refuses. No need is searched.
//!
//! A comparison that meets a hole whose head it did not read needs the
//! two values it met there to compare as it compared there (`holes.rs`):
//! the rule requires the question `Unify` of each such pair, with all it
//! was read under and the mode, `Fits` or `Same`. The
//! checker gives `Unify` no rule: a block of finished terms never asks
//! it, and whoever writes terms with holes answers it.
//!
//! Time: one comparison, then one tell of what it needs and one
//! requirement for each pair it met at a hole.

use luminus_rules::Root;
use luminus_rules::{
    Array, Feature, Question, Refusal, Rule, Value as RuleValue, ValueId, indices, require, rule,
    waits,
};
use luminus_structures::Handle;
use luminus_terms::Member;

use crate::World;
use crate::convert::{Comparing, Comparison, Levels, Need};
use crate::evaluate::Reader;
use crate::features::Here;
use crate::holes::Holes;
use crate::table::ToldSet;
use crate::values::{ReadUnder, Value as Valued};
use crate::waiting::{Budget, waited};
use crate::world::{Asked, Context, Wrong};

/// Tells the block what a comparison needs of its levels, where it needs
/// anything.
#[rule]
fn tell<'w, 'b>(told: Option<ToldSet>, world: &'w World<'b>) -> Result<(), Refusal> {
    if let Some(told) = told {
        world.tell_levels(told).await;
    }
    Ok(())
}

pub struct Conversion;
impl Feature for Conversion {}

impl World<'_> {
    /// That `found` fits where `expected` is asked, at `context`: a
    /// computation its caller requires (`require_that`).
    pub fn fits_where<'w>(
        &'w self,
        at: Asked,
        (context, found, expected): (Context, Valued, Valued),
    ) -> impl Rule<()> + 'w {
        compare(at, (context, found, expected, Comparison::Fits), self)
    }

    /// That `found` is `expected`, at `context`: a computation its caller
    /// requires (`require_that`).
    pub fn same_as<'w>(
        &'w self,
        at: Asked,
        (context, found, expected): (Context, Valued, Valued),
    ) -> impl Rule<()> + 'w {
        compare(at, (context, found, expected, Comparison::Same), self)
    }
}

/// That two values compare as a comparison compared where it met them,
/// one at least a hole whose head it did not read (`holes.rs`): what a
/// comparison that meets a hole requires. Its mode is the comparison's
/// there: where it is `Fits`, the left fits where the right is asked.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Unify(Handle<(ReadUnder<(Valued, Valued)>, Member, Comparison)>);

impl RuleValue for Unify {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Unify {
        Unify(Handle::of(id))
    }
}

impl Question for Unify {
    type Answer = ();
    type Owner = Conversion;
    const REQUIRED: bool = true;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

impl World<'_> {
    /// That two values compare as `comparison`, read under all `pair` is
    /// read under, where a question of `member` compared them.
    pub(crate) fn unify(
        &self,
        pair: ReadUnder<(Valued, Valued)>,
        member: Member,
        comparison: Comparison,
    ) -> Unify {
        Unify(self.unifies.intern((pair, member, comparison)))
    }

    /// The two values a `Unify` asks to be one, with all they are read
    /// under.
    pub fn unified(&self, question: Unify) -> ReadUnder<(Valued, Valued)> {
        self.unifies.get(question.0).0
    }

    /// The two values a `Unify` asks to be one.
    pub fn unified_sides(&self, question: Unify) -> (Valued, Valued) {
        self.unifies.get(question.0).0.subject
    }

    /// The member whose question compared the two values: a fact of the
    /// levels the pair needs names it.
    pub fn unify_member(&self, question: Unify) -> Member {
        self.unifies.get(question.0).1
    }

    /// How the two values a `Unify` asks of compare.
    pub fn unify_comparison(&self, question: Unify) -> Comparison {
        self.unifies.get(question.0).2
    }
}

/// The two sides of a `Unify`, `left` and `right`, where both have a head
/// now, as they read with the holes known told read through: compared
/// again as the comparison that required it compared there, `Fits` or
/// `Same`, and what that needs is told and required as there. The pair as
/// it was given would meet its hole again, and require this `Unify`
/// again.
#[rule]
pub fn unify_rigid<'w, 'b>(
    question: Unify,
    (left, right): (Valued, Valued),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let pair = world.unified(question);
    let member = world.unify_member(question);
    let comparison = world.unify_comparison(question);
    let reader = Reader::of(world, pair);
    let compared = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(held(
            reader.in_run(region),
            pair.depth,
            (left, right),
            comparison,
        ))
    };
    let (_, holds) = waited(None, Budget::new(), compared, world).await?;
    let needs = holds
        .map_err(|wrong| world.member_fault(member, wrong))?
        .ok_or_else(|| {
            world.member_fault(
                member,
                Wrong::Mismatch {
                    found: Some(left),
                    expected: right,
                },
            )
        })?;
    tell(world.told_of(member, needs.read(&world.kept)), world).await?;
    for index in indices(0..needs.read(&world.kept).len()) {
        if let Need::Unify(pair, comparison) = needs.read(&world.kept)[index] {
            require(world.unify(pair, member, comparison), &[], ()).await;
        }
    }
    Ok(())
}

/// That the comparison holds, and what that needs.
#[rule]
fn compare<'w, 'b>(
    asked: Asked,
    (context, found, expected, comparison): (Context, Valued, Valued, Comparison),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let needs = compared(asked, (context, found, expected, comparison), world).await?;
    tell(world.told_of(asked.member, needs.read(&world.kept)), world).await?;
    for index in indices(0..needs.read(&world.kept).len()) {
        if let Need::Unify(pair, comparison) = needs.read(&world.kept)[index] {
            require(world.unify(pair, asked.member, comparison), &[], ()).await;
        }
    }
    Ok(())
}

/// What the comparison of `found` with `expected` at `context` needs,
/// where it holds: a run that waits in place (`waiting.rs`, `waited`).
#[rule]
fn compared<'w, 'b>(
    asked: Asked,
    (context, found, expected, comparison): (Context, Valued, Valued, Comparison),
    world: &'w World<'b>,
) -> Result<Array<Need>, Refusal> {
    let here = Here::new(world, asked);
    let reader = here.reader_in(context);
    let depth = world.depth(context);
    let compared = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(held(
            reader.in_run(region),
            depth,
            (found, expected),
            comparison,
        ))
    };
    let (_, holds) = waited(Some(asked), Budget::new(), compared, world).await?;
    let holds = holds.map_err(|wrong| world.fault(asked, wrong))?;
    holds.ok_or_else(|| {
        here.refuse(Wrong::Mismatch {
            found: Some(found),
            expected,
        })
    })
}

/// What the comparison of `found` with `expected` needs, where it holds.
#[waits]
fn held<'w, 'b>(
    reader: Reader<'w, 'b>,
    depth: u32,
    (found, expected): (Valued, Valued),
    comparison: Comparison,
) -> Result<Option<Array<Need>>, Wrong> {
    Comparing::new(reader, Levels::Told, Holes::Require)
        .same(Array::new(), &[], depth, (found, expected), comparison)
        .await
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use luminus_terms::{
        Binder, Block, Class, Default, Kind, Known, Member, Target, Term, TermBuilder,
    };

    use crate::known_blocks::{equal, proposition};
    use crate::world::Wrong;
    use crate::{Verdict, admit};

    fn binder(type_: Term, mark: Option<Class>) -> Binder {
        Binder {
            type_,
            name: None,
            mark,
            constant: false,
            default: Default::Written,
        }
    }

    /// A block of a `free type` `Word` and a function that gives its
    /// argument `f: function (a: Word) -> Word` back where `function (a:
    /// MARK Word) -> Word` is asked: conversion compares the two types.
    fn given_back(mark: Option<Class>) -> Block {
        let mut builder = TermBuilder::new();
        let [word, given] = std::array::from_fn(|_| builder.reserve());
        let free = builder.sort(Some(Class::Free), None);
        builder.former(word, free, 0, None);
        let arrow = |builder: &mut TermBuilder, mark| {
            let word_type = builder.mention(Target::Own(word), None);
            let argument = builder.bind();
            let result = builder.mention(Target::Own(word), None);
            builder.function_type(Kind::Runs, &[(argument, binder(word_type, mark))], result)
        };
        let taken = arrow(&mut builder, None);
        let function = builder.bind();
        let asked = arrow(&mut builder, mark);
        let type_ = builder.function_type(Kind::Erased, &[(function, binder(taken, None))], asked);
        let taken = arrow(&mut builder, None);
        let function = builder.bind();
        let body = builder.variable(function);
        let body = builder.function(Kind::Erased, &[(function, binder(taken, None))], body);
        builder.define(given, type_, body);
        builder.close_cycle(&[(given, &[], Box::default())]);
        builder.freeze().unwrap()
    }

    fn mismatched(verdict: &Verdict) -> bool {
        matches!(verdict, Verdict::Refused(fault) if matches!(fault.wrong, Wrong::Mismatch { .. }))
    }

    #[test]
    fn a_mark_that_holds_the_value_otherwise_is_another_type() {
        let verdict = admit(&given_back(Some(Class::Ghost)));
        assert!(mismatched(&verdict), "{verdict:?}");
    }

    #[test]
    fn a_mark_that_changes_nothing_is_the_same_type() {
        assert_eq!(admit(&given_back(None)), Verdict::Admitted);
        assert_eq!(admit(&given_back(Some(Class::Free))), Verdict::Admitted);
    }

    /// A block that imports `Equal` and `Empty` and declares a `free
    /// type` `Word`: the builder, `Equal`, `Empty` and `Word`.
    fn with_equal() -> (TermBuilder, Target, Target, Member) {
        let unit = proposition(1, Known::Unit);
        let empty = proposition(0, Known::Empty);
        let (equal_block, equal_former) = equal(&unit, &empty);
        let mut builder = TermBuilder::new();
        let equal = builder.import(&Arc::new(equal_block), equal_former);
        let empty = builder.import(&empty.0, empty.1);
        let word = builder.reserve();
        let free = builder.sort(Some(Class::Free), None);
        builder.former(word, free, 0, None);
        (builder, equal, empty, word)
    }

    /// `function (x: MARK Word) -> Word`.
    fn arrow(builder: &mut TermBuilder, word: Member, mark: Option<Class>) -> Term {
        let word_type = builder.mention(Target::Own(word), None);
        let argument = builder.bind();
        let result = builder.mention(Target::Own(word), None);
        builder.function_type(Kind::Runs, &[(argument, binder(word_type, mark))], result)
    }

    /// `function (B: Type, p: Equal(Type, function (x: MARK Word) ->
    /// Word, B), f: function (x: Word) -> Word) -> B`, defined as the cast
    /// of `f` from `function (x: Word) -> Word` to `B` along `p`.
    fn cast_along(mark: Option<Class>) -> Block {
        let (mut builder, equal, _, word) = with_equal();
        let given = builder.reserve();
        let site = builder.site();
        let binders = |builder: &mut TermBuilder| {
            let types = builder.sort(None, Some(site));
            let to = builder.bind();
            let mentioned = builder.site();
            let equal = builder.mention(equal, Some(mentioned));
            let of = builder.sort(None, Some(site));
            let from = arrow(builder, word, mark);
            let to_type = builder.variable(to);
            let proved = builder.application(equal, &[of, from, to_type]);
            let proof = builder.bind();
            let taken = arrow(builder, word, None);
            let value = builder.bind();
            [
                (to, binder(types, None)),
                (proof, binder(proved, None)),
                (value, binder(taken, None)),
            ]
        };
        let declared = binders(&mut builder);
        let result = builder.variable(declared[0].0);
        let type_ = builder.function_type(Kind::Erased, &declared, result);
        let written = binders(&mut builder);
        let from = arrow(&mut builder, word, None);
        let [to, proof, value] = written.map(|(variable, _)| builder.variable(variable));
        let body = builder.cast(from, to, proof, value);
        let body = builder.function(Kind::Erased, &written, body);
        builder.define(given, type_, body);
        builder.close_cycle(&[(given, &[], Box::default())]);
        builder.freeze().unwrap()
    }

    /// A proof that the type of a function is one with a mark that
    /// changes nothing is a proof that a function type is itself: the
    /// cast along it is admitted. Where the mark holds the value
    /// otherwise, the two types are not one.
    #[test]
    fn a_cast_reads_marks_by_the_class_of_their_type() {
        assert_eq!(admit(&cast_along(Some(Class::Free))), Verdict::Admitted);
        assert_eq!(admit(&cast_along(None)), Verdict::Admitted);
        let verdict = admit(&cast_along(Some(Class::Ghost)));
        assert!(mismatched(&verdict), "{verdict:?}");
    }

    /// `function (p: Equal(Type, function (x: MARK Word) -> Word,
    /// function (x: Word) -> Word)) -> Empty`, defined as `p`.
    fn apart(mark: Option<Class>) -> Block {
        let (mut builder, equal, empty, word) = with_equal();
        let absurd = builder.reserve();
        let site = builder.site();
        let binders = |builder: &mut TermBuilder| {
            let mentioned = builder.site();
            let equal = builder.mention(equal, Some(mentioned));
            let of = builder.sort(None, Some(site));
            let left = arrow(builder, word, mark);
            let right = arrow(builder, word, None);
            let proved = builder.application(equal, &[of, left, right]);
            [(builder.bind(), binder(proved, None))]
        };
        let declared = binders(&mut builder);
        let result = builder.mention(empty, None);
        let type_ = builder.function_type(Kind::Erased, &declared, result);
        let written = binders(&mut builder);
        let body = builder.variable(written[0].0);
        let body = builder.function(Kind::Erased, &written, body);
        builder.define(absurd, type_, body);
        builder.close_cycle(&[(absurd, &[], Box::default())]);
        builder.freeze().unwrap()
    }

    /// Two function types whose marks hold the values of a binder apart
    /// are equal by `Empty`; where the marks change nothing, by the
    /// equalities of their parts, which is no `Empty`.
    #[test]
    fn an_equality_of_function_types_reads_marks_by_the_class_of_their_type() {
        assert_eq!(admit(&apart(Some(Class::Ghost))), Verdict::Admitted);
        let verdict = admit(&apart(Some(Class::Free)));
        assert!(mismatched(&verdict), "{verdict:?}");
    }

    /// `type Packed { Pack(T: free Type) }` and `function (s: Packed, y:
    /// match s { .Pack(T) => function (x: MARK T) -> T }) -> match s {
    /// .Pack(T) => function (x: T) -> T }`, defined as `y`.
    fn under_a_branch(mark: Option<Class>) -> Block {
        let mut builder = TermBuilder::new();
        let [packed, pack, given] = std::array::from_fn(|_| builder.reserve());
        let (small, large) = (builder.site(), builder.site());
        let sort = builder.sort(None, Some(large));
        builder.former(packed, sort, 0, None);
        let field_type = builder.sort(Some(Class::Free), Some(small));
        let field = builder.bind();
        let result = builder.mention(Target::Own(packed), None);
        let type_ =
            builder.function_type(Kind::Erased, &[(field, binder(field_type, None))], result);
        builder.constructor(pack, packed, type_);
        // `match s { .Pack(T) => function (x: MARK T) -> T }`.
        let matched = |builder: &mut TermBuilder, scrutinee, mark| {
            let motive_sort = builder.sort(None, Some(small));
            let motive = builder.bind();
            let motive = builder.branch(&[(motive, None)], motive_sort);
            let field = builder.bind();
            let argument_type = builder.variable(field);
            let argument = builder.bind();
            let result = builder.variable(field);
            let arrow = builder.function_type(
                Kind::Runs,
                &[(argument, binder(argument_type, mark))],
                result,
            );
            let branch = builder.branch(&[(field, None)], arrow);
            let scrutinee = builder.variable(scrutinee);
            builder.match_(scrutinee, motive, &[(0, branch)], None)
        };
        let binders = |builder: &mut TermBuilder| {
            let packed_type = builder.mention(Target::Own(packed), None);
            let scrutinee = builder.bind();
            let taken = matched(builder, scrutinee, mark);
            let value = builder.bind();
            [
                (scrutinee, binder(packed_type, None)),
                (value, binder(taken, None)),
            ]
        };
        let declared = binders(&mut builder);
        let result = matched(&mut builder, declared[0].0, None);
        let type_ = builder.function_type(Kind::Erased, &declared, result);
        let written = binders(&mut builder);
        let body = builder.variable(written[1].0);
        let body = builder.function(Kind::Erased, &written, body);
        builder.define(given, type_, body);
        builder.close_cycle(&[(given, &[], Box::default())]);
        builder.freeze().unwrap()
    }

    /// Two `match`es on one value are compared branch by branch, each
    /// under its fields bound with their types, so the class of a type a
    /// field is reads there: `T: free Type` takes `free` as no mark.
    #[test]
    fn marks_under_a_branch_read_the_class_of_a_field() {
        assert_eq!(admit(&under_a_branch(None)), Verdict::Admitted);
        assert_eq!(admit(&under_a_branch(Some(Class::Free))), Verdict::Admitted);
        let verdict = admit(&under_a_branch(Some(Class::Ghost)));
        assert!(mismatched(&verdict), "{verdict:?}");
    }
}
