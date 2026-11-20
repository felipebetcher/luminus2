//! Conversion as the rules ask it (`language/theory.md`, Conversion and
//! equality): that a type fits where another is asked (`fits`), that two
//! values are one (`same`), and what the comparison needs.
//!
//! The comparison (`convert.rs`) says the facts about levels it needs
//! (`Need`): a fact `lower <= upper`, and two mentions of one member that
//! are one. The rule that compared asks that they hold (`Holds`), named by
//! the term that needs them, so no rule can compare and drop them, and
//! tells them to the block's table, which holds every fact told or
//! refuses the block once its rules end (`table.rs`). No need is searched.
//!
//! A comparison that waits on answers not given yet (a layout, a
//! property of a type: `waiting.rs`) is taken up where it stopped once
//! each is asked (`Comparing`).
//!
//! Time: one comparison, then a fact told for each need.

use luminus_rules::{Feature, Question, Refusal, Value, ValueId, ask, rule};
use luminus_structures::{Boxed, Id};

use crate::World;
use crate::convert::{Comparison, Converting, Levels, Need, Residual, Same};
use crate::features::{Here, computed};
use crate::values::Value as Valued;
use crate::waiting::{Budget, Work};
use crate::world::{Asked, Context, Wrong};

pub struct Conversion;
impl Feature for Conversion {}

/// That the needs hold, as the question of a term needs them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Holds(Id<Asked>, Id<Box<[Need]>>);

impl Value for Holds {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()) | u64::from(self.1.word()) << 32)
    }
    fn of(id: ValueId) -> Holds {
        Holds(
            Id::from_word(id.0 as u32).expect("a question"),
            Id::from_word((id.0 >> 32) as u32).expect("a list of needs"),
        )
    }
}

impl Question for Holds {
    type Answer = ();
    type Owner = Conversion;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// The needs of a comparison that holds, kept once; none where it
/// needs nothing.
type Needs = Option<Id<Box<[Need]>>>;

/// That the needs `needs`, which the question `asked` needs, hold.
#[rule]
fn require<'b>(asked: Asked, needs: Needs, world: &World<'b>) -> Result<(), Refusal> {
    let Some(needs) = needs else {
        return Ok(());
    };
    ask(Holds(world.asked.intern(asked), needs)).await
}

/// That `found` fits where `expected` is asked, at `context`, and what
/// that needs.
#[rule]
pub(crate) fn fits<'b>(
    asked: Asked,
    (context, found, expected): (Context, Valued, Valued),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let needs = compared(asked, (context, found, expected, Comparison::Fits), world).await?;
    require(asked, needs, world).await
}

/// That `found` is `expected`, at `context`, and what that needs.
#[rule]
pub(crate) fn same<'b>(
    asked: Asked,
    (context, found, expected): (Context, Valued, Valued),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let needs = compared(asked, (context, found, expected, Comparison::Same), world).await?;
    require(asked, needs, world).await
}

/// What the comparison of `found` with `expected` at `context` needs,
/// where it holds: one step of the rule (`waiting.rs`, `settled`), whose
/// state is where the comparison stands. A comparison that waits on
/// answers the rule holds no reply to is taken up where it stopped once
/// the step is taken again with them (`Comparing`).
#[rule]
fn compared<'b>(
    asked: Asked,
    (context, found, expected, comparison): (Context, Valued, Valued, Comparison),
    world: &World<'b>,
) -> Result<Needs, Refusal> {
    let here = Here::new(world, asked);
    let reader = here.reader_in(context);
    let depth = world.depth(context);
    // Where the comparison stands after the last step; none before the
    // first. Each step reads it and keeps where it stands after.
    let mut kept: Option<Boxed<Comparing>> = None;
    let step = move |work: &mut Work<'_>| {
        let mut comparing = match kept {
            None => {
                let mut converting = Converting::new(reader, Levels::Told);
                let same = converting.same(work, depth, found, expected, comparison)?;
                let needs = converting.needs();
                Comparing::Resolving(Vec::new(), Residual::of_same(same, needs))
            }
            Some(kept) => kept.read(world).clone(),
        };
        let resolved = comparing.resolve(world, work);
        kept = Some(Boxed::new(comparing, world));
        resolved
    };
    let (_, holds) = computed(asked, Budget::new(), step, world).await?;
    let needs = holds.ok_or_else(|| {
        here.refuse(Wrong::Mismatch {
            found: Some(found),
            expected,
        })
    })?;
    Ok((!needs.is_empty()).then(|| world.needs.intern(needs.into())))
}

/// Where a comparison stands: being taken up where it waits (the lists
/// of parts being read, each with whether every part or the first that
/// holds gives the answer, the part read, and the needs so far; and the
/// part to read next), or ended with what it needs where it holds.
#[derive(Clone)]
enum Comparing {
    Resolving(Vec<(Vec<Residual>, bool, usize, Vec<Need>)>, Residual),
    Ended(Option<Vec<Need>>),
}

impl Comparing {
    /// The comparison read on from where it stands, as far as the
    /// replies the rule holds go: each comparison that stopped is taken
    /// up where it stopped (`convert.rs`, `Stopped`). What it needs where
    /// it ended, none where it does not hold; where it waits on a
    /// question, the work wants it, and what this gives is not read.
    fn resolve(
        &mut self,
        world: &World<'_>,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Need>>, Wrong> {
        loop {
            let (frames, next) = match self {
                Comparing::Ended(holds) => return Ok(holds.clone()),
                Comparing::Resolving(frames, next) => (frames, next),
            };
            let (same, needs) = match next.clone() {
                Residual::Needs(needs) => (Same::Yes, needs),
                Residual::All(parts) if parts.is_empty() => (Same::Yes, Vec::new()),
                Residual::Any(parts) if parts.is_empty() => (Same::No, Vec::new()),
                Residual::All(parts) => {
                    *next = parts[0].clone();
                    frames.push((parts, true, 0, Vec::new()));
                    continue;
                }
                Residual::Any(parts) => {
                    *next = parts[0].clone();
                    frames.push((parts, false, 0, Vec::new()));
                    continue;
                }
                Residual::Stopped(stopped) => {
                    let waited = work.waited();
                    let (same, needs) = stopped.resume(world, work);
                    // Still waiting: the step is taken again with the reply.
                    if work.waited() != waited {
                        if let Ok(Same::Waits(residual)) = same {
                            *next = residual;
                        }
                        return Ok(None);
                    }
                    (same?, needs)
                }
                Residual::Rest(rest) => {
                    let waited = work.waited();
                    let (same, needs) = rest.resume(world, work);
                    if work.waited() != waited {
                        if let Ok(Same::Waits(residual)) = same {
                            *next = residual;
                        }
                        return Ok(None);
                    }
                    (same?, needs)
                }
            };
            let mut answer = match same {
                Same::Yes => Some(needs),
                Same::No => None,
                Same::Waits(residual) => {
                    *next = residual;
                    continue;
                }
            };
            // The answer handed up to the lists it is a part of.
            loop {
                let Some((parts, every, at, needs)) = frames.last_mut() else {
                    *self = Comparing::Ended(answer.clone());
                    return Ok(answer);
                };
                match (answer, *every) {
                    (Some(part), true) => {
                        needs.extend(part);
                        *at += 1;
                        if let Some(part) = parts.get(*at) {
                            *next = part.clone();
                            break;
                        }
                        answer = Some(std::mem::take(needs));
                    }
                    (None, false) => {
                        *at += 1;
                        if let Some(part) = parts.get(*at) {
                            *next = part.clone();
                            break;
                        }
                        answer = None;
                    }
                    (holds, _) => answer = holds,
                }
                frames.pop();
            }
        }
    }
}

#[rule]
pub(crate) fn holds<'b>(question: Holds, world: &World<'b>) -> Result<(), Refusal> {
    let asked = world.asked(question.0);
    for need in world.needs.get(question.1).iter() {
        match *need {
            Need::Level(fact) => world.tell_at_most(asked, fact),
            Need::One {
                global,
                left,
                right,
                kind,
            } => world.tell_one(asked, (global, left, right, kind)),
        }
    }
    Ok(())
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
