//! The core on terms written by hand into the store that grows. Each test
//! of unification is an action a block's try posts, which makes holes,
//! requires two values to be one, reads what the holes were told, and
//! tells the block it ended (`Played`); the test of a block runs
//! `ElaborateBlock` with a function of the test's for `Elaborate`.

use luminus_checker::{Context, Scope, SolutionNode, Solved, Source, Value, Wrong, value_at};
use luminus_machine::{Ending, Machine};
use luminus_names::{Below, Header, Names, Program};
use luminus_rules::{
    Acting, Action, Array, Datum, Dictionary, Fact, Feature, Hole, PlacedNowhere, Question,
    Refusal, Rules, Single, attempt, final_value, owned, posed, post, require, settled_value, tell,
    tells, waits,
};
use luminus_terms::{Binder, Class, Default, Form, Kind, Member, Target, Term, TermBuilder};

use crate::forms::{At, Forms, at};
use crate::holes::{Elaborate, Stands, TypeOfHole, entry, made};
use crate::{Elaborating, Frame, Laid, Laying, Syntax, block_question, core};

/// The core with the term `node_term` gives for every node.
fn by_hand<'w, 'b: 'w>(
    node_term: fn(At<'b>, &Elaborating<'b>) -> Term,
) -> impl Rules<'w, Elaborating<'b>> {
    core().feature::<Forms, _>(move |forms| {
        forms.perform(
            move |action: Elaborate, acting: Acting, world: &'w Elaborating<'b>| {
                node_written(action, (acting, node_term), world)
            },
        )
    })
}

/// The term `node_term` gives for the node of `action`, written.
#[waits]
fn node_written<'w, 'b>(
    action: Elaborate,
    (acting, node_term): (Acting, fn(At<'b>, &Elaborating<'b>) -> Term),
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    crate::forms::written(at, node_term(at, world), acting, world).await
}

struct Testing;
impl Feature for Testing {}

/// What each test of unification does, as the try of a block: its case,
/// and the flag the case reads, where it reads one.
#[derive(
    Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere, luminus_rules::ContentOrder,
)]
struct Scenario {
    case: Case,
    flag: bool,
}

impl Scenario {
    /// A case that reads no flag.
    const fn of(case: Case) -> Scenario {
        Scenario { case, flag: false }
    }

    /// A case with its flag.
    const fn flagged(case: Case, flag: bool) -> Scenario {
        Scenario { case, flag }
    }
}

/// The cases of the tests of unification.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
enum Case {
    /// `?f(x) = x`: `?f` told `function (x: Type) => x`.
    Pattern,
    /// `?a[x0] = (?c[x0, x1], x0)`: `?c` pruned to a hole over `x0`.
    Prune,
    /// `?a[x0] = ?b[x0, x1]`: the deeper, `?b`, told `?a[x0]`.
    Deeper,
    /// `?a[x0] = ?b[x0]`: one scope, `?a` told the hole `?b`.
    OneScope,
    /// `?f(?g[x0]) = x0`: no pattern until `?g` is told `x0`, where the
    /// flag says so.
    Waits,
    /// `?f(?g[x0]) = x0`, then `?f` told `function (y: Type) => y` by
    /// another rule while `?g` stays open: `?g` told `x0`.
    FlexibleTold,
    /// `?f(?g[x0, x1], ?h[x0, x1]) = x0`, then `?g` told `x0` and `?h`
    /// `x1`: neither alone makes a pattern, and `?f` is told
    /// `function (a: Type, b: Type) => a`.
    SpineTold,
    /// `?a[x0] = (?c[x0, x1], x0)`, then in an attempt `?e[x0] = (?c[x0,
    /// x1], x0)`, which prunes `?c` again in another space.
    PruneAgain,
    /// `?a[x0] = x1`: `x1` escapes.
    Escapes,
    /// `?a[x0] = (?a[x0], x0)`: `?a` occurs in what it would be.
    Occurs,
    /// `?a` told `Type` and `(function (x: Type) => x)(Type)`, or `()`
    /// where the flag says the two are apart.
    Equate,
    /// `?f(?g[x0]) = (x0, x0)`, then `?f` told `function (y: Type) => (y,
    /// y)`: both sides have a head once `?f` is read through, and the
    /// pair compared as it then reads tells `?g` `x0`.
    RigidTold,
    /// `?a` told `(?c, Type)` and `(?b, Type)`, `?b` made at a node before
    /// `?c`'s, `?c`'s first where the flag says so: it settles at `(?b,
    /// Type)` whichever is told first.
    Settled,
}

impl Question for Scenario {
    type Answer = u32;
    type Owner = Testing;
    const BLOCK: bool = true;
}

/// A scenario played: it makes and fills holes, so it is an action.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
struct Played(Scenario);

impl Action for Played {}

impl<'b> luminus_rules::Placed<Elaborating<'b>> for Played {
    fn place(
        self,
        _: &Elaborating<'b>,
        _: luminus_rules::Descriptions<'_>,
    ) -> Option<luminus_rules::Place> {
        None
    }
}

/// That the scenario played ended: a block's fact, told once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
struct Ended;

/// Told once.
impl Fact for Ended {
    type Holds = Single<u32>;
}

/// The try of a scenario: it posts the scenario played, and answers once
/// it ended.
#[waits]
fn scenario_try<'w, 'b>(
    question: Scenario,
    _: luminus_rules::Acting,
    _: &'w Elaborating<'b>,
) -> Result<u32, Refusal> {
    post(Played(question)).await;
    let Single(ended) = final_value(owned(question, Ended)).await;
    Ok(ended)
}

#[waits]
fn played<'w, 'b>(
    action: Played,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let ended = scenario_played(action.0, acting, world).await?;
    tells::<Ended>().tell(action.0, Ended, Single(ended)).await;
    Ok(())
}

fn binder(type_: Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        default: Default::Written,
    }
}

/// The scopes the tests make holes at: no variable, then `x0: Type`, then
/// `x0, x1: Type`.
#[derive(Clone, Copy)]
struct Scopes {
    closed: Scope,
    one: Scope,
    two: Scope,
}

#[waits]
fn scopes<'w, 'b>(world: &'w Elaborating<'b>) -> Result<Scopes, Refusal> {
    let checker = world.world();
    let closed = checker
        .member_scope(Member::of_index(0), luminus_checker::MemberPart::Type)
        .expect("the block declares a member");
    let sort = checker.growing().sort_at(None, None);
    let type_ = value_at(checker.asked_at(closed, sort), sort, checker).await?;
    let one = checker.bound(Context::EMPTY, type_);
    let two = checker.bound(one, type_);
    Ok(Scopes {
        closed,
        one: checker.scope_under(closed, one),
        two: checker.scope_under(closed, two),
    })
}

/// A hole of `scope` no node gives, of the type `type_` where one is,
/// pruned from the kind of the node `node` of the first statement.
#[waits]
fn test_hole_at<'w, 'b>(
    (scope, type_): (Scope, Option<Term>),
    node: u32,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let origin = world.stands.intern(Stands::Kind {
        statement: 0,
        node: luminus_syntax::Node::from_word(node).expect("a node"),
        of: crate::holes::KindOf::Function,
    });
    let typed = match type_ {
        Some(_) => TypeOfHole::Made,
        None => TypeOfHole::None,
    };
    let cell = made(acting, Stands::PrunedFrom(origin), (scope, typed), world).await?;
    if let Some(type_) = type_ {
        let entry = entry(cell, world).await;
        let type_hole = entry.type_.expect("a hole made with its type");
        tell(
            acting,
            type_hole,
            world.world().solved(SolutionNode::Scoped(type_, scope)),
        )
        .await;
    }
    Ok(cell)
}

/// That `left` and `right`, written at `scope`, are one.
#[waits]
fn same<'w, 'b>(
    scope: Scope,
    (left, right): (Term, Term),
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = world.world();
    let at = checker.asked_at(scope, left);
    let left: Value = value_at(at, left, checker).await?;
    let right: Value = value_at(at.of_term(right, Source::Written), right, checker).await?;
    require(checker.same_at(at, (left, right)), ()).await;
    Ok(())
}

/// The term `hole` is settled at, read through, at a barrier: the same
/// in every order.
#[waits]
fn told<'w, 'b>(hole: Hole, acting: Acting, world: &'w Elaborating<'b>) -> Result<Term, Refusal> {
    let settled: Option<Solved> = settled_value(acting, hole).await;
    let checker = world.world();
    let depth = checker.scope_depth(entry(hole, world).await.scope);
    Ok(checker
        .solution_term_at(settled.expect("the hole is told"), depth)
        .expect("a hole told a term settles at a term or a hole"))
}

/// The term `hole` is settled at, with each hole it reaches read through
/// to what that hole settles at, as a member's work freezes it
/// (`block.rs`, `settled_through`): a term, or a kind for a hole a
/// function type's kind waits on; a value no head takes apart, as a
/// function is, settles as it stands, its holes inside it unread.
#[waits]
fn told_through<'w, 'b>(
    hole: Hole,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = world.world();
    let written = checker.growing();
    let term = told(hole, acting, world).await?;
    let depth = checker.scope_depth(entry(hole, world).await.scope);
    let mut settled: Dictionary<Hole, Solved> = Dictionary::new();
    let mut pending = Array::of(written.unknowns(term), checker);
    let mut next = 0;
    while next < pending.len() {
        let inner = pending.read(checker)[next];
        next += 1;
        if settled.get(&inner, checker).is_some() {
            continue;
        }
        let read: Option<Solved> = settled_value(acting, inner).await;
        let read = read.expect("the hole is told");
        settled = settled.insert(inner, read, checker);
        if let Some(inner_term) = checker.solution_term(read) {
            pending = pending.extended(written.unknowns(inner_term), checker);
        }
    }
    let solution = |inner| {
        settled
            .get(&inner, checker)
            .map(|read| checker.solution(read))
    };
    Ok(written
        .written_through(
            depth,
            term,
            &mut |inner| {
                settled
                    .get(&inner, checker)
                    .and_then(|read| checker.solution_term(read))
            },
            &mut |inner| match solution(inner) {
                Some(SolutionNode::Kind(kind)) => Some(luminus_terms::Kinded::Is(kind)),
                _ => None,
            },
            &mut |_| None,
            &mut |_, _, _| {},
        )
        .expect("every hole the term reaches is settled"))
}

/// The hole `hole`'s solution `(?d[x0], x0)` names.
#[waits]
fn pruned_to<'w, 'b>(
    hole: Hole,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let written = world.world().growing();
    let term = told(hole, acting, world).await?;
    let Form::Tuple { fields } = written.form(term) else {
        panic!("a pair is told: {:?}", written.form(term));
    };
    let Form::Unknown { unknown, .. } = written.form(fields.get(0)) else {
        panic!("the pair's first field is the hole pruned to");
    };
    Ok(unknown)
}

/// `?e[x0] = (?c[x0, x1], x0)`, `?e` made here: the hole `?c` is pruned to.
#[waits]
fn pruned_in_attempt<'w, 'b>(
    (one, two): (Scope, Scope),
    (c, acting): (Hole, Acting),
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let written = world.world().growing();
    let e = test_hole_at((one, None), 11, acting, world).await?;
    let pair = written.tuple(&[
        written.unknown(2, c, &[1, 0]).expect("under its binders"),
        written.variable(2, 1).expect("under its binders"),
    ]);
    let mention = written.unknown(2, e, &[1]).expect("under its binders");
    same(two, (mention, pair), world).await?;
    pruned_to(e, acting, world).await
}

#[test]
fn a_hole_pruned_again_in_another_space_is_the_hole_pruned_around() {
    assert_eq!(unified(Scenario::of(Case::PruneAgain)), Some(Ok(0)));
}

#[waits]
fn scenario_played<'w, 'b>(
    question: Scenario,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<u32, Refusal> {
    let checker = world.world();
    let written = checker.growing();
    let sort = written.sort_at(None, None);
    // The type of a hole pruned, which the prune writes again: a type of
    // no level, so a scenario of holes tells nothing of the levels, which
    // only a block's work holds.
    let unit = written.tuple_type(&[]);
    let arrow = written.function_type(Kind::Runs, &[binder(sort)], sort);
    let variable = |depth, index| written.variable(depth, index).expect("under its binders");
    let mention = |depth, hole, renaming: &[u32]| {
        written
            .unknown(depth, hole, renaming)
            .expect("under its binders")
    };
    let Scopes { closed, one, two } = scopes(world).await?;
    match question.case {
        Case::Pattern => {
            let f = test_hole_at((closed, Some(arrow)), 12, acting, world).await?;
            let applied = written.application(mention(1, f, &[]), &[variable(1, 0)]);
            same(one, (applied, variable(1, 0)), world).await?;
            let function = written.function(Kind::Runs, &[binder(sort)], variable(1, 0));
            assert_eq!(told_through(f, acting, world).await?, function);
        }
        Case::Prune => {
            let a = test_hole_at((one, None), 13, acting, world).await?;
            let c = test_hole_at((two, Some(unit)), 14, acting, world).await?;
            let pair = written.tuple(&[mention(2, c, &[1, 0]), variable(2, 1)]);
            same(two, (mention(2, a, &[1]), pair), world).await?;
            let pruned = told(c, acting, world).await?;
            let Form::Unknown { unknown: new, .. } = written.form(pruned) else {
                panic!("the pruned hole is told the hole it is pruned to");
            };
            let origin = entry(c, world).await.stands;
            assert_eq!(
                entry(new, world).await.stands,
                Stands::PrunedFrom(world.stands.intern(origin))
            );
            assert_eq!(pruned, mention(2, new, &[1]));
            let expected = written.tuple(&[mention(1, new, &[0]), variable(1, 0)]);
            assert_eq!(told(a, acting, world).await?, expected);
        }
        Case::Deeper => {
            let a = test_hole_at((one, None), 15, acting, world).await?;
            let b = test_hole_at((two, None), 16, acting, world).await?;
            same(two, (mention(2, a, &[1]), mention(2, b, &[1, 0])), world).await?;
            assert_eq!(told(b, acting, world).await?, mention(2, a, &[1]));
        }
        Case::OneScope => {
            let a = test_hole_at((one, None), 17, acting, world).await?;
            let b = test_hole_at((one, None), 18, acting, world).await?;
            same(one, (mention(1, a, &[0]), mention(1, b, &[0])), world).await?;
            // `?a` is `?b`: what `?b` is told, `?a` reads.
            tell(acting, b, checker.solved(SolutionNode::Scoped(sort, one))).await;
            assert_eq!(told(a, acting, world).await?, sort);
        }
        Case::Waits => {
            let telling = question.flag;
            let f = test_hole_at((closed, Some(arrow)), 19, acting, world).await?;
            let g = test_hole_at((one, None), 20, acting, world).await?;
            let applied = written.application(mention(1, f, &[]), &[mention(1, g, &[0])]);
            same(one, (applied, variable(1, 0)), world).await?;
            if telling {
                tell(
                    acting,
                    g,
                    checker.solved(SolutionNode::Scoped(variable(1, 0), one)),
                )
                .await;
                let function = written.function(Kind::Runs, &[binder(sort)], variable(1, 0));
                assert_eq!(told_through(f, acting, world).await?, function);
            }
        }
        Case::FlexibleTold => {
            let f = test_hole_at((closed, Some(arrow)), 21, acting, world).await?;
            let g = test_hole_at((one, None), 22, acting, world).await?;
            let applied = written.application(mention(1, f, &[]), &[mention(1, g, &[0])]);
            same(one, (applied, variable(1, 0)), world).await?;
            let identity = written.function(Kind::Runs, &[binder(sort)], variable(1, 0));
            tell(
                acting,
                f,
                checker.solved(SolutionNode::Scoped(identity, closed)),
            )
            .await;
            assert_eq!(told(g, acting, world).await?, variable(1, 0));
        }
        Case::RigidTold => {
            let f = test_hole_at((closed, Some(arrow)), 23, acting, world).await?;
            let g = test_hole_at((one, None), 24, acting, world).await?;
            let applied = written.application(mention(1, f, &[]), &[mention(1, g, &[0])]);
            let both = written.tuple(&[variable(1, 0), variable(1, 0)]);
            same(one, (applied, both), world).await?;
            let twice = written.tuple(&[variable(1, 0), variable(1, 0)]);
            let doubles = written.function(Kind::Runs, &[binder(sort)], twice);
            tell(
                acting,
                f,
                checker.solved(SolutionNode::Scoped(doubles, closed)),
            )
            .await;
            assert_eq!(told(g, acting, world).await?, variable(1, 0));
        }
        Case::SpineTold => {
            let pair = written.function_type(Kind::Runs, &[binder(sort), binder(sort)], sort);
            let f = test_hole_at((closed, Some(pair)), 25, acting, world).await?;
            let g = test_hole_at((two, None), 26, acting, world).await?;
            let h = test_hole_at((two, None), 27, acting, world).await?;
            let applied = written.application(
                mention(2, f, &[]),
                &[mention(2, g, &[1, 0]), mention(2, h, &[1, 0])],
            );
            same(two, (applied, variable(2, 1)), world).await?;
            tell(
                acting,
                g,
                checker.solved(SolutionNode::Scoped(variable(2, 1), two)),
            )
            .await;
            tell(
                acting,
                h,
                checker.solved(SolutionNode::Scoped(variable(2, 0), two)),
            )
            .await;
            let first = written.function(Kind::Runs, &[binder(sort), binder(sort)], variable(2, 1));
            assert_eq!(told_through(f, acting, world).await?, first);
        }
        Case::PruneAgain => {
            let a = test_hole_at((one, None), 28, acting, world).await?;
            let c = test_hole_at((two, Some(unit)), 29, acting, world).await?;
            let pair = written.tuple(&[mention(2, c, &[1, 0]), variable(2, 1)]);
            same(two, (mention(2, a, &[1]), pair), world).await?;
            let pruned = pruned_to(a, acting, world).await?;
            let again = attempt(acting, pruned_in_attempt((one, two), (c, acting), world)).await?;
            // The attempt's pair is another `Unify`, which runs there and
            // prunes `c` again, told or not: the hole it makes is described
            // as the one pruned around, so it is that hole, and the
            // attempt's solution is the one around.
            assert_eq!(again, pruned);
        }
        Case::Escapes => {
            let a = test_hole_at((one, None), 30, acting, world).await?;
            same(two, (mention(2, a, &[1]), variable(2, 0)), world).await?;
        }
        Case::Occurs => {
            let a = test_hole_at((one, None), 31, acting, world).await?;
            let pair = written.tuple(&[mention(1, a, &[0]), variable(1, 0)]);
            same(one, (mention(1, a, &[0]), pair), world).await?;
        }
        Case::Settled => {
            let c_first = question.flag;
            let a = test_hole_at((closed, None), 32, acting, world).await?;
            let b = test_hole_at((closed, None), 2, acting, world).await?;
            let c = test_hole_at((closed, None), 3, acting, world).await?;
            let with_b = written.tuple(&[mention(0, b, &[]), sort]);
            let with_c = written.tuple(&[mention(0, c, &[]), sort]);
            let (first, second) = match c_first {
                true => (with_c, with_b),
                false => (with_b, with_c),
            };
            tell(
                acting,
                a,
                checker.solved(SolutionNode::Scoped(first, closed)),
            )
            .await;
            tell(
                acting,
                a,
                checker.solved(SolutionNode::Scoped(second, closed)),
            )
            .await;
            let settled: Option<Solved> = settled_value(acting, a).await;
            let settled = settled.expect("a hole told a value settles at one");
            assert_eq!(checker.solution_term(settled), Some(with_b));
        }
        Case::Equate => {
            let apart = question.flag;
            let a = test_hole_at((closed, None), 33, acting, world).await?;
            tell(
                acting,
                a,
                checker.solved(SolutionNode::Scoped(sort, closed)),
            )
            .await;
            let other = match apart {
                false => {
                    let identity = written.function(Kind::Runs, &[binder(sort)], variable(1, 0));
                    written.application(identity, &[sort])
                }
                true => written.tuple_type(&[]),
            };
            tell(
                acting,
                a,
                checker.solved(SolutionNode::Scoped(other, closed)),
            )
            .await;
        }
    }
    Ok(0)
}

/// A block of definitions, as many as `count`, of `()` at `Type`: the
/// members, sites, clocks and termination of the block in work, whose
/// terms the elaborator writes again.
fn frame(count: usize) -> Frame {
    framed(frame_block(count))
}

/// The frame of `block`, a block of definitions, the member of each
/// statement in turn.
fn framed(block: luminus_terms::Block) -> Frame {
    let members = block
        .members()
        .map(|member| Laid {
            statement: member.index() as u32,
            declared: None,
            kind: Laying::Definition,
        })
        .collect();
    Frame::new(block, members, &[])
}

fn frame_block(count: usize) -> luminus_terms::Block {
    let mut builder = TermBuilder::new();
    let members: Vec<_> = (0..count).map(|_| builder.reserve()).collect();
    for member in members {
        let sort = builder.sort(Some(Class::Free), None);
        let unit = builder.tuple_type(&[]);
        builder.define(member, sort, unit);
    }
    builder.freeze().expect("a block of definitions")
}

/// What `question` is answered in `world`, by the elaborator's language
/// and `test`'s rules.
fn run<'w, 'b: 'w, Q: Question, R: Rules<'w, Elaborating<'b>>>(
    language: R,
    world: &'w Elaborating<'b>,
    question: Q,
) -> Option<Result<Q::Answer, Refusal>> {
    let mut machine = Machine::conduct(language, world, &[posed(question)]);
    let ending = machine.run(1 << 22);
    assert!(!matches!(ending, Ending::Faulted), "{:?}", machine.fault());
    machine.verdict(question)
}

/// What each member of the block says, with the terms `node_term` gives
/// its nodes: that it stands or its refusal, and its fault.
fn said_by_hand<'b>(
    node_term: fn(At<'b>, &Elaborating<'b>) -> Term,
    world: &'b Elaborating<'b>,
) -> (Vec<Option<Refusal>>, Vec<Option<luminus_checker::Fault>>) {
    let question = block_question();
    let mut machine = Machine::conduct(by_hand(node_term), world, &[posed(question)]);
    let ending = machine.run(1 << 22);
    assert!(!matches!(ending, Ending::Faulted), "{:?}", machine.fault());
    let members = world.syntax().frame.members.len();
    let said = match machine.verdict(question) {
        Some(Ok(elaborated)) => world.world().members_said(elaborated).to_vec(),
        Some(Err(_)) => crate::faults::member_errors(world, &machine.errors(question), members)
            .into_iter()
            .map(|errors| errors.first().copied())
            .collect(),
        None => panic!("the block's try ends"),
    };
    let faults = said
        .iter()
        .map(|refused| refused.and_then(|refused| world.world().fault_of(refused)))
        .collect();
    (said, faults)
}

/// The names of a file of no block, under no root.
fn names() -> Names {
    Names::new(Header {
        name: "test".to_owned(),
        height: 0,
        library: false,
        role_module: None,
        bare: Vec::new(),
        below: Below::default(),
        root_module: false,
    })
}

fn unified(scenario: Scenario) -> Option<Result<u32, Refusal>> {
    let block = frame(1);
    let (names, program) = (names(), Program::new());
    let world = Elaborating::new(
        luminus_checker::World::in_work(&block.block),
        Syntax {
            statements: &[],
            frame: &block,
            names: &names,
            program: &program,
        },
    );
    let language = core()
        .feature::<Testing, _>(|feature| feature.block(scenario_try))
        .fact::<Ended>()
        .perform(played);
    run(language, &world, scenario)
}

#[test]
fn a_pattern_is_solved() {
    assert_eq!(unified(Scenario::of(Case::Pattern)), Some(Ok(0)));
}

#[test]
fn a_hole_whose_scope_holds_a_variable_not_kept_is_pruned() {
    assert_eq!(unified(Scenario::of(Case::Prune)), Some(Ok(0)));
}

#[test]
fn of_two_holes_the_deeper_is_solved_or_one_is_the_other() {
    assert_eq!(unified(Scenario::of(Case::Deeper)), Some(Ok(0)));
    assert_eq!(unified(Scenario::of(Case::OneScope)), Some(Ok(0)));
}

#[test]
fn what_is_no_pattern_waits_until_its_hole_is_told() {
    assert_eq!(unified(Scenario::flagged(Case::Waits, true)), Some(Ok(0)));
    assert!(!matches!(
        unified(Scenario::flagged(Case::Waits, false)),
        Some(Ok(_))
    ));
}

#[test]
fn what_is_no_pattern_is_read_again_once_its_flexible_hole_is_told() {
    assert_eq!(unified(Scenario::of(Case::FlexibleTold)), Some(Ok(0)));
}

#[test]
fn what_is_no_pattern_reads_through_every_hole_it_waited_on() {
    assert_eq!(unified(Scenario::of(Case::SpineTold)), Some(Ok(0)));
}

#[test]
fn a_pair_read_again_with_both_heads_compares_as_it_then_reads() {
    assert_eq!(unified(Scenario::of(Case::RigidTold)), Some(Ok(0)));
}

#[test]
fn a_variable_that_escapes_or_a_hole_that_occurs_refuses() {
    assert!(matches!(unified(Scenario::of(Case::Escapes)), Some(Err(_))));
    assert!(matches!(unified(Scenario::of(Case::Occurs)), Some(Err(_))));
}

#[test]
fn a_hole_settles_at_the_value_whose_holes_stand_first_whichever_is_told_first() {
    assert_eq!(
        unified(Scenario::flagged(Case::Settled, false)),
        Some(Ok(0))
    );
    assert_eq!(unified(Scenario::flagged(Case::Settled, true)), Some(Ok(0)));
}

#[test]
fn two_values_of_one_hole_are_equated() {
    assert_eq!(unified(Scenario::flagged(Case::Equate, false)), Some(Ok(0)));
    assert!(matches!(
        unified(Scenario::flagged(Case::Equate, true)),
        Some(Err(_))
    ));
}

/// The test's term for each node: `Type` for a member's type, `()` for
/// the body of the member of the second statement, which is no type,
/// and the type `()` for every other body.
fn node_term(at: At<'_>, world: &Elaborating<'_>) -> Term {
    let written = world.world().growing();
    match asked_of(at, world) {
        (_, false) => written.sort_at(None, None),
        (1, true) => written.tuple(&[]),
        (_, true) => written.tuple_type(&[]),
    }
}

#[test]
fn a_member_that_fails_is_named_and_the_others_stand() {
    let tree = luminus_syntax::parse("a: A = 1;\nb: B = 2;\nc: C = 3;\n".to_owned())
        .expect("a short text");
    let statements: Vec<_> = tree.statements().collect();
    let block = frame(3);
    let (names, program) = (names(), Program::new());
    let world = Elaborating::new(
        luminus_checker::World::in_work(&block.block),
        Syntax {
            statements: &statements,
            frame: &block,
            names: &names,
            program: &program,
        },
    );
    let (said, faults) = said_by_hand(node_term, &world);
    assert!(said[0].is_none() && said[2].is_none(), "{said:?}");
    let fault = faults[1].expect("the second member's fault");
    assert_eq!(fault.member, Some(Member::of_index(1)));
}

/// `a: checked (x: Type) -> Type = checked function (x: Type) => x`: a
/// function the checker runs, which is its member's whole body.
fn checked_whole(at: At<'_>, world: &Elaborating<'_>) -> Term {
    let written = world.world().growing();
    let sort = written.sort_at(None, None);
    let x = written.variable(1, 0).expect("under its binder");
    match asked_of(at, world) {
        (_, false) => written.function_type(Kind::Checked, &[binder(sort)], sort),
        (_, true) => written.function(Kind::Checked, &[binder(sort)], x),
    }
}

/// Whether the function written for the body hole is the whole body is
/// said by the question that checks the body, and kept for the term the
/// hole is written as: no rule reads the member's own facts for it.
#[test]
fn a_function_written_for_the_body_hole_is_the_whole_body() {
    let tree = luminus_syntax::parse("a: A = 1;\n".to_owned()).expect("a short text");
    let statements: Vec<_> = tree.statements().collect();
    let block = frame(1);
    let (names, program) = (names(), Program::new());
    let world = Elaborating::new(
        luminus_checker::World::in_work(&block.block),
        Syntax {
            statements: &statements,
            frame: &block,
            names: &names,
            program: &program,
        },
    );
    let (said, faults) = said_by_hand(checked_whole, &world);
    assert_eq!(said[0], None, "{faults:?}");
}

/// How the members of a block of two, `a` and `b`, are laid on the clock:
/// both declared, then both defined in one cycle; or `a` declared,
/// defined and closed before `b` is declared.
#[derive(Clone, Copy)]
enum Clocked {
    OneCycle,
    InTurn,
}

/// A block of two definitions laid on the clock as `clocked` says: the
/// members, sites, clocks and termination of the block in work.
fn two(clocked: Clocked) -> luminus_terms::Block {
    let mut builder = TermBuilder::new();
    let (a, b) = (builder.reserve(), builder.reserve());
    let sort = builder.sort(Some(Class::Free), None);
    let unit = builder.tuple_type(&[]);
    let alone = |member| (member, &[][..], Box::default());
    match clocked {
        Clocked::OneCycle => {
            builder.declare_ahead(a, sort);
            builder.declare_ahead(b, sort);
            builder.define(a, sort, unit);
            builder.define(b, sort, unit);
            builder.close_cycle(&[alone(a), alone(b)]);
        }
        Clocked::InTurn => {
            builder.define(a, sort, unit);
            builder.close_cycle(&[alone(a)]);
            builder.define(b, sort, unit);
            builder.close_cycle(&[alone(b)]);
        }
    }
    builder.freeze().expect("a block of two definitions")
}

/// What each member of the block of `two` laid as `$clocked` says, with
/// the terms the rule `$node_term` gives its nodes.
macro_rules! said_of_two {
    ($clocked:expr, $node_term:ident) => {{
        let tree =
            luminus_syntax::parse("a: A = 1;\nb: B = 2;\n".to_owned()).expect("a short text");
        let statements: Vec<_> = tree.statements().collect();
        let block = framed(two($clocked));
        let (names, program) = (names(), Program::new());
        let world = Elaborating::new(
            luminus_checker::World::in_work(&block.block),
            Syntax {
                statements: &statements,
                frame: &block,
                names: &names,
                program: &program,
            },
        );
        said_by_hand($node_term, &world)
    }};
}

/// The statement a node term is written for, and whether it is its
/// member's body, where its type is the member's type.
fn asked_of(at: At<'_>, world: &Elaborating<'_>) -> (u32, bool) {
    (at.index, at.whole_value(world))
}

/// A mention of the member of the statement `statement`.
fn member_mention(world: &Elaborating<'_>, statement: u32) -> Term {
    world
        .world()
        .growing()
        .mention_at(Target::Own(Member::of_index(statement as usize)), None)
}

/// `a: Type = (x: b)` and `b: Type = (y: a)`, in one cycle: each body
/// reads the other's signature, and the language refuses each mention,
/// which goes down by no order (`language/syntax.md`, Termination).
fn mutual(at: At<'_>, world: &Elaborating<'_>) -> Term {
    let written = world.world().growing();
    match asked_of(at, world) {
        (_, false) => written.sort_at(None, None),
        (statement, true) => written.tuple_type(&[binder(member_mention(world, 1 - statement))]),
    }
}

#[test]
fn two_members_that_mention_each_other_read_each_others_signature() {
    let (_, faults) = said_of_two!(Clocked::OneCycle, mutual);
    let found: Vec<_> = faults
        .iter()
        .map(|fault| fault.map(|fault| (fault.member, fault.wrong)))
        .collect();
    assert_eq!(
        found,
        [
            Some((Some(Member::of_index(0)), Wrong::NotACall)),
            Some((Some(Member::of_index(1)), Wrong::NotACall)),
        ]
    );
}

/// `a: Type = ()`, its cycle closed, then `b: () = { x: a = (); x }`: the
/// body of `b` converts `a` with `()`, which unfolds the body of `a`.
fn unfolds(at: At<'_>, world: &Elaborating<'_>) -> Term {
    let written = world.world().growing();
    let unit = written.tuple_type(&[]);
    match asked_of(at, world) {
        (0, false) => written.sort_at(None, None),
        (0, true) | (_, false) => unit,
        (_, true) => {
            let bound = luminus_terms::Bound::Bind {
                type_: member_mention(world, 0),
                mark: None,
                constant: false,
                value: written.tuple(&[]),
            };
            let x = written.variable(1, 0).expect("under its binder");
            written.sequence(&[bound], &[None], x)
        }
    }
}

#[test]
fn a_body_unfolds_the_body_of_a_member_whose_cycle_closed_before_it() {
    let (said, _) = said_of_two!(Clocked::InTurn, unfolds);
    assert_eq!(said, [None, None]);
}

/// `a: Type = ()`, its cycle closed, then `b: Type = a`.
fn mentions_earlier(at: At<'_>, world: &Elaborating<'_>) -> Term {
    let written = world.world().growing();
    match asked_of(at, world) {
        (_, false) => written.sort_at(None, None),
        (0, true) => written.tuple_type(&[]),
        (_, true) => member_mention(world, 0),
    }
}

/// `b`'s body unfolds `a`, and is written as the mention it is: a
/// solution keeps its folded form (`rename`).
#[test]
fn a_solution_writes_a_mention_as_the_mention() {
    let tree = luminus_syntax::parse("a: A = 1;\nb: B = 2;\n".to_owned()).expect("a short text");
    let statements: Vec<_> = tree.statements().collect();
    let block = framed(two(Clocked::InTurn));
    let (names, program) = (names(), Program::new());
    let world = Elaborating::new(
        luminus_checker::World::in_work(&block.block),
        Syntax {
            statements: &statements,
            frame: &block,
            names: &names,
            program: &program,
        },
    );
    let question = block_question();
    let mut machine = Machine::conduct(by_hand(mentions_earlier), &world, &[posed(question)]);
    assert_eq!(machine.run(1 << 22), Ending::Done);
    let Some(luminus_terms::Declaration::Definition { body, .. }) =
        crate::proposed::bodies(&machine, &world)[1]
    else {
        panic!("b stands");
    };
    assert_eq!(body, member_mention(&world, 0));
}

/// The same block, with `a`'s body `(x: ())` in place of `()`: `b`'s
/// body unfolds it, and fails.
fn unfolds_apart(at: At<'_>, world: &Elaborating<'_>) -> Term {
    let written = world.world().growing();
    match asked_of(at, world) {
        (0, true) => written.tuple_type(&[binder(written.tuple_type(&[]))]),
        _ => unfolds(at, world),
    }
}

#[test]
fn what_a_body_unfolds_is_the_body_it_waited_for() {
    let (said, faults) = said_of_two!(Clocked::InTurn, unfolds_apart);
    assert!(said[0].is_none(), "{said:?}");
    assert_eq!(
        faults[1].map(|fault| fault.member),
        Some(Some(Member::of_index(1)))
    );
}

/// `a: () = ()`, whose type is no type, then `b: Type = a`.
fn signature_fails(at: At<'_>, world: &Elaborating<'_>) -> Term {
    let written = world.world().growing();
    match asked_of(at, world) {
        (0, _) => written.tuple(&[]),
        (_, false) => written.sort_at(None, None),
        (_, true) => member_mention(world, 0),
    }
}

/// A member whose work reads what another got wrong waits on it, and
/// reports nothing of its own: the other's error stands for both.
#[test]
fn a_body_that_mentions_a_member_whose_signature_failed_reports_nothing() {
    let (_, faults) = said_of_two!(Clocked::InTurn, signature_fails);
    assert!(faults[0].is_some(), "{faults:?}");
    assert!(faults[1].is_none(), "{faults:?}");
}

/// `a: Type = ()`, its cycle closed, then `b: a = ()`: the signature of
/// `b` converts `a` with `()`, which unfolds the body of `a`.
fn signature_unfolds(at: At<'_>, world: &Elaborating<'_>) -> Term {
    let written = world.world().growing();
    match asked_of(at, world) {
        (0, false) => written.sort_at(None, None),
        (0, true) => written.tuple_type(&[]),
        (_, false) => member_mention(world, 0),
        (_, true) => written.tuple(&[]),
    }
}

#[test]
fn a_signature_unfolds_the_body_of_a_member_before_it() {
    let (said, _) = said_of_two!(Clocked::InTurn, signature_unfolds);
    assert_eq!(said, [None, None]);
}
