//! Termination (`language/syntax.md`, Termination; `language/values.md`,
//! `loop`, How it ends): every recursion goes down by a list the block
//! states, and what may not end stands only where code runs.
//!
//! **What an answer carries.** Beside its type, an answer reaches
//! (`Reached`): each mention of a member of the block in work whose cycle
//! is not whole where it stands, with what each argument is where the
//! mention is the function of a call; each call of a join point, with
//! its arguments; whether the term holds what may not end; and what it
//! runs that rule 6 reads (`actions.rs`), which a part that stands where
//! nothing runs masks (`ReachedNode::Masked`). A rule
//! joins what its parts reached (`Reaching`), in O(1): a node holds two
//! others, and a walk reads the leaves in the order of the source.
//!
//! **What an argument is** (`Passed`) is read off its value at the call:
//! a variable itself, a piece of one, or nothing the rule sees. A piece
//! is a field a branch's unification solved a variable as the
//! constructor of (the refinements in force), a projection of a variable
//! or of a piece, or a piece applied; a variable applied is no piece. What
//! waits on no variable is read through the refinements, as a call that
//! computes by what a branch learned. A field may be taken out of several
//! variables, a value and the index of its type, so an argument is each
//! variable it is or is a piece of. A variable is its level, so what an argument is serves every body it is
//! read against: a definition's parameters are the first levels of its
//! body's function and of its declared type's function type, a join
//! point's those after its own name.
//!
//! **The member** (`member_ends`) reads its declared type's and body's
//! answers against the lists the block states (`luminus_terms`,
//! `Termination`): a mention of a member whose cycle closed earlier is
//! free; one of its own cycle is a call smaller by the two lists read
//! together, at each place the parameter itself or equal ranks, up to one
//! place where a piece of it is passed or the callee's rank is lower
//! (Bulwahn, Krauss and Nipkow, "Finding lexicographic orders for
//! termination proofs in Isabelle/HOL", 2007: the certificate is checked,
//! not searched). A mention that is no call is refused.
//!
//! **A join point** with an order (`join_ends`) reads the calls of it in
//! its function against the positions stated. One `unbounded` holds what
//! may not end. A label's body, the rest of its sequence, never calls it
//! (`Labels`); inside it, each parameter of the label stands for what
//! every call of the entry gave it, a piece where each gave a piece (a
//! `Scope` around what the body reached, read by every walk).
//!
//! **What may not end**: an `unbounded` loop, and a mention of a
//! definition whose stated places (`Holds`) reach its whole value. It
//! stands in no type (`Here::type_level`), no argument of an erased
//! binder, no `ghost` binding and no function that is erased or tracked
//! (`Here::ends_here`); a definition that holds it states so. What a
//! value holds below its fields is followed in `held.rs`; the member
//! reads what its value holds against the places it states, each stated
//! path through a definition of its block below a path that is not empty
//! naming one whose cycle was whole before.
//!
//! Time: O(1) to join two answers; for a call, O(the variables each
//! argument is taken out of, times the refinements in force); at a member
//! or a join point, O(the calls its answer reaches) and for each O(the
//! shorter list), beside reading each argument through the labels around
//! it, O(the labels times their parameters). A part read after a label
//! is walked for calls of it where it calls a join point at all. Space: one leaf for each mention and call, one node for each
//! join of two answers that both reach something.

use luminus_rules::Refusal;
use luminus_structures::{Id, Set};
use luminus_terms::{Declaration, Form, Measure, Member, Read, Target, Term};

use crate::World;
use crate::evaluate::{Budget, Reader};
use crate::features::Here;
use crate::features::actions::Acting;
use crate::features::held::{Below, Held};
use crate::features::instances::{self, Handed};
use crate::values::{Elimination, Global, Head, Node, Refinements, Source, Value};
use crate::world::{Typed, Wrong};

/// What a term reaches of the cycles around it: nothing, or a node.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Reached(pub(crate) Option<Id<ReachedNode>>);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ReachedNode {
    Call(Call),
    /// An `unbounded` loop or a mention of a definition that may not end.
    MayNotEnd,
    /// What a term runs that rule 6 reads (`actions.rs`).
    Acting(Acting),
    /// What two parts reached, the first in the source first, and
    /// whether any leaf below may not end or calls a join point, and
    /// what they run together.
    Both {
        first: Reached,
        second: Reached,
        may_not_end: bool,
        joins: bool,
        acting: Acting,
    },
    /// What a part reached, standing where what it runs counts as
    /// `acting` (`actions.rs`): its calls and what may not end are
    /// those of `inner`, whose flags it keeps.
    Masked {
        inner: Reached,
        may_not_end: bool,
        joins: bool,
        acting: Acting,
    },
    /// The body of a label, inside which each parameter of the label,
    /// by its level, stands for what every call of the entry gave it;
    /// and whether any leaf below may not end or calls a join point,
    /// and what it runs.
    Scope {
        stands: Stands,
        inner: Reached,
        may_not_end: bool,
        joins: bool,
        acting: Acting,
    },
}

/// A mention of a member of the cycle in work, or a call of a join
/// point.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Call {
    pub(crate) callee: Callee,
    /// What each argument is, where the mention is the function of a
    /// call.
    pub(crate) arguments: Option<Box<[Passed]>>,
    /// The variables the argument of each instance binder names, where
    /// the call is of a function that runs (`instances.rs`).
    pub(crate) handed: Box<[Handed]>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Callee {
    Member(Member),
    /// The join point the variable of that level names.
    Join(u32),
}

/// What an argument is of the variables in scope: each variable it is,
/// or is a piece of. A field may be taken out of several variables, as
/// a field of a value and the index its type gives it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Passed(Box<[Origin]>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Origin {
    level: u32,
    /// A piece of the variable, or the variable itself.
    piece: bool,
}

/// What an argument is of one parameter.
enum Step {
    Other,
    Same,
    Piece,
}

impl Passed {
    /// Each variable the argument is, or is a piece of, by its level.
    pub(crate) fn levels(&self) -> impl Iterator<Item = u32> + '_ {
        self.0.iter().map(|origin| origin.level)
    }

    /// What the argument is of the variable at `level`.
    fn of(&self, level: u32) -> Step {
        let mut step = Step::Other;
        for read in &self.0 {
            if read.level == level {
                match read.piece {
                    true => return Step::Piece,
                    false => step = Step::Same,
                }
            }
        }
        step
    }
}

/// What the parts of a rule reached, joined in the order they were
/// answered.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Reaching(Reached);

impl Reaching {
    /// Joins what `typed` reached, with what it holds taken where it
    /// stands (`held.rs`), and gives it back.
    pub(crate) fn add(&mut self, world: &World<'_>, typed: Typed) -> Typed {
        self.add_reached(world, world.standing(typed));
        typed
    }

    /// Joins what `typed` reached, and gives what it holds to the rule,
    /// which passes it on.
    pub(crate) fn add_passing(&mut self, world: &World<'_>, typed: Typed) -> Held {
        let answer = world.answer(typed);
        self.add_reached(world, answer.reached);
        answer.held
    }

    pub(crate) fn add_reached(&mut self, world: &World<'_>, reached: Reached) {
        self.0 = world.reached_both(self.0, reached);
    }

    pub(crate) fn reached(self) -> Reached {
        self.0
    }
}

impl World<'_> {
    pub(crate) fn reached_leaf(&self, node: ReachedNode) -> Reached {
        Reached(Some(self.reached.intern(node)))
    }

    /// What two parts reached, `first` before `second`.
    pub(crate) fn reached_both(&self, first: Reached, second: Reached) -> Reached {
        match (first.0, second.0) {
            (None, _) => second,
            (_, None) => first,
            (Some(_), Some(_)) => self.reached_leaf(ReachedNode::Both {
                first,
                second,
                may_not_end: self.may_not_end(first) || self.may_not_end(second),
                joins: self.calls_joins(first) || self.calls_joins(second),
                acting: self.acting(first).join(self.acting(second)),
            }),
        }
    }

    /// Whether what is reached holds what may not end.
    pub(crate) fn may_not_end(&self, reached: Reached) -> bool {
        reached.0.is_some_and(|id| match self.reached.get(id) {
            ReachedNode::MayNotEnd => true,
            ReachedNode::Call(_) | ReachedNode::Acting(_) => false,
            ReachedNode::Both { may_not_end, .. }
            | ReachedNode::Scope { may_not_end, .. }
            | ReachedNode::Masked { may_not_end, .. } => *may_not_end,
        })
    }

    pub(crate) fn calls_joins(&self, reached: Reached) -> bool {
        reached.0.is_some_and(|id| match self.reached.get(id) {
            ReachedNode::Call(call) => matches!(call.callee, Callee::Join(_)),
            ReachedNode::MayNotEnd | ReachedNode::Acting(_) => false,
            ReachedNode::Both { joins, .. }
            | ReachedNode::Scope { joins, .. }
            | ReachedNode::Masked { joins, .. } => *joins,
        })
    }

    /// Each call `reached` holds, in the order of the source, with what
    /// each argument is read through the labels around it and what the
    /// arguments of its instance binders name; only those of join points
    /// where `joins`. A loop over a stack of the nodes still to read, and
    /// of the labels whose bodies are in work.
    pub(crate) fn each_call(
        &self,
        reached: Reached,
        joins: bool,
        mut visit: impl FnMut(Callee, Option<&[Passed]>, &[Handed]) -> Result<(), Wrong>,
    ) -> Result<(), Wrong> {
        enum Next {
            Read(Reached),
            Leave,
        }
        let mut scopes: Vec<&[(u32, Passed)]> = Vec::new();
        let mut stack = vec![Next::Read(reached)];
        while let Some(next) = stack.pop() {
            let at = match next {
                Next::Read(at) => at,
                Next::Leave => {
                    scopes.pop();
                    continue;
                }
            };
            let Some(id) = at.0 else { continue };
            match self.reached.get(id) {
                ReachedNode::Call(call) => match (&call.arguments, scopes.is_empty()) {
                    (Some(arguments), false) => {
                        let read: Vec<Passed> = arguments
                            .iter()
                            .map(|passed| through_labels(passed, &scopes))
                            .collect();
                        visit(call.callee, Some(&read), &call.handed)?;
                    }
                    (arguments, _) => visit(call.callee, arguments.as_deref(), &call.handed)?,
                },
                ReachedNode::MayNotEnd | ReachedNode::Acting(_) => {}
                ReachedNode::Masked { inner, .. } => {
                    if !joins || self.calls_joins(*inner) {
                        stack.push(Next::Read(*inner));
                    }
                }
                ReachedNode::Both { first, second, .. } => {
                    if !joins || self.calls_joins(*second) {
                        stack.push(Next::Read(*second));
                    }
                    if !joins || self.calls_joins(*first) {
                        stack.push(Next::Read(*first));
                    }
                }
                ReachedNode::Scope { stands, inner, .. } => {
                    if !joins || self.calls_joins(*inner) {
                        scopes.push(stands);
                        stack.push(Next::Leave);
                        stack.push(Next::Read(*inner));
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether what a definition states it holds reaches its whole value:
    /// then it may not end (`held.rs`).
    fn holds_whole(&self, global: Global) -> bool {
        self.below(global, &[]) == Below::Whole
    }

    /// What may not end: an `unbounded` loop, or a mention of it.
    pub(crate) fn reached_may_not_end(&self) -> Reached {
        self.reached_leaf(ReachedNode::MayNotEnd)
    }

    /// What `typed` reached, with what it holds taken where it stands.
    pub(crate) fn standing(&self, typed: Typed) -> Reached {
        let answer = self.answer(typed);
        self.reached_both(answer.reached, self.taken(answer.held))
    }
}

impl Here<'_, '_> {
    /// Refuses what may not end where code has to end.
    pub(crate) fn ends_here(self, reached: Reached) -> Result<(), Refusal> {
        match self.world.may_not_end(reached) {
            true => Err(self.refuse(Wrong::MayNotEnd)),
            false => Ok(()),
        }
    }

    /// What an argument of `value` is, read where this question stands.
    fn passed(self, budget: &mut Budget, value: Value) -> Result<Passed, Refusal> {
        let world = self.world;
        let store = &world.store;
        let refuse = |wrong| self.refuse(wrong);
        // A variable a branch solved is still the variable: its pieces
        // are read off the refinements, not its head through them. What
        // waits on something else is read through them, as a call that
        // computes by what a branch learned.
        let plain = Reader {
            refinements: Refinements::NONE,
            ..self.reader()
        };
        let made_of_variable = |value: Value| match store.node(value) {
            Node::Waits {
                head: Head::Variable(level),
                spine,
            } => {
                let eliminations = store.eliminations(spine);
                eliminations
                    .iter()
                    .all(|elimination| {
                        matches!(elimination, Elimination::Apply(_) | Elimination::Project(_))
                    })
                    .then_some((level, eliminations))
            }
            _ => None,
        };
        let opened = plain.weak_head(&mut budget.work(), value).map_err(refuse)?;
        let made = match made_of_variable(opened) {
            Some(made) => Some(made),
            None => {
                let read = self
                    .reader()
                    .weak_head(&mut budget.work(), opened)
                    .map_err(refuse)?;
                made_of_variable(read)
            }
        };
        let Some((level, eliminations)) = made else {
            return Ok(Passed(Box::default()));
        };
        // Whether the value is below the variable, and whether it is so
        // only if that variable is a piece: it was applied.
        let (strict, applied) = match eliminations.first() {
            None => (false, false),
            Some(Elimination::Project(_)) => (true, false),
            Some(_) => (false, true),
        };
        // Each variable reached, and what each was taken out of: one loop
        // over the variables still to read, each read once.
        let refinements = world.refinements(self.asked.context);
        let mut reads = Vec::new();
        let mut seen: Set<(u32, bool, bool)> = Set::default();
        let mut stack = vec![(level, strict, applied)];
        while let Some((level, strict, applied)) = stack.pop() {
            if !seen.insert((level, strict, applied)) {
                continue;
            }
            budget.work().step().map_err(refuse)?;
            if !applied {
                reads.push(Origin {
                    level,
                    piece: strict,
                });
            }
            for whole in taken_from(world, refinements, level) {
                stack.push((whole, true, false));
            }
        }
        Ok(Passed(reads.into()))
    }
}

/// Each variable whose solution in `refinements` holds the variable of
/// `level` as a field: a constructor's past the parameters of its type, a
/// tuple's, or the rest of a number above zero. O(the refinements).
pub(crate) fn taken_from(world: &World<'_>, refinements: Refinements, level: u32) -> Vec<u32> {
    let store = &world.store;
    let field = store.variable(level);
    let mut wholes = Vec::new();
    let mut at = refinements;
    while let Some(id) = at.0 {
        let node = *store.refinements.get(id);
        at = node.rest;
        let holds = match store.node(node.value) {
            Node::Rigid {
                global, arguments, ..
            } => {
                let block = world.source(global.source);
                let parameters = match block.declaration(global.member) {
                    Some(Declaration::Constructor { former, .. }) => {
                        match block.declaration(former) {
                            Some(Declaration::Former { parameters, .. }) => parameters as usize,
                            _ => continue,
                        }
                    }
                    _ => continue,
                };
                store
                    .list(arguments)
                    .iter()
                    .skip(parameters)
                    .any(|&argument| argument == field)
            }
            Node::Tuple(fields) => store.list(fields).contains(&field),
            Node::Offset { rest, .. } => rest == field,
            _ => false,
        };
        if holds {
            wholes.push(node.level);
        }
    }
    wholes
}

/// What a mention of `global`, of the type `type_`, reaches where `here`
/// stands: a mention of a member of the block in work whose cycle is not
/// whole where it stands; and what it holds where the definition holds
/// what may not end, which its rule takes or passes on (`held.rs`).
pub(crate) fn mentioned(
    here: Here<'_, '_>,
    budget: &mut Budget,
    global: Global,
    type_: Value,
) -> Result<(Reached, Held), Refusal> {
    let world = here.world;
    let block = world.source(global.source);
    let mut reaching = Reaching::default();
    let mut held = Held::default();
    if block
        .termination(global.member)
        .is_some_and(|termination| !termination.holds.is_empty())
    {
        let head = here.weak_head(budget, type_)?;
        let function = matches!(world.store.node(head), Node::FunctionType { .. });
        held = world.mention_held(global, function);
    }
    // A `type` declared ahead reads as declared before its statement,
    // and the block holds it as the former it becomes.
    let of_cycle = global.source == Source::Work
        && matches!(
            block.declaration(global.member),
            Some(Declaration::Definition { .. } | Declaration::Declared { .. })
        )
        && !block
            .termination(global.member)
            .is_some_and(|termination| termination.closed < here.asked.clock.position);
    if of_cycle {
        reaching.add_reached(
            world,
            world.reached_leaf(ReachedNode::Call(Call {
                callee: Callee::Member(global.member),
                arguments: None,
                handed: Box::default(),
            })),
        );
    }
    Ok((reaching.reached(), held))
}

/// What a call reaches of its function, which `function` reached: a
/// mention of the cycle in work, or the name of a join point where
/// `join`, becomes a call with what each of `arguments` is, and what
/// those of the instance binders of `function_type` name.
pub(crate) fn called(
    here: Here<'_, '_>,
    budget: &mut Budget,
    (function, reached, join): (Term, Reached, bool),
    function_type: Value,
    arguments: &[Value],
) -> Result<Reached, Refusal> {
    let world = here.world;
    let uncalled = |at: Reached| match at.0.map(|id| world.reached.get(id)) {
        Some(ReachedNode::Call(Call {
            callee,
            arguments: None,
            ..
        })) => Some(*callee),
        _ => None,
    };
    // A mention reaches its call last, after what may not end.
    let (kept, callee) = match world.block.form(function) {
        Form::Variable(index) if join => (
            reached,
            Callee::Join(world.depth(here.asked.context) - 1 - index),
        ),
        Form::Mention(..) => match (uncalled(reached), reached.0.map(|id| world.reached.get(id))) {
            (Some(callee), _) => (Reached::default(), callee),
            (None, Some(ReachedNode::Both { first, second, .. })) => match uncalled(*second) {
                Some(callee) => (*first, callee),
                None => return Ok(reached),
            },
            _ => return Ok(reached),
        },
        _ => return Ok(reached),
    };
    let mut passed = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        passed.push(here.passed(budget, argument)?);
    }
    let handed = match callee {
        Callee::Member(_) => instances::handed(here, budget, function_type, arguments, &passed)?,
        Callee::Join(_) => Box::default(),
    };
    let call = world.reached_leaf(ReachedNode::Call(Call {
        callee,
        arguments: Some(passed.into()),
        handed,
    }));
    Ok(world.reached_both(kept, call))
}

/// Whether a call is smaller: `caller` and `callee` are the lists of the
/// two, and `argument` what the argument at a position of the callee is
/// of the caller's parameter at a position. O(the shorter list).
fn goes_down(caller: &[Measure], callee: &[Measure], argument: impl Fn(u32, u32) -> Step) -> bool {
    for pair in caller.iter().zip(callee) {
        match (*pair.0, *pair.1) {
            (Measure::Rank(from), Measure::Rank(to)) => {
                if to != from {
                    return to < from;
                }
            }
            (Measure::Parameter(own), Measure::Parameter(given)) => match argument(given, own) {
                Step::Piece => return true,
                Step::Same => {}
                Step::Other => return false,
            },
            _ => return false,
        }
    }
    false
}

/// What the argument at `given` of `passed` is of the parameter at `own`,
/// the parameters being the `count` levels from `first`.
fn step(passed: &[Passed], (first, count): (u32, u32), given: u32, own: u32) -> Step {
    match passed.get(given as usize) {
        Some(passed) if own < count => passed.of(first + own),
        _ => Step::Other,
    }
}

/// The binders of the function or function type `term` is as written.
fn written_binders(world: &World<'_>, term: Term) -> u32 {
    match world.block.form(term) {
        Form::Function { binders, .. } | Form::FunctionType { binders, .. } => binders.len() as u32,
        _ => 0,
    }
}

/// Checks what the declared type and the body of `member`, a definition
/// of the block in work, reached against what the block states of how it
/// ends.
pub(crate) fn member_ends(
    world: &World<'_>,
    member: Member,
    declared: (Term, Typed),
    body: (Term, Typed),
) -> Result<(), Refusal> {
    let refuse = |wrong| world.member_fault(member, wrong);
    let block = world.block;
    let own = block
        .termination(member)
        .ok_or_else(|| refuse(Wrong::Position))?;
    let written = block
        .written(member)
        .ok_or_else(|| refuse(Wrong::Position))?;
    if written.defined >= own.closed {
        return Err(refuse(Wrong::Position));
    }
    for (term, typed) in [declared, body] {
        let parameters = written_binders(world, term);
        world
            .each_call(
                world.answer(typed).reached,
                false,
                |callee, arguments, _| {
                    let Callee::Member(callee) = callee else {
                        return Ok(());
                    };
                    let other = block.termination(callee).ok_or(Wrong::Recursion)?;
                    if other.closed < own.closed {
                        return Ok(());
                    }
                    let smaller = other.closed == own.closed
                        && arguments.is_some_and(|passed| {
                            goes_down(&own.order, &other.order, |given, at| {
                                step(passed, (0, parameters), given, at)
                            })
                        });
                    match smaller {
                        true => Ok(()),
                        false => Err(Wrong::Recursion),
                    }
                },
            )
            .map_err(refuse)?;
    }
    let global = Global {
        source: Source::Work,
        member,
    };
    // A stated path through a definition below a path that is not empty
    // names one whose cycle was whole before, so no reading of the
    // grammar makes a path longer around a cycle.
    for place in &own.holds {
        if let Some((Target::Own(other), from)) = &place.through
            && !from.is_empty()
            && block
                .termination(*other)
                .is_none_or(|other| other.closed >= own.closed)
        {
            return Err(refuse(Wrong::Malformed));
        }
    }
    if world.may_not_end(world.answer(body.1).reached) && !world.holds_whole(global) {
        return Err(refuse(Wrong::MayNotEnd));
    }
    // What its value, or its function's result, holds is stated: a
    // stated path is a prefix of each place, with everything below it,
    // or the same path through the same definition.
    for place in world.places(world.answer(body.1).held) {
        if !world.place_holds(&place) {
            continue;
        }
        let covered = own.holds.iter().any(|stated| {
            place.at.starts_with(&stated.at)
                && match &stated.through {
                    None => true,
                    Some((target, from)) => {
                        place.applied
                            && stated.at == place.at
                            && world.resolved(Source::Work, *target) == place.global
                            && *from == place.path
                    }
                }
        });
        if !covered {
            return Err(refuse(Wrong::MayNotEnd));
        }
    }
    Ok(())
}

/// Checks each call of the join point named at `level`, whose function
/// is `value`, inside that function: it goes down by the positions of
/// `order`.
pub(crate) fn join_ends(
    here: Here<'_, '_>,
    level: u32,
    order: &[u32],
    (value, typed): (Term, Typed),
) -> Result<(), Refusal> {
    let world = here.world;
    let measures: Vec<Measure> = order.iter().map(|&at| Measure::Parameter(at)).collect();
    let parameters = written_binders(world, value);
    world
        .each_call(world.answer(typed).reached, true, |callee, arguments, _| {
            if callee != Callee::Join(level) {
                return Ok(());
            }
            let passed = arguments.unwrap_or_default();
            let smaller = goes_down(&measures, &measures, |given, at| {
                step(passed, (level + 1, parameters), given, at)
            });
            match smaller {
                true => Ok(()),
                false => Err(Wrong::Recursion),
            }
        })
        .map_err(|wrong| here.refuse(wrong))
}

/// The labels a sequence bound so far, by the levels of their names:
/// what is read after one is its body, which never calls it.
#[derive(Clone, Default, Debug)]
pub(crate) struct Labels {
    levels: Vec<u32>,
    /// For each label, what was reached before its body, and what its
    /// parameters stand for.
    bodies: Vec<(Reaching, Stands)>,
}

/// What each parameter of a label, by its level, stands for.
type Stands = Box<[(u32, Passed)]>;

impl Labels {
    /// Refuses a call of a label bound so far that a part reached.
    pub(crate) fn none_called(&self, here: Here<'_, '_>, reached: Reached) -> Result<(), Refusal> {
        let world = here.world;
        if self.levels.is_empty() || !world.calls_joins(reached) {
            return Ok(());
        }
        world
            .each_call(reached, true, |callee, _, _| match callee {
                Callee::Join(level) if self.levels.contains(&level) => Err(Wrong::Recursion),
                _ => Ok(()),
            })
            .map_err(|wrong| here.refuse(wrong))
    }
}

/// Whether an argument of what may not end stands at an erased binder:
/// one marked `ghost`, or whose type is a proposition or a sort.
pub(crate) fn erased_binder(
    here: Here<'_, '_>,
    budget: &mut Budget,
    mark: Option<luminus_terms::Class>,
    type_: Value,
) -> Result<bool, Refusal> {
    use luminus_terms::Class;
    if matches!(mark, Some(Class::Ghost | Class::Proposition)) {
        return Ok(true);
    }
    let head = here.weak_head(budget, type_)?;
    if matches!(here.world.store.node(head), Node::Sort { .. }) {
        return Ok(true);
    }
    here.reader()
        .is_proposition(&mut budget.work(), type_)
        .map_err(|wrong| here.refuse(wrong))
}

/// What an argument is read through the labels whose bodies hold it,
/// innermost last: a parameter of one is also what it stands for, read
/// through the labels around that one. Each step goes out by one label.
fn through_labels(passed: &Passed, scopes: &[&[(u32, Passed)]]) -> Passed {
    let mut read = Vec::new();
    let mut stack: Vec<(Origin, usize)> = passed
        .0
        .iter()
        .map(|&origin| (origin, scopes.len()))
        .collect();
    while let Some((origin, within)) = stack.pop() {
        read.push(origin);
        let found = scopes[..within]
            .iter()
            .enumerate()
            .rev()
            .find_map(|(at, stands)| {
                stands
                    .iter()
                    .find(|(level, _)| *level == origin.level)
                    .map(|(_, given)| (at, given))
            });
        if let Some((at, given)) = found {
            for stood in &given.0 {
                stack.push((
                    Origin {
                        level: stood.level,
                        piece: origin.piece || stood.piece,
                    },
                    at,
                ));
            }
        }
    }
    Passed(read.into())
}

/// What each parameter of a label stands for: of every call of it the
/// entry holds, the variables each call gives it or a piece of, a piece
/// where every call gives a piece.
fn stands_for(
    world: &World<'_>,
    level: u32,
    parameters: u32,
    entry: Reached,
) -> Result<Stands, Wrong> {
    let mut given: Vec<Option<Vec<Origin>>> = vec![None; parameters as usize];
    world.each_call(entry, true, |callee, arguments, _| {
        if callee != Callee::Join(level) {
            return Ok(());
        }
        let arguments = arguments.unwrap_or_default();
        for (position, least) in given.iter_mut().enumerate() {
            let passed = arguments
                .get(position)
                .map_or(&[][..], |passed| &passed.0[..]);
            *least = Some(match least.take() {
                None => passed.to_vec(),
                Some(before) => before
                    .into_iter()
                    .filter_map(|origin| {
                        let mut kept: Option<Origin> = None;
                        for other in passed.iter().filter(|other| other.level == origin.level) {
                            let piece = origin.piece && other.piece;
                            kept = Some(Origin {
                                level: origin.level,
                                piece: kept.map_or(piece, |kept| kept.piece || piece),
                            });
                        }
                        kept
                    })
                    .collect(),
            });
        }
        Ok(())
    })?;
    Ok(given
        .into_iter()
        .enumerate()
        .filter_map(|(position, least)| {
            least.map(|origins| (level + 1 + position as u32, Passed(origins.into())))
        })
        .collect())
}

impl Labels {
    /// The body of the label named at `level`, of `parameters`, begins:
    /// what follows reads its parameters as what the calls of `entry`
    /// gave them. What was reached before is kept to close it around.
    pub(crate) fn label_body(
        &mut self,
        here: Here<'_, '_>,
        (level, parameters): (u32, u32),
        entry: Reached,
        reaching: &mut Reaching,
    ) -> Result<(), Refusal> {
        let stands =
            stands_for(here.world, level, parameters, entry).map_err(|wrong| here.refuse(wrong))?;
        self.levels.push(level);
        self.bodies.push((std::mem::take(reaching), stands));
        Ok(())
    }

    /// What the sequence reached, each label's body closed around what
    /// followed it.
    pub(crate) fn closed(self, world: &World<'_>, reaching: Reaching) -> Reaching {
        let mut inner = reaching;
        for (mut before, stands) in self.bodies.into_iter().rev() {
            if inner.reached().0.is_some() {
                let scope = ReachedNode::Scope {
                    stands,
                    inner: inner.reached(),
                    may_not_end: world.may_not_end(inner.reached()),
                    joins: world.calls_joins(inner.reached()),
                    acting: world.acting(inner.reached()),
                };
                before.add_reached(world, world.reached_leaf(scope));
            }
            inner = before;
        }
        inner
    }
}
