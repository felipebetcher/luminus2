//! Termination (`language/syntax.md`, Termination; `language/values.md`,
//! `loop`, How it ends): every recursion goes down by a list the block
//! states, and what may not end stands only where code runs.
//!
//! **What an answer carries.** Beside its type, an answer reaches
//! (`Reached`): each mention of a member of the block in work whose cycle
//! is not whole where it stands, with what each argument is where the
//! mention is the function of a call; each call of a join point, with
//! its arguments; and whether the term holds what may not end. Beside
//! it, what its value holds that may not end (`held.rs`); the two are
//! its share of the answer (`Ends`, `answers.rs`). A rule's parts are
//! joined (`Ending`) in O(1): a node holds two others, and a walk reads
//! the leaves in the order of the source. A leaf keeps the node of the
//! source its question stands for (`Asked::node`): what is refused of it,
//! a call not smaller or what may not end where code has to end, is said
//! at the first such leaf in the order of the source.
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
//! **The block the elaborator writes** states no lists and no places
//! while its members are read: they are found from the calls of its whole
//! cycle and what its bodies hold, so a member's attempt cannot read them.
//! It checks what needs no list, a mention that is no call and a callee
//! whose cycle closed earlier, and tells each other call with what its
//! arguments are of the caller's parameters (`CallsTold`), and each place
//! its value holds what may not end (`HoldsTold`), facts of the block read
//! whole by its try, which finds the lists and gathers the places. So for a join point: its order in the term is
//! not read, and the calls of it inside its function are told by the hole
//! its function's kind is (`JoinCallsTold`), read whole by its member's
//! work, which writes the order found into the term it settles. A loop
//! that calls itself refuses a key there as it does with an order. The
//! block handed in states them all, and is checked here as any other.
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
//! stands in no type nor any part placed erased (`Stands::Erased`), no argument of an erased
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

pub(crate) mod held;
pub(crate) mod instances;

use luminus_rules::{
    ContentOrder, Datum, Fact, FrozenArray, FrozenList, FrozenMap, Hole, InRun, Refusal, Total,
    owned, region, tells, waits, whole_value,
};

use luminus_structures::{Array, Boxed, Contents, Handle, InternedSet};
use luminus_terms::{Declaration, Form, Kind, Measure, Member, SourcePlace, Target, Term};

use self::held::{Below, Held};
use self::instances::Handed;
use crate::World;
use crate::evaluate::Reader;
use crate::features::Here;
use crate::features::answers::{Builds, Event, Role, Stands};
use crate::features::block::ElaborateBlock;
use crate::propositions::erased_binder;
use crate::values::{Elimination, Global, Head, Node, Refinements, Source, Value, WeakHead};
use crate::world::{Asked, Typed, Wrong};

/// What an answer carries of termination: what it reaches, and what its
/// value holds that may not end (`held.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Ends {
    pub(crate) reached: Reached,
    pub(crate) held: Held,
}

impl Ends {
    /// Whether what a term reaches, with what its value holds taken
    /// where it stands, may not end.
    pub(crate) fn may_not_end_standing(self, world: &World<'_>) -> bool {
        world.may_not_end(world.reached_both(self.reached, world.taken(self.held, None)))
    }
}

/// What a term reaches of the cycles around it: nothing, or a node.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Reached(pub(crate) Option<Handle<ReachedNode>>);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ReachedNode {
    Call(Call),
    /// An `unbounded` loop or a mention of a definition that may not end,
    /// at the node of the source the question that met it stands for.
    MayNotEnd(Option<SourcePlace>),
    /// What two parts reached, the first in the source first, and
    /// whether any leaf below may not end or calls a join point.
    Both {
        first: Reached,
        second: Reached,
        may_not_end: bool,
        joins: bool,
    },
    /// The body of a label, inside which each parameter of the label,
    /// by its level, stands for what every call of the entry gave it;
    /// and whether any leaf below may not end or calls a join point.
    Scope {
        stands: Standing,
        inner: Reached,
        may_not_end: bool,
        joins: bool,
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
    /// The node of the source the question of the mention or the call
    /// stands for: a refusal of it is said there.
    pub(crate) at: Option<SourcePlace>,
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
struct Reaching(Reached);

impl Reaching {
    pub(crate) fn add_reached(&mut self, world: &World<'_>, reached: Reached) {
        self.0 = world.reached_both(self.0, reached);
    }

    pub(crate) fn reached(self) -> Reached {
        self.0
    }
}

/// What the parts of a rule reached and what its value holds, as they
/// are placed (`answers.rs`).
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Ending {
    reaching: Reaching,
    /// What the value holds: what each part whose value is the rule's
    /// holds.
    held: Held,
    /// The fields of the value built, each with what it holds.
    fields: Array<(u32, Held)>,
    labels: Labels,
    /// The function of a call, and what each argument reaches where it
    /// stands, until the call is told.
    callee: Ends,
    arguments: Array<Reached>,
    /// What the name the last part binds holds (`held.rs`).
    bound: Held,
}

impl Ending {
    fn add(&mut self, world: &World<'_>, reached: Reached) {
        self.reaching.add_reached(world, reached);
    }

    /// What a branch of the rule starts from: the labels bound so far,
    /// which it calls none of.
    pub(crate) fn branch(&self) -> Ending {
        Ending {
            labels: Labels {
                levels: self.labels.levels,
                bodies: Array::new(),
            },
            ..Ending::default()
        }
    }

    /// What `other`, read after what was placed, reached and holds.
    pub(crate) fn absorb(mut self, world: &World<'_>, other: Ending) -> Ending {
        let reached = other.labels.closed(world, other.reaching).reached();
        self.add(world, reached);
        self.held = world.held_both(self.held, other.held);
        self.fields = self
            .fields
            .extended(other.fields.read(world).iter().copied(), world);
        self
    }

    /// Two branches: what either reached, the first first, and what
    /// either holds.
    pub(crate) fn join(self, world: &World<'_>, other: Ending) -> Ending {
        self.absorb(world, other)
    }

    /// What the name the last part bound holds.
    pub(crate) fn bound(&self) -> Held {
        self.bound
    }

    /// The share of the answer: each label's body closed around what
    /// followed it, and what the value holds.
    pub(crate) fn answer(self, world: &World<'_>) -> Ends {
        let held = world.held_both(
            self.held,
            world.built_held(self.fields.read(world).iter().copied()),
        );
        Ends {
            reached: self.labels.closed(world, self.reaching).reached(),
            held,
        }
    }
}

/// Takes what `typed` reaches and holds where `stands` says, read where
/// `asked` stands.
#[waits]
pub(crate) fn place<'w, 'b>(
    asked: Asked,
    (mut ending, typed, stands): (Ending, Typed, Stands),
    world: &'w World<'b>,
) -> Result<Ending, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let answer = world.answer(typed).ends;
    // A label's body never calls it.
    ending.labels.none_called(here, answer.reached)?;
    ending.bound = Held::default();
    placed(here, ending, (typed, stands), answer).await
}

/// What `ending` is once `typed`, whose ends are `answer`, is placed as
/// `stands` says.
#[waits]
fn placed<'w, 'b>(
    here: Here<'w, 'b>,
    ending: Ending,
    (typed, stands): (Typed, Stands),
    answer: Ends,
) -> Result<Ending, Refusal> {
    let world = here.world;
    let met = world.node_asked(here.asked);
    let mut ending = ending;
    match stands {
        // What stands where nothing runs has to end.
        Stands::Erased => {
            let standing = world.standing(typed, met);
            ending.add(world, standing);
            here.ends_here(standing)?;
        }
        Stands::Value => {
            ending.add(world, answer.reached);
            ending.held = world.held_both(ending.held, answer.held);
        }
        Stands::Binder(_) | Stands::Taken(_) | Stands::TakenApart => {
            ending.add(world, world.standing(typed, met))
        }
        Stands::Field { field, .. } => {
            ending.add(world, answer.reached);
            ending.fields = ending.fields.with((field, answer.held), world);
        }
        // An argument of a type former, or of a constructor's parameter,
        // holds nothing where it stands; a constructor's field holds what
        // the argument holds, under it; any other argument is taken. What
        // may not end is given to no erased binder.
        Stands::Argument { at, role, .. } => {
            let reached = match role {
                Role::Former | Role::Parameter => answer.reached,
                Role::Field(field) => {
                    ending.fields = ending.fields.with((field, answer.held), world);
                    answer.reached
                }
                Role::Given => world.standing(typed, met),
            };
            if world.may_not_end(world.standing(typed, met))
                && erased_binder(here.reader(), at.mark, at.type_)
                    .await
                    .map_err(|wrong| here.refuse(wrong))?
            {
                let reached = match role {
                    Role::Given => here.standing_where_ends(typed, at.type_).await?,
                    _ => reached,
                };
                here.ends_here(reached)?;
            }
            ending.arguments = ending.arguments.with(reached, world);
        }
        Stands::Callee => ending.callee = answer,
        Stands::Projected(field) => {
            ending.add(world, answer.reached);
            let (held, taken) = world.field_held(answer.held, field, met);
            ending.add(world, taken);
            ending.held = world.held_both(ending.held, held);
        }
        // A `ghost` binding is erased, and has to end; another gives its
        // name what its value holds.
        Stands::Bound { type_, ghost, .. } => {
            ending.add(world, answer.reached);
            ending.bound = match ghost {
                true => {
                    here.ends_here(here.standing_where_ends(typed, type_).await?)?;
                    Held::default()
                }
                false => {
                    let (local, taken) = world.bound_held(answer.held, met);
                    ending.add(world, taken);
                    local
                }
            };
        }
        Stands::Opened { .. } => {
            ending.add(world, answer.reached);
            let (local, taken) = world.bound_held(answer.held, met);
            ending.add(world, taken);
            ending.bound = local;
        }
        // Each call of a join point with an order inside its function
        // goes down by it; one `unbounded` may not end.
        // Where the elaborator's block states no order yet, the calls are
        // told for its work to find one.
        Stands::JoinFunction { level, term, order } => {
            ending.add(world, world.standing(typed, met));
            match order {
                Some(order) => {
                    let parameters = written_binders(here, (here.asked.source, term)).await?;
                    match world.elaborating() {
                        true => tell_join_calls(here, level, (parameters, term, typed)).await?,
                        false => join_ends(here, level, order.read(world), (parameters, typed))?,
                    }
                }
                None => ending.add(world, world.reached_may_not_end(met)),
            }
        }
        // The entry jumps to the label; what follows is its body.
        Stands::LabelEntry { level, parameters } => {
            ending.add(world, answer.reached);
            ending.held = world.held_both(ending.held, answer.held);
            ending.labels.label_body(
                here,
                (level, parameters),
                answer.reached,
                &mut ending.reaching,
            )?;
        }
        // The body of a function that is erased or tracked has to end,
        // and takes what it holds there. The result of the function a
        // definition that runs is holds what the definition holds; any
        // other function's result is taken.
        Stands::Body(body) => match (
            matches!(body.kind, Kind::Runs | Kind::Checked),
            body.of_member,
        ) {
            (false, _) => {
                let reached = here.standing_where_ends(typed, body.result).await?;
                here.ends_here(reached)?;
                ending.add(world, reached);
            }
            (true, true) => {
                ending.add(world, answer.reached);
                ending.held = answer.held;
            }
            (true, false) => ending.add(world, world.standing(typed, met)),
        },
    }
    Ok(ending)
}

/// Takes what `event` says, read where `asked` stands.
#[waits]
pub(crate) fn event<'w, 'b>(
    asked: Asked,
    (ending, event): (Ending, Event),
    world: &'w World<'b>,
) -> Result<Ending, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    taken_event(here, ending, event).await
}

/// What `ending` is once it takes what `event` says.
#[waits]
fn taken_event<'w, 'b>(
    here: Here<'w, 'b>,
    ending: Ending,
    event: Event,
) -> Result<Ending, Refusal> {
    let world = here.world;
    let asked = here.asked;
    let at = world.node_asked(asked);
    let mut ending = ending;
    match event {
        // A binding is transparent: its name holds what its value held.
        Event::Variable(index) => ending.held = world.variable(asked.context, index).held,
        Event::Mention { global, type_ } => {
            let (reached, held) = mentioned(here, global, type_).await?;
            ending.add(world, reached);
            ending.held = held;
        }
        Event::Call(call) => {
            let reached = called(
                here,
                (call.function, ending.callee.reached, call.join.is_some()),
                call.type_,
                world.store.list(call.values),
            )
            .await?;
            ending.add(world, reached);
            for &reached in ending.arguments.read(world) {
                ending.add(world, reached);
            }
            ending.arguments = Array::new();
            if call.builds == Builds::Nothing {
                let (held, taken) = world.called_held(ending.callee.held, at);
                ending.add(world, taken);
                ending.held = held;
            }
        }
        // What the branches reach was taken where they met
        // (`answers::branches`).
        Event::Branches { .. }
        | Event::Binds(_)
        | Event::Moves
        | Event::Fields(_)
        | Event::Through(_)
        | Event::Close => {}
    }
    Ok(ending)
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
            }),
        }
    }

    /// Whether what is reached holds what may not end.
    pub(crate) fn may_not_end(&self, reached: Reached) -> bool {
        reached.0.is_some_and(|id| match self.reached.get(id) {
            ReachedNode::MayNotEnd(_) => true,
            ReachedNode::Call(_) => false,
            ReachedNode::Both { may_not_end, .. } | ReachedNode::Scope { may_not_end, .. } => {
                *may_not_end
            }
        })
    }

    pub(crate) fn calls_joins(&self, reached: Reached) -> bool {
        reached.0.is_some_and(|id| match self.reached.get(id) {
            ReachedNode::Call(call) => matches!(call.callee, Callee::Join(_)),
            ReachedNode::MayNotEnd(_) => false,
            ReachedNode::Both { joins, .. } | ReachedNode::Scope { joins, .. } => *joins,
        })
    }

    /// Each call `reached` holds, in the order of the source, with what
    /// each argument is read through the labels around it, what the
    /// arguments of its instance binders name and where it stands; only
    /// those of join points where `joins`. A loop over a stack of the
    /// nodes still to read, and of the labels whose bodies are in work.
    pub(crate) fn each_call(
        &self,
        reached: Reached,
        joins: bool,
        mut visit: impl FnMut(
            Callee,
            Option<&[Passed]>,
            &[Handed],
            Option<SourcePlace>,
        ) -> Result<(), Wrong>,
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
                        visit(call.callee, Some(&read), &call.handed, call.at)?;
                    }
                    (arguments, _) => {
                        visit(call.callee, arguments.as_deref(), &call.handed, call.at)?
                    }
                },
                ReachedNode::MayNotEnd(_) => {}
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

    /// What may not end, met at `at`: an `unbounded` loop, or a mention
    /// of it.
    pub(crate) fn reached_may_not_end(&self, at: Option<SourcePlace>) -> Reached {
        self.reached_leaf(ReachedNode::MayNotEnd(at))
    }

    /// What `typed` reached, with what it holds taken where it stands:
    /// at the part, else at `at`.
    pub(crate) fn standing(&self, typed: Typed, at: Option<SourcePlace>) -> Reached {
        let answer = self.answer(typed).ends;
        let at = self.typed_node(typed).or(at);
        self.reached_both(answer.reached, self.taken(answer.held, at))
    }

    /// Where the first leaf of `reached` in the order of the source that
    /// may not end stands, where it may not end. A walk down the nodes
    /// that may not end, O(the depth of the first such leaf).
    pub(crate) fn first_may_not_end(&self, reached: Reached) -> Option<Option<SourcePlace>> {
        let mut at = reached;
        loop {
            match self.reached.get(at.0?) {
                ReachedNode::MayNotEnd(place) => return Some(*place),
                ReachedNode::Call(_) => return None,
                ReachedNode::Both { first, second, .. } => {
                    at = match self.may_not_end(*first) {
                        true => *first,
                        false => *second,
                    }
                }
                ReachedNode::Scope { inner, .. } => at = *inner,
            }
        }
    }
}

impl Here<'_, '_> {
    /// Refuses what may not end where code has to end, at the first leaf
    /// in the order of the source that may not end.
    pub(crate) fn ends_here(self, reached: Reached) -> Result<(), Refusal> {
        match self.world.first_may_not_end(reached) {
            Some(at) => Err(self.refuse_at(at, Wrong::MayNotEnd)),
            None => Ok(()),
        }
    }

    /// What an argument of `value` is, read where this question stands.
    #[waits]
    fn passed(self, value: Value) -> Result<Passed, Refusal> {
        let world = self.world;
        let store = &world.store;
        let refuse = move |wrong| self.refuse(wrong);
        // A variable a branch solved is still the variable: its pieces
        // are read off the refinements, not its head through them. What
        // waits on something else is read through them, as a call that
        // computes by what a branch learned.
        let plain = Reader {
            refinements: Refinements::NONE,
            ..self.reader()
        };
        let made_of_variable = move |value: WeakHead| match store.node(value) {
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
        let opened = plain.weak_head(value).await.map_err(refuse)?;
        let made_at_once = made_of_variable(opened).is_some();
        let read = match made_at_once {
            true => opened,
            false => self
                .reader()
                .weak_head(opened.value())
                .await
                .map_err(refuse)?,
        };
        // Whether the value is below the variable, and whether it is so
        // only if that variable is a piece: it was applied.
        let made = made_of_variable(read).map(|(level, eliminations)| {
            let (strict, applied) = match eliminations.first() {
                None => (false, false),
                Some(Elimination::Project(_)) => (true, false),
                Some(_) => (false, true),
            };
            (level, strict, applied)
        });
        let Some((level, strict, applied)) = made else {
            return Ok(Passed(Box::default()));
        };
        // Each variable reached, and what each was taken out of: one loop
        // over the variables still to read, each read once.
        let region = self.reader().region;
        let mut reads = FrozenArray::new();
        let mut seen: FrozenMap<(u32, bool, bool), ()> = FrozenMap::new();
        // A stack: its first `size` items.
        let mut stack = FrozenList::new().push(region, (level, strict, applied));
        let mut size = 1;
        while size > 0 {
            size -= 1;
            let (level, strict, applied) = stack.get(size).expect("an item of the stack");
            if seen.get(&(level, strict, applied)).is_some() {
                continue;
            }
            seen = seen.insert(region, (level, strict, applied), ());
            if !applied {
                reads = reads.push(
                    region,
                    Origin {
                        level,
                        piece: strict,
                    },
                );
            }
            let wholes = self.reader().taken_from(level).await.map_err(refuse)?;
            for &whole in wholes {
                stack = match size < stack.len() {
                    true => stack.set(region, size, (whole, true, false)),
                    false => stack.push(region, (whole, true, false)),
                };
                size += 1;
            }
        }
        Ok(Passed(reads.read().into()))
    }
}

/// What a mention of `global`, of the type `type_`, reaches where `here`
/// stands: a mention of a member of the block in work whose cycle is not
/// whole where it stands; and what it holds where the definition holds
/// what may not end, which its rule takes or passes on (`held.rs`).
#[waits]
pub(crate) fn mentioned<'w, 'b>(
    here: Here<'w, 'b>,
    global: Global,
    type_: Value,
) -> Result<(Reached, Held), Refusal> {
    let world = here.world;
    let block = world.source(global.source);
    let held = if block
        .termination(global.member)
        .is_some_and(|termination| !termination.holds.is_empty())
    {
        let head = here
            .weak_head(type_)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        let function = matches!(world.store.node(head), Node::FunctionType { .. });
        world.mention_held(global, function)
    } else {
        Held::default()
    };
    let mut reaching = Reaching::default();
    // A `type` declared ahead reads as declared before its statement,
    // and the block holds it as the former it becomes.
    let declared = match global.source {
        Source::Work => here
            .reader()
            .declaration_whole(global)
            .await
            .map_err(|wrong| here.refuse(wrong))?,
        _ => None,
    };
    let of_cycle = global.source == Source::Work
        && matches!(
            declared,
            Some((
                Declaration::Definition { .. } | Declaration::Declared { .. },
                _
            ))
        )
        && !block
            .termination(global.member)
            .is_some_and(|termination| here.asked.clock.closes(termination.closed));
    if of_cycle {
        reaching.add_reached(
            world,
            world.reached_leaf(ReachedNode::Call(Call {
                callee: Callee::Member(global.member),
                arguments: None,
                handed: Box::default(),
                at: world.node_asked(here.asked),
            })),
        );
    }
    Ok((reaching.reached(), held))
}

/// What a call reaches of its function, which `function` reached: a
/// mention of the cycle in work, or the name of a join point where
/// `join`, becomes a call with what each of `arguments` is, and what
/// those of the instance binders of `function_type` name.
#[waits]
pub(crate) fn called<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    (function, reached, join): (Term, Reached, bool),
    function_type: Value,
    arguments: &'a [Value],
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
    // A mention reaches its call last, after what may not end. A function
    // that is a hole is the term written there.
    let form = here
        .reader()
        .form_through(here.asked.source, function)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let (kept, callee) = match form {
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
    let mut passed: &[&Passed] = &[];
    for at in 0..arguments.len() {
        let argument = here.passed(arguments[at]).await?;
        passed = here.with(passed, here.own(argument));
    }
    let handed = match callee {
        Callee::Member(_) => instances::handed(here, function_type, arguments, passed).await?,
        Callee::Join(_) => Box::default(),
    };
    let call = world.reached_leaf(ReachedNode::Call(Call {
        callee,
        arguments: Some(passed.iter().map(|&passed| passed.clone()).collect()),
        handed,
        at: world.node_asked(here.asked),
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

/// The binders of the function or function type `term`, of `source`, is
/// as written, a hole read as the term it stands for.
#[waits]
pub(crate) fn written_binders<'w, 'b>(
    here: Here<'w, 'b>,
    (source, term): (Source, Term),
) -> Result<u32, Refusal> {
    let form = here
        .reader()
        .form_through(source, term)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(match form {
        Form::Function { binders, .. } | Form::FunctionType { binders, .. } => binders.len() as u32,
        _ => 0,
    })
}

/// Checks what the declared type and the body of `member`, a definition
/// of the block in work, reached against what the block states of how it
/// ends: each with how many binders it is written with
/// (`written_binders`). Where the elaborator writes the block, which
/// states no lists and no places yet, each call of the cycle and each
/// place its value holds are given back to be told (`CallsTold`,
/// `HoldsTold`) in place of being read against them.
pub(crate) fn member_ends(
    world: &World<'_>,
    member: Member,
    declared: (Typed, u32),
    body: (Typed, u32),
) -> Result<EndsTold, Refusal> {
    let refuse = |wrong| world.member_fault(member, wrong);
    // A refusal of what was met at a node of the source is said there.
    let refuse_at = |at: Option<SourcePlace>, wrong| match at {
        Some(place) => world.node_fault(member, place, wrong),
        None => refuse(wrong),
    };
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
    let unstated = world.elaborating();
    let mut told = Vec::new();
    for (typed, parameters) in [declared, body] {
        // The call visited last, the one refused where one is.
        let mut met = None;
        world
            .each_call(
                world.answer(typed).ends.reached,
                false,
                |callee, arguments, _, at| {
                    met = at;
                    let Callee::Member(callee) = callee else {
                        return Ok(());
                    };
                    let other = block.termination(callee).ok_or(Wrong::NotSmaller)?;
                    if other.closed < own.closed {
                        return Ok(());
                    }
                    let Some(passed) = arguments else {
                        return Err(Wrong::NotACall);
                    };
                    if other.closed != own.closed {
                        return Err(Wrong::NotSmaller);
                    }
                    if unstated {
                        told.push(CallTold::of(member, callee, passed, parameters));
                        return Ok(());
                    }
                    let smaller = goes_down(&own.order, &other.order, |given, at| {
                        step(passed, (0, parameters), given, at)
                    });
                    match smaller {
                        true => Ok(()),
                        false => Err(Wrong::NotSmaller),
                    }
                },
            )
            .map_err(|wrong| refuse_at(met, wrong))?;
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
    let calls = CallsToldSet(world.call_sets.of(told));
    let may_not_end = world.may_not_end(world.answer(body.0).ends.reached);
    let places = world
        .places(world.answer(body.0).ends.held)
        .into_iter()
        .filter(|place| world.place_holds(place));
    // Where the block states no places, each is told: the whole value
    // where the body may not end, and each place it holds, through the
    // definition it names where it is of that one's called result.
    if unstated {
        let whole = may_not_end.then_some(HoldTold {
            member,
            at: Box::default(),
            through: None,
        });
        let held = places.map(|place| HoldTold {
            member,
            through: place.applied.then(|| (place.global, place.path.clone())),
            at: place.at,
        });
        let holds = HoldsToldSet(world.hold_sets.of(whole.into_iter().chain(held)));
        return Ok(EndsTold { calls, holds });
    }
    if may_not_end && !world.holds_whole(global) {
        let at = world.first_may_not_end(world.answer(body.0).ends.reached);
        return Err(refuse_at(at.flatten(), Wrong::MayNotEnd));
    }
    // What its value, or its function's result, holds is stated: a
    // stated path is a prefix of each place, with everything below it,
    // or the same path through the same definition.
    for place in places {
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
    Ok(EndsTold {
        calls,
        holds: HoldsToldSet(InternedSet::EMPTY),
    })
}

/// What a member's attempt tells of how it ends, where the elaborator's
/// block states nothing of it yet.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EndsTold {
    pub(crate) calls: CallsToldSet,
    pub(crate) holds: HoldsToldSet,
}

/// A place a member's value, or its function's result, holds what may
/// not end, where the block states no places: at the fields `at`,
/// everything below them, or what that definition, of an earlier cycle,
/// holds below that path of its own.
#[derive(Clone, PartialEq, Eq, Hash, Debug, luminus_rules::ContentOrder)]
pub struct HoldTold {
    pub member: Member,
    pub at: Box<[u32]>,
    pub through: Option<(Global, Box<[u32]>)>,
}

/// The places the members' attempts told: one fact of the elaborator's
/// block, read whole by its try, a set whose join is the union.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
pub(crate) struct HoldsTold;

/// A set of places told, one handle for equal items (`World::hold_sets`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct HoldsToldSet(InternedSet<HoldTold>);

impl HoldsToldSet {
    pub(crate) fn is_empty(self) -> bool {
        self.0 == InternedSet::EMPTY
    }
}

impl Fact for HoldsTold {
    type Holds = HoldsToldSet;
    type Read = luminus_rules::ReadWhole;
}

impl<'b> Total<World<'b>> for HoldsToldSet {
    fn least() -> HoldsToldSet {
        HoldsToldSet(InternedSet::EMPTY)
    }
    fn union(self, other: HoldsToldSet, world: &World<'b>) -> HoldsToldSet {
        HoldsToldSet(world.hold_sets.union(self.0, other.0))
    }
}

impl World<'_> {
    /// Tells the elaborator's block the places `told` of a member's
    /// attempt, where it states none.
    pub(crate) fn tell_holds(&self, told: HoldsToldSet) -> luminus_rules::Handed<()> {
        tells::<HoldsTold>().tell(ElaborateBlock, HoldsTold, told)
    }

    /// The places the members' attempts told, in the order by structure.
    pub fn holds_told_items(&self, told: HoldsToldSet) -> Vec<HoldTold> {
        let contents = Contents::of(luminus_rules::Runs::stores(self));
        self.hold_sets
            .items_by(told.0, |one, other| one.content_cmp(other, &contents))
            .into_iter()
            .cloned()
            .collect()
    }

    /// The block and the member a definition another block holds is, for
    /// a block that names it by an import; none for one of the block in
    /// work.
    pub fn global_block(
        &self,
        global: Global,
    ) -> Option<(&std::sync::Arc<luminus_terms::Block>, Member)> {
        match global.source {
            Source::Imported(held) => Some((self.store.held(held), global.member)),
            Source::Work | Source::Written => None,
        }
    }
}

/// The places the members' attempts told, read whole by the elaborator's
/// try once every attempt has ended.
#[waits]
pub fn holds_told<'w, 'b>(acting: luminus_rules::Acting, _: &'w World<'b>) -> HoldsToldSet {
    whole_value(acting, owned(ElaborateBlock, HoldsTold)).await
}

/// A call of a member of the cycle in work, where the block states no
/// lists: what each argument is of the caller's parameters.
#[derive(Clone, PartialEq, Eq, Hash, Debug, luminus_rules::ContentOrder)]
pub struct CallTold {
    pub caller: Member,
    pub callee: Member,
    /// For the callee's parameter at each position, each of the caller's
    /// parameters its argument is, by position, with whether it is a piece
    /// of it; a parameter it is both is a piece.
    pub arguments: Box<[ArgumentRead]>,
}

/// What an argument is of the caller's parameters: each by position,
/// with whether it is a piece of it.
pub type ArgumentRead = Box<[(u32, bool)]>;

impl CallTold {
    /// The call of `callee` by `caller` with `passed`, the caller's
    /// parameters the first `parameters` levels.
    fn of(caller: Member, callee: Member, passed: &[Passed], parameters: u32) -> CallTold {
        CallTold {
            caller,
            callee,
            arguments: arguments_read(passed, (0, parameters)),
        }
    }
}

/// What each of `passed` is of the `count` parameters from the level
/// `first`, each by its position. O(the variables the arguments are taken
/// out of, times the parameters).
fn arguments_read(passed: &[Passed], (first, count): (u32, u32)) -> Box<[ArgumentRead]> {
    passed
        .iter()
        .map(|passed| {
            let mut read: Vec<(u32, bool)> = Vec::new();
            for own in 0..count {
                match passed.of(first + own) {
                    Step::Other => {}
                    Step::Same => read.push((own, false)),
                    Step::Piece => read.push((own, true)),
                }
            }
            read.into()
        })
        .collect()
}

/// The calls of a join point inside its function, where the elaborator's
/// block states no order: one fact for each join point, by the unknown
/// its function's kind is, read whole by the work of the member it is
/// written in, which finds its order before it writes it again.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
pub struct JoinCallsTold {
    pub function: Hole,
}

/// A set of what each call of a join point passes, one handle for equal
/// items (`World::join_call_sets`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct JoinCallsSet(InternedSet<Box<[ArgumentRead]>>);

impl Fact for JoinCallsTold {
    type Holds = JoinCallsSet;
    type Read = luminus_rules::ReadWhole;
}

impl<'b> Total<World<'b>> for JoinCallsSet {
    fn least() -> JoinCallsSet {
        JoinCallsSet(InternedSet::EMPTY)
    }
    fn union(self, other: JoinCallsSet, world: &World<'b>) -> JoinCallsSet {
        JoinCallsSet(world.join_call_sets.union(self.0, other.0))
    }
}

/// Tells the calls of the join point named at `level` inside its function
/// `term`, written with `parameters` binders, where the elaborator's
/// block states no order (`JoinCallsTold`); a function that states its
/// kind tells none. An attempt that reads the block's statements tells
/// nothing: what it reads, the first told.
#[waits]
fn tell_join_calls<'w, 'b>(
    here: Here<'w, 'b>,
    level: u32,
    (parameters, term, typed): (u32, Term, Typed),
) -> Result<(), Refusal> {
    let world = here.world;
    let told = world
        .join_calls(world.answer(typed).ends.reached, (level, parameters))
        .map_err(|wrong| here.refuse(wrong))?;
    if told.0 == InternedSet::EMPTY || here.asked.clock.sees_actions() {
        return Ok(());
    }
    let form = here
        .reader()
        .form_through(here.asked.source, term)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Form::Function {
        kind: luminus_terms::Kinded::Waits(function),
        ..
    } = form
    else {
        return Ok(());
    };
    tells::<JoinCallsTold>()
        .tell(ElaborateBlock, JoinCallsTold { function }, told)
        .await;
    Ok(())
}

impl World<'_> {
    /// What each call of a join point passes, as its member's work read
    /// it whole, in the order by structure.
    pub fn join_calls_items(&self, told: JoinCallsSet) -> Vec<Box<[ArgumentRead]>> {
        let contents = Contents::of(luminus_rules::Runs::stores(self));
        self.join_call_sets
            .items_by(told.0, |one, other| one.content_cmp(other, &contents))
            .into_iter()
            .cloned()
            .collect()
    }

    /// What each call of the join point named at `level`, of
    /// `parameters` binders, that `reached` holds passes.
    fn join_calls(
        &self,
        reached: Reached,
        (level, parameters): (u32, u32),
    ) -> Result<JoinCallsSet, Wrong> {
        let mut calls: Vec<Box<[ArgumentRead]>> = Vec::new();
        self.each_call(reached, true, |callee, arguments, _, _| {
            if callee == Callee::Join(level) {
                let passed = arguments.unwrap_or_default();
                calls.push(arguments_read(passed, (level + 1, parameters)));
            }
            Ok(())
        })?;
        Ok(JoinCallsSet(self.join_call_sets.of(calls)))
    }

    /// Whether `reached` holds a call of the join point named at `level`.
    pub(crate) fn join_called(&self, reached: Reached, level: u32) -> bool {
        self.each_call(reached, true, |callee, _, _, _| {
            match callee == Callee::Join(level) {
                true => Err(Wrong::NotSmaller),
                false => Ok(()),
            }
        })
        .is_err()
    }
}

/// The calls of the join point whose function's kind is the unknown
/// `function`, read whole by the work of the member it is written in.
#[waits]
pub fn join_calls_told<'w, 'b>(
    acting: luminus_rules::Acting,
    function: Hole,
    _: &'w World<'b>,
) -> JoinCallsSet {
    whole_value(acting, owned(ElaborateBlock, JoinCallsTold { function })).await
}

/// The calls the members' attempts told where the block in work states
/// no lists: one fact of the elaborator's block, read whole by its try
/// once every attempt has ended, a set whose join is the union.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
pub(crate) struct CallsTold;

/// A set of calls told, one handle for equal items (`World::call_sets`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct CallsToldSet(InternedSet<CallTold>);

impl Fact for CallsTold {
    type Holds = CallsToldSet;
    type Read = luminus_rules::ReadWhole;
}

impl CallsToldSet {
    pub(crate) fn is_empty(self) -> bool {
        self.0 == InternedSet::EMPTY
    }
}

impl<'b> Total<World<'b>> for CallsToldSet {
    fn least() -> CallsToldSet {
        CallsToldSet(InternedSet::EMPTY)
    }
    fn union(self, other: CallsToldSet, world: &World<'b>) -> CallsToldSet {
        CallsToldSet(world.call_sets.union(self.0, other.0))
    }
}

impl World<'_> {
    /// Tells the elaborator's block the calls `told` of a member's
    /// attempt, where it states no lists.
    pub(crate) fn tell_calls(&self, told: CallsToldSet) -> luminus_rules::Handed<()> {
        tells::<CallsTold>().tell(ElaborateBlock, CallsTold, told)
    }

    /// The calls the members' attempts told, in the order by structure.
    pub fn calls_told_items(&self, told: CallsToldSet) -> Vec<CallTold> {
        let contents = Contents::of(luminus_rules::Runs::stores(self));
        self.call_sets
            .items_by(told.0, |one, other| one.content_cmp(other, &contents))
            .into_iter()
            .cloned()
            .collect()
    }
}

/// The calls the members' attempts told, read whole by the elaborator's
/// try once every attempt has ended.
#[waits]
pub fn calls_told<'w, 'b>(acting: luminus_rules::Acting, _: &'w World<'b>) -> CallsToldSet {
    whole_value(acting, owned(ElaborateBlock, CallsTold)).await
}

/// Checks each call of the join point named at `level`, whose function
/// is written with `parameters` binders (`written_binders`), inside that
/// function: it goes down by the positions of `order`.
pub(crate) fn join_ends<R: Copy>(
    here: Here<'_, '_, R>,
    level: u32,
    order: &[u32],
    (parameters, typed): (u32, Typed),
) -> Result<(), Refusal> {
    let world = here.world;
    let measures: Vec<Measure> = order.iter().map(|&at| Measure::Parameter(at)).collect();
    world
        .each_call(
            world.answer(typed).ends.reached,
            true,
            |callee, arguments, _, _| {
                if callee != Callee::Join(level) {
                    return Ok(());
                }
                let passed = arguments.unwrap_or_default();
                let smaller = goes_down(&measures, &measures, |given, at| {
                    step(passed, (level + 1, parameters), given, at)
                });
                match smaller {
                    true => Ok(()),
                    false => Err(Wrong::NotSmaller),
                }
            },
        )
        .map_err(|wrong| here.refuse(wrong))
}

/// The labels a sequence bound so far, by the levels of their names:
/// what is read after one is its body, which never calls it.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Labels {
    levels: Array<u32>,
    /// For each label, what was reached before its body, and what its
    /// parameters stand for.
    bodies: Array<(Reaching, Boxed<Standing>)>,
}

/// What each parameter of a label, by its level, stands for.
type Standing = Box<[(u32, Passed)]>;

impl Labels {
    /// Refuses a call of a label bound so far that a part reached.
    pub(crate) fn none_called<R: Copy>(
        &self,
        here: Here<'_, '_, R>,
        reached: Reached,
    ) -> Result<(), Refusal> {
        let world = here.world;
        if self.levels.is_empty() || !world.calls_joins(reached) {
            return Ok(());
        }
        let levels = self.levels.read(world);
        world
            .each_call(reached, true, |callee, _, _, _| match callee {
                Callee::Join(level) if levels.contains(&level) => Err(Wrong::NotSmaller),
                _ => Ok(()),
            })
            .map_err(|wrong| here.refuse(wrong))
    }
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
) -> Result<Standing, Wrong> {
    let mut given: Vec<Option<Vec<Origin>>> = vec![None; parameters as usize];
    world.each_call(entry, true, |callee, arguments, _, _| {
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
    fn label_body<R: Copy>(
        &mut self,
        here: Here<'_, '_, R>,
        (level, parameters): (u32, u32),
        entry: Reached,
        reaching: &mut Reaching,
    ) -> Result<(), Refusal> {
        let world = here.world;
        let stands =
            stands_for(world, level, parameters, entry).map_err(|wrong| here.refuse(wrong))?;
        self.levels = self.levels.with(level, world);
        self.bodies = self
            .bodies
            .with((std::mem::take(reaching), Boxed::new(stands, world)), world);
        Ok(())
    }

    /// What the sequence reached, each label's body closed around what
    /// followed it.
    fn closed(self, world: &World<'_>, reaching: Reaching) -> Reaching {
        let mut inner = reaching;
        for &(mut before, stands) in self.bodies.read(world).iter().rev() {
            if inner.reached().0.is_some() {
                let scope = ReachedNode::Scope {
                    stands: stands.read(world).clone(),
                    inner: inner.reached(),
                    may_not_end: world.may_not_end(inner.reached()),
                    joins: world.calls_joins(inner.reached()),
                };
                before.add_reached(world, world.reached_leaf(scope));
            }
            inner = before;
        }
        inner
    }
}
