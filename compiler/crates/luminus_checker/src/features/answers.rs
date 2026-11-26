//! What an answer carries up (`scratchpad/kernel-on-machine/design.md`,
//! Answers, and The count over a typing): beside its type, the share of
//! each analysis of the typing, and the log its count replays.
//!
//! **The analyses of the typing.** `ends` (`termination/`, with
//! `held.rs`: what a term reaches of the cycles around it and what its
//! value holds that may not end), `acting` (`actions.rs`: what it runs
//! that rule 6 reads) and `mentioning` (`uses.rs`, `Mentioning`: the
//! variables it mentions outside a type). Each is a module with an
//! accumulator (`Ending`, `Acts`, `Mentioning`) and hooks: `place` (a part
//! placed), `event` (something only the rule knows), `answer` (its share
//! of the rule's answer) and, as plain methods, `branch`, `join` and
//! `absorb`. An analysis is one module and one line in each list below;
//! no rule names it.
//!
//! **The count of uses** (`uses.rs`) is a question of its own (`Count`),
//! of a typing and where it stands: it replays the log the typing's
//! answer keeps (`Log`), what the rule placed and told in order, each
//! part by its own count where it stands. So a rule of typing waits on no
//! count, and the count reads a typing that already holds.
//!
//! **A rule** asks its parts and places each through `place`, saying
//! where it stands (`Stands`): erased, the value of the rule, at a
//! binder, a field, the function of a call, a value taken apart, the
//! body of a function... Each analysis takes its share of the part from
//! that one call, and the log keeps it with the question that typed the
//! part. What only the rule knows is told once, in one vocabulary
//! (`Event`): a variable or a member mentioned, a call, the binders bound,
//! where a branch ends, that a scope closes. A rule answers only through
//! `answer`, which builds the answer from the parts, so nothing a part
//! carries is left out by a rule that forgot it, and a part asked is
//! placed: `answer` counts the parts placed against those asked through
//! `part`.
//!
//! **Branches.** A branch is placed into a `Parts` of its own
//! (`branch`), which keeps what the rule around reads of its scope: the
//! labels bound before it and the value taken apart. Branches of a value
//! taken apart meet by `join` and are told by `branches`; a branch that is
//! the rest of the rule around is taken in by `absorb`. The log of each is
//! frozen where it is taken in, and equal logs are one.
//!
//! Time: each hook is the analysis' own, stated at the top of its
//! module; a placement adds O(1) beside them, and freezing a log
//! O(its steps). A count is O(the steps of the logs it replays) beside
//! what `uses.rs` states, each part's count asked once by the engine.
//! Space: a log of O(the parts placed and the events told) for each
//! typing, interned.

use luminus_rules::{Array, FrozenList, Refusal, ask, region, waits};
use luminus_structures::Handle;
use luminus_terms::{Class, Kind, Term};

use crate::World;
use crate::features::actions::{self, Acts};
use crate::features::properties::Property;
use crate::features::properties::class::{Answer, TypeClass};
use crate::features::property_at;
use crate::features::taking_apart::TakenApart;
use crate::features::termination::{self, Ending};
use crate::features::uses::{self, Mentioning, Uses, Using};
use crate::questions::{Count, CountAsked, TypingQuestion};
use crate::values::{Global, Value, Values};
use crate::world::{Asked, Context, Standing, Typed, TypedNode, Variable, Wrong};

/// The binder a part flows into: its type, the mark written on it, and
/// the kind of the function it is a binder of. A binder of a value built,
/// an item of a literal or an address is one of a function that runs. A
/// binder of a tracked function holds what it is given as the fields of a
/// value held `tracked` (`held`).
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) struct At {
    pub(crate) type_: Value,
    pub(crate) mark: Option<Class>,
    pub(crate) of: Kind,
}

impl At {
    /// Where an item of a literal of `type_` stands: at a binder of the
    /// type, with no mark.
    pub(crate) fn item(type_: Value) -> At {
        At {
            type_,
            mark: None,
            of: Kind::Runs,
        }
    }

    /// Where the value the binder holds stands, the rule that places it
    /// standing at `standing`, where something is counted: tracked inside
    /// a tracked function or a value held `tracked`, else where code runs.
    pub(crate) fn held(self, standing: Standing) -> Standing {
        match (self.of, standing) {
            (Kind::Tracked, _) | (_, Standing::Tracked) => Standing::Tracked,
            _ => Standing::Runs,
        }
    }
}

/// What an argument of a call is to the value the call builds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Role {
    /// An argument of a type former.
    Former,
    /// A parameter of a constructor's type.
    Parameter,
    /// The field of that position of the value a constructor builds.
    Field(u32),
    /// An argument of a function: the call takes it.
    Given,
}

/// What a call builds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Builds {
    /// A type: its arguments stand.
    Former,
    /// A value of a `type`, whose fields follow its parameters.
    Constructor {
        parameters: u32,
    },
    Nothing,
}

impl Body {
    /// Where the body stands, the function standing at `standing`: nothing
    /// is counted in an erased function or one the checker runs, and the
    /// body of a tracked one is tracked.
    pub(crate) fn body_standing(self, standing: Standing) -> Standing {
        match (standing, self.kind) {
            (Standing::Erased, _) | (_, Kind::Erased | Kind::Checked) => Standing::Erased,
            (_, Kind::Tracked) => Standing::Tracked,
            (_, Kind::Runs) => Standing::Runs,
        }
    }
}

impl Builds {
    /// What the argument at `index` is to what the call builds.
    pub(crate) fn role(self, index: u32) -> Role {
        match self {
            Builds::Former => Role::Former,
            Builds::Constructor { parameters } => match index.checked_sub(parameters) {
                Some(field) => Role::Field(field),
                None => Role::Parameter,
            },
            Builds::Nothing => Role::Given,
        }
    }
}

/// The body of a function, as the function places it.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) struct Body {
    pub(crate) kind: Kind,
    /// The type of the result, read in `context`.
    pub(crate) result: Value,
    /// The context of the body: the binders bound.
    pub(crate) context: Context,
    /// The variables bound around the function.
    pub(crate) outer: u32,
    /// Whether it is the whole value of a definition.
    pub(crate) of_member: bool,
    /// Whether it is the function of a join point.
    pub(crate) join: bool,
}

/// Where a part stands, as the rule that places it says.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) enum Stands {
    /// Where nothing runs and nothing is counted: a type, a binder's
    /// default, a proof, a hypothesis. It holds nothing that may not end
    /// and no call that is no term.
    Erased,
    /// The value of the rule is the part's: a term checked by its type,
    /// the end of a sequence, the body of a branch, the entry of a label.
    Value,
    /// At a binder: an item of a literal, an address.
    Binder(At),
    /// A token a move takes, at a binder: it runs nothing there, as an
    /// argument of a tracked function.
    Taken(At),
    /// A field of the tuple the rule builds.
    Field { field: u32, at: At },
    /// An argument of a call, whose term is `term`, for a binder written a
    /// key where `key`; `join` is the level of the name of the join point
    /// called, where it is one.
    Argument {
        term: Term,
        at: At,
        role: Role,
        key: bool,
        join: Option<u32>,
    },
    /// The function of a call.
    Callee,
    /// A value whose field is read.
    Projected(u32),
    /// The value of a binding of `type_`, its binder written with `mark`;
    /// `ghost` and `constant` as written.
    Bound {
        mark: Option<Class>,
        type_: Value,
        ghost: bool,
        constant: bool,
    },
    /// A value a pattern opens into `names` fields, bound from `start`.
    Opened { start: u32, names: u32 },
    /// A value a `match`, or a statement of a sequence, takes apart.
    TakenApart,
    /// The function of a join point named at `level`, written `term`,
    /// with its order, or none where it is `unbounded`.
    JoinFunction {
        level: u32,
        term: Term,
        order: Option<Order>,
    },
    /// The entry of the label named at `level`, of `parameters`: what
    /// follows is its body.
    LabelEntry { level: u32, parameters: u32 },
    /// The body of a function.
    Body(Body),
}

/// The positions of the binders a join point goes down by, in order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Order(Handle<Positions>);

/// What an `Order` holds: a store of its own kind, as a world names each
/// (`contents!`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Positions(Box<[u32]>);

impl Order {
    pub(crate) fn of(world: &World<'_>, positions: &[u32]) -> Order {
        Order(world.orders.intern(Positions(positions.into())))
    }

    pub(crate) fn read<'w>(self, world: &'w World<'_>) -> &'w [u32] {
        &world.orders.get(self.0).0
    }
}

/// Binders bound together, to close where their scope does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct BinderList(Option<Handle<Box<[Binder]>>>);

impl BinderList {
    pub(crate) fn of(world: &World<'_>, binders: &[Binder]) -> BinderList {
        match binders.is_empty() {
            true => BinderList(None),
            false => BinderList(Some(world.binders.intern(binders.into()))),
        }
    }

    pub(crate) fn read<'w>(self, world: &'w World<'_>) -> &'w [Binder] {
        self.0.map_or(&[], |binders| world.binders.get(binders))
    }
}

/// A call whose function and arguments were placed.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) struct Call {
    pub(crate) function: Term,
    /// The function's value: the name of a join point stands for its
    /// variable.
    pub(crate) value: Value,
    /// Its type, read as a function type.
    pub(crate) type_: Value,
    pub(crate) kind: Kind,
    /// The variable, counted from the innermost, that names the join
    /// point called, where it is one.
    pub(crate) join: Option<u32>,
    pub(crate) builds: Builds,
    /// The value of each argument.
    pub(crate) values: Values,
    /// The type the call has.
    pub(crate) result: Value,
}

/// How the fields a branch binds are held.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Holding {
    /// As fields of the value taken apart.
    Taken,
    /// As fields of the value a pattern opened.
    Opened,
    /// Not at all: a default branch binds hypotheses alone.
    Ghost,
}

/// The fields a branch, or a statement, binds.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) struct Fields {
    /// The constructor, where the value is of one.
    pub(crate) constructor: Option<Global>,
    pub(crate) parameters: usize,
    /// The level of the first, how many fields, and the context they
    /// are bound in, with the hypotheses after them.
    pub(crate) start: u32,
    pub(crate) count: usize,
    pub(crate) context: Context,
    pub(crate) holding: Holding,
    /// Whether they are bound where the path starts: a branch's, whose
    /// body comes after them.
    pub(crate) fresh: bool,
    /// Whether a value reaches them: a branch of a constructor no value
    /// of the type taken apart is of never returns.
    pub(crate) reached: bool,
}

/// What only the rule knows, told to each analysis once.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) enum Event {
    /// The variable `index`, counted from the innermost, is the term.
    Variable(u32),
    /// The member `global`, of `type_`, is the term.
    Mention { global: Global, type_: Value },
    /// The call the parts placed make.
    Call(Call),
    /// The rule moves tokens: it runs a call that is no term, as a call
    /// of a tracked function does (rule 6 of Rules).
    Moves,
    /// Binders bound, to close where the scope does.
    Binds(BinderList),
    /// The fields bound, to close where the scope does.
    Fields(Fields),
    /// The value taken apart is used through the fields a branch binds,
    /// from `start`, `count` of them; or given back to a default branch.
    Through(Option<(u32, u32)>),
    /// The scope of the binders bound closes.
    Close,
    /// The branches of a value taken apart, `taken`, met, by what they
    /// placed and told: none where there are none. Where `rest`, the rest
    /// of the rule is one more branch, which it absorbs after. A rule
    /// tells it through `branches`, which hands each analysis the parts
    /// of the branches.
    Branches {
        branches: Option<Log>,
        taken: TakenApart,
        rest: bool,
    },
}

/// What a rule placed and told of the count of uses, in order, each with
/// the question it was told under: the count is its replay (`count`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Step {
    /// A part, by the question that typed it and its answer, and where it
    /// stands.
    Place(Handle<Asked>, TypingQuestion, Typed, Handle<Stands>),
    Event(Handle<Asked>, Handle<Event>),
    /// The call told last runs a function that runs, and is no term
    /// (`actions.rs`): nothing runs where the rule is tracked (LUS4021).
    NoTerm(Handle<Asked>),
    /// The rest of the rule, a branch of it, taken in.
    Absorb(Log),
    /// Two branches met, the first given first.
    Join(Log, Log),
}

/// What a rule placed and told, frozen where it is answered: what its
/// count replays. Equal logs are one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Log(Option<Handle<Box<[Step]>>>);

impl Log {
    fn of(world: &World<'_>, steps: &[Step]) -> Log {
        match steps.is_empty() {
            true => Log(None),
            false => Log(Some(world.logs.intern(steps.into()))),
        }
    }

    pub(crate) fn read<'w>(self, world: &'w World<'_>) -> &'w [Step] {
        self.0.map_or(&[], |steps| world.logs.get(steps))
    }
}

/// What each analysis carries of the parts placed so far: what the rule
/// reaches and runs, what it mentions, and the log of what it placed and
/// told, which the count of uses replays.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Parts {
    log: Array<Step>,
    pub(crate) ends: Ending,
    pub(crate) acting: Acts,
    mentioning: Mentioning,
    /// The body of the function the rule is, once placed.
    body: Option<Body>,
    /// The parts asked through `part`, and those placed.
    asked: u32,
    placed: u32,
}

/// A part asked, to be placed: the question that typed it, and its
/// answer.
#[must_use = "a part asked is placed where it stands"]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Part(TypingQuestion, Typed);

impl Part {
    /// The type the part has.
    pub(crate) fn type_(&self, world: &World<'_>) -> Value {
        world.answer(self.1).type_
    }

    /// The node of the source the part's question stands for, where it
    /// stands for one.
    pub(crate) fn node(&self, world: &World<'_>) -> Option<luminus_terms::SourcePlace> {
        world.typed_node(self.1)
    }

    /// Whether the part calls the join point named at `level`.
    pub(crate) fn calls_join(&self, world: &World<'_>, level: u32) -> bool {
        world.join_called(world.answer(self.1).ends.reached, level)
    }
}

impl Parts {
    /// A part `question` answered `typed`, which this rule places.
    pub(crate) fn part(&mut self, question: impl Into<TypingQuestion>, typed: Typed) -> Part {
        self.asked += 1;
        Part(question.into(), typed)
    }

    /// What the name the part placed last binds is to the analyses, and
    /// whether that part runs a call that is no term.
    pub(crate) fn bound(&self) -> (Variable, bool) {
        let (acts, bound, new_value) = self.acting.bound();
        let variable = Variable {
            held: self.ends.bound(),
            acts,
            bound,
        };
        (variable, new_value)
    }

    /// The parts of a branch of this rule: its count starts where the
    /// rule's stands when the branch is taken in.
    pub(crate) fn branch(&self) -> Parts {
        Parts {
            log: Array::new(),
            ends: self.ends.branch(),
            acting: self.acting.branch(),
            mentioning: Mentioning::default(),
            body: None,
            asked: 0,
            placed: 0,
        }
    }

    /// Two branches met: `other` after `self`.
    pub(crate) fn join(self, world: &World<'_>, other: Parts) -> Parts {
        let met = Step::Join(self.frozen(world), other.frozen(world));
        Parts {
            log: Array::of([met], world),
            ends: self.ends.join(world, other.ends),
            acting: self.acting.join(other.acting, world),
            mentioning: self.mentioning.join(world, other.mentioning),
            body: None,
            asked: self.asked + other.asked,
            placed: self.placed + other.placed,
        }
    }

    /// The log of what was placed and told, frozen.
    fn frozen(self, world: &World<'_>) -> Log {
        Log::of(world, self.log.read(world))
    }
}

/// Places `part` where `stands` says, read where `asked` stands.
#[waits]
pub(crate) fn place<'w, 'b>(
    asked: Asked,
    (parts, part, stands): (Parts, Part, Stands),
    world: &'w World<'b>,
) -> Result<Parts, Refusal> {
    let Part(question, typed) = part;
    let ends = termination::place(asked, (parts.ends, typed, stands), world).await?;
    let acting = actions::place(asked, (parts.acting, typed, stands), world).await?;
    let mut mentioning = parts.mentioning;
    mentioning.place(world, typed, stands);
    let step = Step::Place(
        world.asked.intern(asked),
        question,
        typed,
        world.placements.intern(stands),
    );
    Ok(Parts {
        log: parts.log.with(step, world),
        ends,
        acting,
        mentioning,
        body: match stands {
            Stands::Body(body) => Some(body),
            _ => parts.body,
        },
        placed: parts.placed + 1,
        ..parts
    })
}

/// Tells each analysis `event`, read where `asked` stands.
#[waits]
pub(crate) fn event<'w, 'b>(
    asked: Asked,
    (parts, event): (Parts, Event),
    world: &'w World<'b>,
) -> Result<Parts, Refusal> {
    let ends = termination::event(asked, (parts.ends, event), world).await?;
    let acting = actions::event(asked, (parts.acting, event), world).await?;
    let mut mentioning = parts.mentioning;
    mentioning.event(world, asked, event);
    let at = world.asked.intern(asked);
    let mut log = parts
        .log
        .with(Step::Event(at, world.events.intern(event)), world);
    if let Event::Call(_) = event
        && acting.called_no_term()
    {
        log = log.with(Step::NoTerm(at), world);
    }
    Ok(Parts {
        log,
        ends,
        acting,
        mentioning,
        ..parts
    })
}

/// Tells each analysis that the branches of the value `taken` met, each
/// placed into `branched`: none where there are none. Where `rest`, the
/// rest of the rule is one more branch, which it absorbs after.
#[waits]
pub(crate) fn branches<'w, 'b>(
    asked: Asked,
    (parts, branched, taken, rest): (Parts, Option<Parts>, TakenApart, bool),
    world: &'w World<'b>,
) -> Result<Parts, Refusal> {
    let Some(branched) = branched else {
        let met = Event::Branches {
            branches: None,
            taken,
            rest,
        };
        return event(asked, (parts, met), world).await;
    };
    debug_assert_eq!(branched.asked, branched.placed, "a branch places its parts");
    let parts = Parts {
        ends: parts.ends.absorb(world, branched.ends),
        acting: parts.acting.join(branched.acting, world),
        mentioning: parts.mentioning.absorb(world, branched.mentioning),
        ..parts
    };
    let met = Event::Branches {
        branches: Some(branched.frozen(world)),
        taken,
        rest,
    };
    event(asked, (parts, met), world).await
}

/// The parts of the rest of the rule, a branch of it, taken in after
/// what was placed before it.
pub(crate) fn absorb(world: &World<'_>, (parts, rest): (Parts, Parts)) -> Parts {
    let absorbed = Step::Absorb(rest.frozen(world));
    Parts {
        log: parts.log.with(absorbed, world),
        ends: parts.ends.absorb(world, rest.ends),
        acting: parts.acting.join(rest.acting, world),
        mentioning: parts.mentioning.absorb(world, rest.mentioning),
        body: parts.body,
        asked: parts.asked + rest.asked,
        placed: parts.placed + rest.placed,
    }
}

/// The answer of the rule `asked` asks, of `type_`, built of its parts:
/// what a function written inside another mentions is objective
/// (LUS4028), but for that of a join point, which is code of the one
/// around.
#[waits]
pub(crate) fn answer<'w, 'b>(
    asked: Asked,
    (parts, type_): (Parts, Value),
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    debug_assert_eq!(
        parts.asked, parts.placed,
        "every part a rule asks is placed where it stands"
    );
    let mentions = parts.mentioning.answer(world);
    if let Some(body) = parts.body
        && asked.context != Context::EMPTY
        && !body.join
    {
        let at = Asked {
            context: body.context,
            ..asked
        };
        uses::objective_captures(at, (mentions, body.outer, body.kind, body.result), world).await?;
    }
    Ok(world.typed(TypedNode {
        type_,
        ends: parts.ends.answer(world),
        acting: parts.acting.answer(),
        mentions,
        log: parts.frozen(world),
        node: asked.node,
    }))
}

/// What the typing `question` asks used, where it stands at `standing`:
/// the replay of the log its answer keeps. Nothing is counted where
/// nothing runs.
#[waits]
pub(crate) fn count<'w, 'b>(question: Count, world: &'w World<'b>) -> Result<Uses, Refusal> {
    let CountAsked {
        typing,
        typed,
        standing,
    } = world.count_asked(question);
    if standing == Standing::Erased {
        return Ok(Uses::default());
    }
    let asked = world.asked(typing.asked());
    let using = replayed((world.answer(typed).log, standing), world).await?;
    uses::answer(asked, using, world).await
}

/// The answer of the typing `question`.
#[waits]
pub fn typed(question: TypingQuestion) -> Result<Typed, Refusal> {
    match question {
        TypingQuestion::Check(question) => ask(question).await,
        TypingQuestion::Infer(question) => ask(question).await,
    }
}

/// What a log comes to once replayed by the count of uses: where it was
/// placed and told, in order, each part by its count where it stands. A
/// branch is replayed from where the rule stands when the branch is taken
/// in. A loop: the log being replayed is a local, and those it was
/// entered from wait on a stack in the region of the run, so a sequence
/// of many statements that take a value apart nests no deeper on the
/// thread's stack and leaves nothing in the world. O(the steps of the
/// logs), beside what each step costs `uses.rs`.
#[waits]
fn replayed<'w, 'b>(
    (log, standing): (Log, Standing),
    world: &'w World<'b>,
) -> Result<Using, Refusal> {
    let region = region().await;
    let entered = |log: Log, using: Using, then: Then| Replaying {
        log,
        at: 0,
        using,
        then,
    };
    let mut top = entered(log, Using::at(standing), Then::Done);
    // The logs entered from, the outermost first, the first `depth` of
    // them waiting.
    let mut waiting: FrozenList<'_, Replaying> = FrozenList::new();
    let mut depth = 0;
    loop {
        let steps = top.log.read(world);
        if top.at < steps.len() {
            let step = steps[top.at];
            top.at += 1;
            let enters = match step {
                Step::Place(at, question, typed, stands) => {
                    let stands = *world.placements.get(stands);
                    let asked = world.asked(at);
                    let placing = (top.using.standing(), question, stands);
                    let standing = uses::part_standing(asked, placing, world).await?;
                    let uses = match standing {
                        Standing::Erased => Uses::default(),
                        _ => ask(world.count(question, typed, standing)).await?,
                    };
                    let placed = (top.using, typed, uses, stands);
                    top.using = uses::place(asked, placed, world).await?;
                    None
                }
                Step::NoTerm(at) => {
                    if top.using.standing() == Standing::Tracked {
                        let asked = world.asked(at);
                        return Err(world.fault(asked, Wrong::NoTermWhereNothingRuns));
                    }
                    None
                }
                Step::Event(at, event) => match *world.events.get(event) {
                    event @ Event::Branches {
                        branches: Some(branches),
                        ..
                    } => {
                        let then = Then::Branches(at, event);
                        Some(entered(branches, top.using.branch(), then))
                    }
                    event => {
                        let asked = world.asked(at);
                        top.using = uses::event(asked, (top.using, event, None), world).await?;
                        None
                    }
                },
                Step::Absorb(rest) => {
                    let then = Then::Absorb;
                    Some(entered(rest, top.using.branch(), then))
                }
                Step::Join(first, second) => {
                    let then = Then::First(second, top.using.entering());
                    Some(entered(first, top.using.entering(), then))
                }
            };
            if let Some(inner) = enters {
                waiting = match depth == waiting.len() {
                    true => waiting.push(region, top),
                    false => waiting.set(region, depth, top),
                };
                depth += 1;
                top = inner;
            }
            continue;
        }
        let done = top.using;
        if let Then::First(second, start) = top.then {
            top = entered(second, start, Then::Second(done));
            continue;
        }
        if depth == 0 {
            return Ok(done);
        }
        depth -= 1;
        let Some(mut outer) = waiting.get(depth) else {
            return Ok(done);
        };
        outer.using = match top.then {
            Then::Done | Then::First(..) => done,
            Then::Branches(at, event) => {
                let asked = world.asked(at);
                uses::event(asked, (outer.using, event, Some(done)), world).await?
            }
            Then::Absorb => uses::absorb((outer.using, done), world).await?,
            Then::Second(first) => first.join(world, done),
        };
        top = outer;
    }
}

/// A log being replayed: how far, what it has come to, and what is done
/// with that where it ends.
#[derive(Clone, Copy, Debug)]
struct Replaying {
    log: Log,
    at: usize,
    using: Using,
    then: Then,
}

/// What is done with a log replayed, where it ends.
#[derive(Clone, Copy, Debug)]
enum Then {
    /// It is the rule's own.
    Done,
    /// It is the branches of the event, told to the rule.
    Branches(Handle<Asked>, Event),
    /// It is the rest of the rule, taken in.
    Absorb,
    /// It is the first of two branches: the second is replayed from the
    /// same start, and meets it.
    First(Log, Using),
    /// It is the second, which meets the first.
    Second(Using),
}

/// How a binder holds a value (`language/theory.md`, Classes).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Hold {
    Free,
    Linear,
    Tracked,
    Ghost,
}

impl Hold {
    /// Where the fields of a value held so are read: inside a value
    /// held `tracked`, by the fields of a `ghost type`.
    pub(crate) fn under(self) -> Standing {
        match self {
            Hold::Tracked => Standing::Tracked,
            _ => Standing::Runs,
        }
    }

    /// How a binder of a type of `class`, written with `mark`, holds a
    /// value where it stands. A class not known counts as used once and
    /// in the program.
    pub(crate) fn of(class: TypeClass, mark: Option<Class>, standing: Standing) -> Hold {
        let class = class.marked(mark);
        let own = match (class.proposition, class.in_program, class.used_once) {
            (true, ..) => Hold::Ghost,
            (false, Answer::No, Answer::No) => Hold::Ghost,
            (false, Answer::No, _) => Hold::Tracked,
            (false, _, Answer::No) => Hold::Free,
            (false, ..) => Hold::Linear,
        };
        match standing {
            Standing::Runs => own,
            Standing::Tracked => Hold::Tracked.field(own),
            Standing::Erased => Hold::Ghost,
        }
    }

    /// How a field held `own` by its class is held in a value held so
    /// (`language/syntax.md`, Inductive types, the table).
    pub(crate) fn field(self, own: Hold) -> Hold {
        match (self, own) {
            (Hold::Ghost, _) => Hold::Ghost,
            (Hold::Tracked, Hold::Free | Hold::Ghost) => Hold::Ghost,
            (Hold::Tracked, _) => Hold::Tracked,
            (Hold::Free | Hold::Linear, own) => own,
        }
    }

    pub(crate) fn once(self) -> bool {
        matches!(self, Hold::Linear | Hold::Tracked)
    }
}

/// A binder a rule binds, to close where its scope does: its level, the
/// mark written on it, its type, read in `context`, and where it is
/// written, which a fault names where no use stands. How it holds its
/// value is read where the scope stands (`uses.rs`). Where `written`,
/// held otherwise than `ghost` where code runs, it holds nothing chosen at
/// compile time, and a fault names its type written there; where
/// `may_end`, the first of its binders that holds a value of a type none
/// of which can be built ends the path, where something is counted.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) struct Binder {
    pub(crate) level: u32,
    pub(crate) mark: Option<Class>,
    pub(crate) type_: Value,
    pub(crate) context: Context,
    pub(crate) site: Term,
    pub(crate) written: Option<Term>,
    pub(crate) may_end: bool,
}

/// How a value of `type_`, read where `asked` reads, is held where it
/// stands at `standing`: by the class of its type (`language/theory.md`,
/// Classes).
#[waits]
pub fn held_at<'w, 'b>(
    asked: Asked,
    (type_, standing): (Value, Standing),
    world: &'w World<'b>,
) -> Result<Hold, Refusal> {
    hold_of(asked, (type_, asked.context, None, standing), world).await
}

/// How a binder of `type_`, read in `context`, written with `mark`,
/// holds a value where `standing` says.
#[waits]
pub(crate) fn hold_of<'w, 'b>(
    asked: Asked,
    (type_, context, mark, standing): (Value, Context, Option<Class>, Standing),
    world: &'w World<'b>,
) -> Result<Hold, Refusal> {
    if standing == Standing::Erased || mark == Some(Class::Ghost) {
        return Ok(Hold::Ghost);
    }
    // Inside a value held `tracked`, a `ghost type` is read by its
    // fields.
    let property = match mark == Some(Class::Tracked) || standing == Standing::Tracked {
        true => Property::Fields,
        false => Property::Class,
    };
    let class = property_at(asked, (property, type_, context), world).await?;
    Ok(Hold::of(TypeClass::of_word(class), mark, standing))
}
