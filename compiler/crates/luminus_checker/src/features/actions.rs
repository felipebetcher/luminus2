//! Actions (`language/theory.md`, rule 6 of Rules, An action is not a
//! term; `language/syntax.md`, Blocks; `language/values.md`, Constants
//! and keys): which definitions are actions, and which calls are terms.
//!
//! **What an answer carries** (`Acting`, its share of the answer,
//! `answers.rs`): the least reason it gives the member around it to be
//! an action where it runs; whether it runs a call that is no term; and
//! the lowest level of a variable of the program it mentions where it
//! runs. A reason is one of its own, or a mention of an action of the
//! block in work at the rank the block states (`luminus_terms::Acts`),
//! and the least is kept. A rule joins its parts' in O(1) (`Acts`).
//!
//! - A mention of an action gives a reason: one of the block in work its
//!   rank, one of another block a reason of its own; a declared function
//!   is an action by its type alone. A mention of a variable gives what
//!   its value holds (`Variable`, in the context), and mentions the
//!   variable where it is one of the program.
//! - A part that stands where nothing runs gives no reason and mentions
//!   nothing (`Acting::erased`): a type, read off its answer, whose type is
//!   a sort (rule 1 of Rules); an argument of a binder held `ghost`; a
//!   `ghost` binding; the body of an erased, tracked or checked function.
//!   The name of a definition given whole to a constructor or a tuple
//!   runs nothing either. A call that is no term there is refused
//!   (LUS4021); inside an expression it is no part a rule may read, since
//!   it is bound in front of its statement.
//! - A function is a value: the calls that are no term in its body are
//!   bound there, and what its body mentions counts where it stands.
//!
//! **A variable** (`Variable`) holds the least reason its value held, where
//! a binding gives it one, and is a variable of the program
//! (`language/values.md`, What is closed) where it is a parameter that is
//! no key, is not held `ghost` and is no binder its function's type calls
//! through; a binding whose value mentions one, or that gives a new
//! value; or a field taken out of a value that mentions one.
//!
//! **The member** (`member_acts`) reads the least reason of its body,
//! with one of its own where its type takes or gives a value used once,
//! against what the block states: none where it is stated no action, one
//! below its rank where it is stated one. The rank is the certificate of
//! the least set the rules allow over a cycle (Namjoshi, "Certifying
//! model checkers", CAV 2001): the checker reads one rank for each
//! mention, and searches nothing. The value of a top-level definition
//! that is no function holds no call that is no term.
//!
//! **A call** (`called`) is no term where its callee is tracked; where
//! its type, of a function that runs or is tracked, takes or gives a
//! value used once, which is a reason of its own; where its callee is an
//! action, a function written in place whose body mentions one, or a
//! function value that is not known; or where an argument for a binder in
//! the program whose type holds a code address mentions a variable of the
//! program or an action, or computes to a value that holds one. A
//! variable is known where it is no variable of the program; a join point
//! where its function mentions no action. A call that is no term never
//! reduces: an action never unfolds (`Reader::unfolds_now`), and a binding of
//! such a call makes its name a new value (`sequences.rs`). A binder its
//! function's type calls through, and a key, is given only what may stand
//! in a type: what mentions no variable of the program and no action, and
//! ends (LUS4021, LUS5003).
//!
//! **The block the elaborator writes** states its actions once they are
//! found, and they are found from the bodies of its whole cycle, so a
//! member's attempt cannot read them (`Clock::before_actions`). Every read
//! of a member's statement goes through one function (`statement`), and
//! an attempt reads each member of the block as no action, the least,
//! then says what it found, told to the block as one fact read whole
//! (`ActionsTold`): its member's reason of its own; each member of the
//! block it mentions where it runs, carried up in the answers beside the
//! least reason (`Acting::unseen`); and each member it read as none, a
//! need. The elaborator's try reads that once every attempt has ended,
//! finds the least ranks and states them (`ActionsStated`), which every
//! clock after reads; a member whose need is false has its questions
//! asked again at the block's end, where they are stated (`BlockEnds`).
//!
//! Time: O(1) to join two answers and for each mention, and the union of
//! the members two answers mention unseen, none in a block handed in; for
//! a call, one question of the type of its callee where it runs, one of
//! each binder's type where its argument mentions something rule 6
//! reads, and for an argument that holds a code address the parts of its
//! value down to the functions it holds; at a member, the binders of its
//! type. Space: one value for each answer.

use luminus_rules::{
    Array, Chain, Fact, Join, Once, Refusal, Union, Value as RuleValue, ValueId, ask, indices,
    owned, region, tells, waits, whole_value,
};
use luminus_structures::{Handle, InternedSet};
use luminus_terms::{Class, Declaration, Form, Kind, Member, Term};

use crate::World;
use crate::computation::calls_through;
use crate::evaluate::Reader;
use crate::features::answers::{Builds, Event, Stands};
use crate::features::block::ElaborateBlock;
use crate::features::properties::Property;
use crate::features::properties::class::{Answer, TypeClass};
use crate::features::{Here, read_type};
use crate::values::{Elimination, Global, Head, Node, Source, Value};
use crate::waiting::Wanted;
use crate::world::{Asked, Bound, Context, Typed, Wrong};

/// A reason for the member around to be an action: one of its own, below
/// every rank, or a mention of an action of the block in work at a rank.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Reason {
    Own,
    Rank(std::num::NonZeroU32),
}

/// What a term runs that rule 6 reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Acting {
    /// The least reason it gives where it runs.
    pub(crate) acts: Option<Reason>,
    /// Whether it runs a call that is no term.
    pub(crate) new_value: bool,
    /// The lowest level of a variable of the program it mentions where
    /// it runs.
    pub(crate) open: Option<u32>,
    /// The members of the block in work it mentions where it runs whose
    /// statement its reader does not see (`Clock::before_actions`): each
    /// gives a reason where it is found an action.
    pub(crate) unseen: InternedSet<Member>,
}

impl Default for Acting {
    fn default() -> Acting {
        Acting::NOTHING
    }
}

impl Acting {
    pub(crate) const NOTHING: Acting = Acting {
        acts: None,
        new_value: false,
        open: None,
        unseen: InternedSet::EMPTY,
    };

    pub(crate) fn join(self, other: Acting, world: &World<'_>) -> Acting {
        Acting {
            acts: least(self.acts, other.acts),
            new_value: self.new_value || other.new_value,
            open: least(self.open, other.open),
            unseen: world.member_sets.union(self.unseen, other.unseen),
        }
    }

    /// Whether it mentions a variable of the program bound outside a
    /// context of `depth` variables.
    pub(crate) fn open_at(self, depth: u32) -> bool {
        self.open.is_some_and(|level| level < depth)
    }

    /// What a part runs where nothing runs: no reason and no variable of
    /// the program. A call that is no term stays, for the rule that
    /// placed it to refuse.
    pub(crate) fn erased(self) -> Acting {
        Acting {
            new_value: self.new_value,
            ..Acting::NOTHING
        }
    }

    /// What the body of a function runs where the function stands: its
    /// calls that are no term are bound in it.
    fn function_value(self) -> Acting {
        Acting {
            new_value: false,
            ..self
        }
    }

    /// What the body of a function of `kind` runs where the function
    /// stands: the calls that are no term in it are bound there, and
    /// only one that runs gives a reason or mentions a variable of the
    /// program; nothing runs in the others (rule 6 of Rules).
    fn body_of(self, kind: Kind) -> Acting {
        match kind {
            Kind::Runs => self.function_value(),
            Kind::Erased | Kind::Tracked | Kind::Checked => Acting::NOTHING,
        }
    }

    /// What a part given whole to a constructor or a tuple runs: the
    /// name of a definition there runs nothing.
    fn held_as_name(self) -> Acting {
        Acting {
            acts: None,
            unseen: InternedSet::EMPTY,
            ..self
        }
    }
}

fn least<T: Ord>(one: Option<T>, other: Option<T>) -> Option<T> {
    match (one, other) {
        (Some(one), Some(other)) => Some(one.min(other)),
        (one, None) => one,
        (None, other) => other,
    }
}

/// What the parts of a rule run, as they are placed (`answers.rs`).
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Acts {
    acting: Acting,
    /// The function of a call, and its arguments, until the call is
    /// told.
    callee: Acting,
    given: Array<Given>,
    /// What the name the last part binds holds and how it is bound,
    /// and whether that part runs a call that is no term.
    bound: (Option<Reason>, Bound, bool),
    /// Whether the call told last runs a function that runs, and is no
    /// term.
    no_term: bool,
}

impl Acts {
    fn add(&mut self, acting: Acting, world: &World<'_>) {
        self.acting = self.acting.join(acting, world);
    }

    /// Whether the call told last runs a function that runs, and is no
    /// term: nothing runs where it is tracked (LUS4021), which its count
    /// reads (`answers.rs`, `Step::NoTerm`).
    pub(crate) fn called_no_term(&self) -> bool {
        self.no_term
    }

    /// What a branch of the rule starts from: nothing.
    pub(crate) fn branch(&self) -> Acts {
        Acts::default()
    }

    /// What two branches run.
    pub(crate) fn join(mut self, other: Acts, world: &World<'_>) -> Acts {
        self.add(other.acting, world);
        self
    }

    /// What the name the last part binds holds, how it is bound, and
    /// whether the part runs a call that is no term.
    pub(crate) fn bound(&self) -> (Option<Reason>, Bound, bool) {
        self.bound
    }

    /// The share of the answer of type `type_`: a type runs nothing
    /// (rule 1 of Rules), so what it mentions gives no reason to be an
    /// action and is no variable of the program.
    pub(crate) fn answer(self, world: &World<'_>, type_: Value) -> Acting {
        match world.store.node_as_it_stands(type_) {
            Node::Sort { .. } => self.acting.erased(),
            _ => self.acting,
        }
    }
}

/// Takes what `typed` runs where `stands` says, read where `asked`
/// stands.
#[waits]
pub(crate) fn place<'w, 'b>(
    asked: Asked,
    (mut acts, typed, stands): (Acts, Typed, Stands),
    world: &'w World<'b>,
) -> Result<Acts, Refusal> {
    let here = Here::new(world, asked);
    let acting = world.answer(typed).acting;
    let depth = world.depth(asked.context);
    acts.bound = (None, Bound::Closed, false);
    match stands {
        // Nothing runs where nothing is counted: a call that is no term
        // there is refused.
        Stands::Erased => {
            here.runs_nothing(acting)?;
            acts.add(acting, world);
        }
        Stands::Taken(_) => {
            here.runs_nothing(acting)?;
            acts.add(acting.erased(), world);
        }
        Stands::Value
        | Stands::Binder(_)
        | Stands::Field { .. }
        | Stands::Projected(_)
        | Stands::LabelEntry { .. } => acts.add(acting, world),
        Stands::Opened { .. } | Stands::TakenApart => {
            acts.add(acting, world);
            let (holds, bound) = binding(acting, depth);
            acts.bound = (holds, bound, acting.new_value);
        }
        // A call of a join point runs what its function mentions.
        Stands::JoinFunction { .. } => {
            acts.add(acting, world);
            acts.bound = (acting.acts, Bound::Closed, false);
        }
        // Nothing runs in a `ghost` binding.
        Stands::Bound {
            ghost, constant, ..
        } => {
            match ghost {
                true => {
                    here.runs_nothing(acting)?;
                    acts.add(acting.erased(), world);
                }
                false => acts.add(acting, world),
            }
            let (holds, bound) = match (constant, ghost) {
                (true, _) => (None, Bound::Constant),
                (false, true) => (None, Bound::Closed),
                (false, false) => binding(acting, depth),
            };
            acts.bound = (holds, bound, acting.new_value);
        }
        Stands::Argument { term, at, .. } => {
            let given = Given {
                term,
                typed,
                acting,
                type_: at.type_,
                mark: at.mark,
                value: None,
            };
            acts.given = acts.given.with(given, world);
        }
        Stands::Callee => acts.callee = acting,
        // Nothing runs in an erased function; what the body of any other
        // runs is bound in it.
        Stands::Body(body) => {
            if body.kind == Kind::Erased {
                here.runs_nothing(acting)?;
            }
            acts.add(acting.body_of(body.kind), world);
        }
    }
    Ok(acts)
}

/// Takes what `event` says, read where `asked` stands.
#[waits]
pub(crate) fn event<'w, 'b>(
    asked: Asked,
    (mut acts, event): (Acts, Event),
    world: &'w World<'b>,
) -> Result<Acts, Refusal> {
    let here = Here::new(world, asked);
    match event {
        Event::Variable(index) => acts.add(here.variable_acting(index), world),
        // What it runs comes before the mention.
        Event::Mention { global, type_ } => {
            let acting = mentioned(asked, (global, type_), world).await?;
            acts.add(acting, world);
        }
        Event::Call(call) => {
            let callee = Callee {
                value: call.value,
                type_: call.type_,
                acting: acts.callee,
                join: call.join,
                builds: call.builds != Builds::Nothing,
            };
            let given = acts.given.read(world);
            let values = world.store.list(call.values);
            let given = Array::of(
                given.iter().enumerate().map(|(position, &given)| Given {
                    value: values.get(position).copied().or(given.value),
                    ..given
                }),
                world,
            );
            acts.given = Array::new();
            let calling = called(asked, (callee, given), world).await?;
            acts.no_term = calling.no_term;
            acts.add(acts.callee, world);
            acts.add(calling.own, world);
            for &acting in calling.arguments.read(world) {
                acts.add(acting, world);
            }
        }
        Event::Moves => acts.add(
            Acting {
                new_value: true,
                ..Acting::NOTHING
            },
            world,
        ),
        // What the branches run was taken where they met
        // (`answers::branches`).
        Event::Branches { .. }
        | Event::Binds(_)
        | Event::Fields(_)
        | Event::Through(_)
        | Event::Close => {}
    }
    Ok(acts)
}

/// Whether `global` is stated an action, or is a declared function whose
/// type its call reads.
#[waits]
fn stated_action<'w, 'b>(here: Here<'w, 'b>, global: Global) -> Result<bool, Wrong> {
    let acts = match here.reader().statement(global).await? {
        Stated::Acts(acts) => acts,
        Stated::Unseen => {
            read_as_none(here.asked, global.member, here.world).await;
            luminus_terms::Acts::No
        }
    };
    if !acts.is_action() {
        return Ok(false);
    }
    Ok(matches!(
        here.reader().declaration_whole(global).await?,
        Some((
            Declaration::Definition { .. } | Declaration::Declared { .. },
            _
        ))
    ))
}

impl<R: Copy> Here<'_, '_, R> {
    /// Refuses a call that is no term where nothing runs (LUS4021).
    pub(crate) fn runs_nothing(self, acting: Acting) -> Result<(), Refusal> {
        match acting.new_value {
            true => Err(self.refuse(Wrong::NoTermWhereNothingRuns)),
            false => Ok(()),
        }
    }

    /// Refuses a call that is no term inside an expression: it is bound
    /// in front of its statement (`language/syntax.md`, Blocks).
    pub(crate) fn bound_in_front(self, acting: Acting) -> Result<(), Refusal> {
        match acting.new_value {
            true => Err(self.refuse(Wrong::NewValueInside)),
            false => Ok(()),
        }
    }

    /// What a mention of the variable `index` runs: what its value holds,
    /// and the variable where it is one of the program.
    fn variable_acting(self, index: u32) -> Acting {
        let world = self.world;
        let context = self.asked.context;
        let variable = world.variable(context, index);
        let level = world.depth(context) - 1 - index;
        Acting {
            acts: variable.acts,
            open: (variable.bound == Bound::Program).then_some(level),
            ..Acting::NOTHING
        }
    }
}

/// The reason a mention of `global`, of the type `type_`, gives where it
/// runs: one of the block in work stated an action its rank, one of
/// another block a reason of its own, and a declared function whose type
/// takes or gives a value used once a reason of its own.
#[waits]
fn mentioned<'w, 'b>(
    asked: Asked,
    (global, type_): (Global, Value),
    world: &'w World<'b>,
) -> Result<Acting, Refusal> {
    let declared = crate::member_facts::whole_declaration_of(
        asked.clock,
        global,
        crate::member_facts::MemberFact::Signature,
        world,
    )
    .await?
    .map_err(|wrong| world.fault(asked, wrong))?;
    let mut unseen = InternedSet::EMPTY;
    let reason = match declared {
        Some((Declaration::Definition { .. } | Declaration::Declared { .. }, _)) => {
            let here = Here::new(world, asked).in_run(region().await);
            let stated = here
                .reader()
                .statement(global)
                .await
                .map_err(|wrong| here.refuse(wrong))?;
            match stated {
                Stated::Acts(luminus_terms::Acts::Yes { rank }) => Some(match global.source {
                    Source::Work | Source::Written => Reason::Rank(rank),
                    Source::Imported(_) => Reason::Own,
                }),
                Stated::Acts(luminus_terms::Acts::No) => None,
                Stated::Unseen => {
                    read_as_none(asked, global.member, world).await;
                    unseen = world.member_sets.of([global.member]);
                    None
                }
            }
        }
        Some((Declaration::External { .. }, _)) => {
            takes_or_gives(asked, (type_, Context::EMPTY), world)
                .await?
                .then_some(Reason::Own)
        }
        _ => None,
    };
    Ok(Acting {
        acts: reason,
        unseen,
        ..Acting::NOTHING
    })
}

/// Whether `type_`, read in `context`, is the type of a function that is
/// not erased and takes or gives a value used once: a binder
/// written `tracked`, or a binder or the result of a type known to be
/// used once as its mark holds it.
#[waits]
pub(crate) fn takes_or_gives<'w, 'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let reader = here.reader_in(context);
    let head = reader
        .weak_head(type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::FunctionType { kind, closure } = world.store.node(head) else {
        return Ok(false);
    };
    let kind = reader
        .kind(kind)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    // The library and the kernel read a function the checker runs as
    // one that runs here, where the text names only those that run or
    // are tracked.
    if kind == Kind::Erased {
        return Ok(false);
    }
    let mut values = Array::new();
    let mut inner = context;
    for index in indices(0..reader.binders(closure)) {
        let mark = world.binder_mark(closure, index);
        if mark == Some(Class::Tracked) {
            return Ok(true);
        }
        let binder = reader
            .binder_type(closure, values.read(world))
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        if used_once(asked, (binder, inner, mark), world).await? {
            return Ok(true);
        }
        values = values.with(world.store.variable(world.depth(inner)), world);
        inner = world.bind(inner, binder, None);
    }
    let result = reader
        .result(closure, values.read(world))
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    used_once(asked, (result, inner, None), world).await
}

/// Whether a value of `type_`, read in `context`, held under `mark`, is
/// known to be used once.
#[waits]
fn used_once<'w, 'b>(
    asked: Asked,
    (type_, context, mark): (Value, Context, Option<Class>),
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let class = ask(world.property(Property::Class, type_, context, asked.clock))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(TypeClass::of_word(class.0).marked(mark).known_used_once())
}

/// How a binder holds a value of its type under its mark.
#[derive(Clone, Copy, Debug)]
struct Holding {
    /// Not in the program and not used once: nothing runs there.
    ghost: bool,
    /// In the program, and the type may hold a code address.
    code: bool,
}

/// How a value of `type_`, read in `context`, is held under `mark`.
#[waits]
fn holding<'w, 'b>(
    asked: Asked,
    (type_, context, mark): (Value, Context, Option<Class>),
    world: &'w World<'b>,
) -> Result<Holding, Refusal> {
    let class = ask(world.property(Property::Class, type_, context, asked.clock))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    let class = TypeClass::of_word(class.0).marked(mark);
    if class.in_program == Answer::No {
        return Ok(Holding {
            ghost: class.used_once == Answer::No,
            code: false,
        });
    }
    let code = ask(world.property(Property::Code, type_, context, asked.clock))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(Holding {
        ghost: false,
        code: code.0 != 0,
    })
}

/// What a binding gives its name: the reason its value holds, and
/// whether it is a variable of the program. A new value is one; any
/// other value holds what it runs, and is one where it mentions one
/// bound outside `depth`.
fn binding(acting: Acting, depth: u32) -> (Option<Reason>, Bound) {
    match (acting.new_value, acting.open_at(depth)) {
        (true, _) => (None, Bound::Program),
        (false, true) => (acting.acts, Bound::Program),
        (false, false) => (acting.acts, Bound::Closed),
    }
}

/// The function of a call, as rule 6 reads it.
#[derive(Clone, Copy, Debug)]
struct Callee {
    value: Value,
    type_: Value,
    acting: Acting,
    /// The variable, counted from the innermost, that names the join
    /// point called, where it is one.
    join: Option<u32>,
    /// Whether the call builds a value of a `type` or a type.
    builds: bool,
}

/// An argument of a call, as rule 6 reads it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Given {
    term: Term,
    typed: Typed,
    acting: Acting,
    type_: Value,
    mark: Option<Class>,
    /// Its value, once the call is told.
    value: Option<Value>,
}

/// What rule 6 makes of a call: what each argument runs where it stands,
/// and what the call runs itself.
#[derive(Clone, Copy, Debug)]
struct Calling {
    arguments: Array<Acting>,
    own: Acting,
    /// Whether the call runs a function that runs, and is no term.
    no_term: bool,
}

/// Rule 6 at a call of `callee` given `arguments`.
#[waits]
fn called<'w, 'b>(
    asked: Asked,
    (callee, arguments): (Callee, Array<Given>),
    world: &'w World<'b>,
) -> Result<Calling, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let context = asked.context;
    let depth = world.depth(context);
    let head = read_type(asked, callee.type_, world).await?;
    let Node::FunctionType { kind, closure } = world.store.node_as_it_stands(head) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let kind = here
        .reader()
        .kind(kind)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let mut own = Acting::NOTHING;
    let mut term = true;
    // A join point is no function value: its call runs what its
    // function mentions.
    if !callee.builds {
        if callee.join.is_none() && takes_or_gives(asked, (head, context), world).await? {
            own.acts = Some(Reason::Own);
            term = false;
        } else {
            term = match kind {
                Kind::Erased | Kind::Checked => true,
                Kind::Tracked => false,
                Kind::Runs => callee_known(here, callee)
                    .await
                    .map_err(|wrong| here.refuse(wrong))?,
            };
        }
    }
    // Nothing runs in a tracked function: a call there of a function that
    // runs is a term, or LUS4021 (`language/theory.md`, rule 6 of Rules),
    // which its count reads.
    let no_term = !callee.builds && kind == Kind::Runs && !term;
    // A binder the type calls through, and a key, is given what may stand
    // in a type.
    let through = match (callee.builds, kind) {
        (false, Kind::Runs | Kind::Tracked) => {
            let block = world.source(closure.source);
            let mut through = calls_through(block, closure.term);
            if let Form::FunctionType { binders, .. } = block.form(closure.term) {
                through.extend(
                    (0..binders.len() as u32).filter(|&at| binders.get(at as usize).constant),
                );
            }
            Array::of(through, world)
        }
        _ => Array::new(),
    };
    let mut placed = Array::new();
    for position in indices(0..arguments.len()) {
        let given = arguments.read(world)[position];
        let acting = given.acting;
        let at_through = through.read(world).contains(&(position as u32));
        let decides = (term && kind == Kind::Runs && !callee.builds) || at_through;
        if acting == Acting::NOTHING && !decides {
            placed = placed.with(acting, world);
            continue;
        }
        let held = match given.mark {
            Some(Class::Ghost) => Holding {
                ghost: true,
                code: false,
            },
            mark => holding(asked, (given.type_, context, mark), world).await?,
        };
        let erased = held.ghost;
        let placing = match erased {
            true => {
                here.runs_nothing(acting)?;
                acting.erased()
            }
            false => {
                here.bound_in_front(acting)?;
                // Read through a hole, as the term the elaborator writes
                // there: the name of a definition given whole is a name
                // where its hole stands for one.
                let named = callee.builds
                    && matches!(
                        here.reader()
                            .form_through(asked.source, given.term)
                            .await
                            .map_err(|wrong| here.refuse(wrong))?,
                        Form::Mention(..)
                    );
                match named {
                    true => acting.held_as_name(),
                    false => acting,
                }
            }
        };
        placed = placed.with(placing, world);
        if !decides || !held.code {
            continue;
        }
        let value = given.value.ok_or_else(|| here.refuse(Wrong::Malformed))?;
        let mut known = !acting.open_at(depth) && acting.acts.is_none();
        if known {
            let holds = holds_action(here, value)
                .await
                .map_err(|wrong| here.refuse(wrong))?;
            known = !holds;
        }
        if at_through {
            if !known {
                return Err(here.refuse(Wrong::CalledThroughNotKnown));
            }
            if world.answer(given.typed).ends.may_not_end_standing(world) {
                return Err(here.refuse(Wrong::MayNotEnd));
            }
        } else if !known {
            term = false;
        }
    }
    own.new_value = !term;
    Ok(Calling {
        arguments: placed,
        own,
        no_term,
    })
}

/// Whether the function of a call that runs is known: a definition or a
/// declared function that is no action, a function written in place
/// whose body mentions none, a variable that is no variable of the
/// program, or a join point whose function mentions no action.
#[waits]
fn callee_known<'w, 'b>(here: Here<'w, 'b>, callee: Callee) -> Result<bool, Wrong> {
    let world = here.world;
    if let Some(index) = callee.join {
        return Ok(world.variable(here.asked.context, index).acts.is_none());
    }
    let value = here.weak_head(callee.value).await?;
    let node = world.store.node(value);
    let action = match node {
        Node::Waits {
            head: Head::Global(global, _),
            ..
        } => stated_action(here, global).await?,
        _ => false,
    };
    Ok(match node {
        Node::Function { closure, .. } => match closure.source {
            // A function of another block is reached only through a
            // definition that is no action, whose body runs none.
            Source::Imported(_) => true,
            Source::Work | Source::Written => callee.acting.acts.is_none(),
        },
        Node::Waits { head, spine } => {
            let eliminations = world.store.eliminations(spine);
            match head {
                Head::Global(_, _) => eliminations.is_empty() && !action,
                Head::Variable(level) => {
                    let depth = world.depth(here.asked.context);
                    let index = depth.checked_sub(level + 1);
                    eliminations
                        .iter()
                        .all(|elimination| matches!(elimination, Elimination::Project(_)))
                        && index.is_some_and(|index| {
                            world.variable(here.asked.context, index).bound != Bound::Program
                        })
                }
                Head::Join(_) => true,
                Head::Cast(_)
                | Head::Repeated(_)
                | Head::Moved(_)
                | Head::Hole { .. }
                | Head::KindHole { .. } => false,
            }
        }
        _ => false,
    })
}

/// Whether `value` holds an action as it computes: a definition stated
/// one, in a part of a value built of constructors and tuples. A function
/// written in place and a variable are read off the term, by what it
/// mentions. One loop over the parts still to read.
#[waits]
fn holds_action<'w, 'b>(here: Here<'w, 'b>, value: Value) -> Result<bool, Wrong> {
    let world = here.world;
    let store = &world.store;
    let mut stack = Chain::EMPTY.with(here, value);
    while let Some((value, rest)) = stack.pop() {
        stack = rest;
        let value = here.weak_head(value).await?;
        match store.node(value) {
            Node::Rigid { arguments, .. } => {
                stack = stack.extended(here, store.list(arguments));
            }
            Node::Tuple(fields) => stack = stack.extended(here, store.list(fields)),
            Node::Waits {
                head: Head::Global(global, _),
                spine,
            } => {
                if store.eliminations(spine).is_empty() && stated_action(here, global).await? {
                    return Ok(true);
                }
            }
            _ => {}
        }
    }
    Ok(false)
}

/// Checks what `member`, a definition of the block in work, states of
/// being an action against the reasons its body gives where it runs, with
/// one of its own where its type, `declared`, takes or gives a value used
/// once; and that the value of a top-level definition that is no function
/// holds no call that is no term.
#[waits]
pub(crate) fn member_acts<'w, 'b>(
    asked: Asked,
    (member, declared, body): (Member, Value, Typed),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let refuse = move |wrong| world.member_fault(member, wrong);
    let acting = world.answer(body).acting;
    if acting.new_value {
        return Err(refuse(Wrong::NoTermWhereNothingRuns));
    }
    let own = takes_or_gives(asked, (declared, Context::EMPTY), world)
        .await?
        .then_some(Reason::Own);
    let reason = least(own, acting.acts);
    let global = Global {
        source: Source::Work,
        member,
    };
    let here = Here::new(world, asked).in_run(region().await);
    let stated = here
        .reader()
        .statement(global)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    match stated {
        Stated::Acts(luminus_terms::Acts::No) if reason.is_some() => {
            Err(refuse(Wrong::ActionNotStated))
        }
        Stated::Acts(luminus_terms::Acts::Yes { rank })
            if reason.is_none_or(|reason| reason >= Reason::Rank(rank)) =>
        {
            Err(refuse(Wrong::ActionNotWitnessed))
        }
        Stated::Acts(_) => Ok(()),
        // What the attempt found, which the try reads whole to find the
        // ranks: a reason of its own, and each member it mentions where
        // it runs whose statement it did not see.
        Stated::Unseen => {
            let own = (reason == Some(Reason::Own)).then_some(ActionTold::Own { member });
            let mentions = world
                .member_sets
                .items_by(acting.unseen, |one, other| one.cmp(other))
                .into_iter()
                .map(|&of| ActionTold::Mentions { member, of });
            let told = world.action_set(own.into_iter().chain(mentions));
            if told != ActionsToldSet::EMPTY {
                world.tell_actions(told).await;
            }
            Ok(())
        }
    }
}

/// What the block whose member `global` is states of its being an
/// action, as a reader sees it: a block handed in states it on every
/// clock; the block the elaborator writes states it once its members'
/// attempts have ended, its try telling `ActionsStated`, and a clock
/// before that (`Clock::before_actions`) sees none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Stated {
    Acts(luminus_terms::Acts),
    Unseen,
}

impl Reader<'_, '_> {
    /// The one read of what the block whose member `global` is states of
    /// its being an action, as the reader at its clock sees it.
    #[waits]
    pub(crate) fn statement(self, global: Global) -> Result<Stated, Wrong> {
        loop {
            match self.statement_now(global) {
                Ok(stated) => return Ok(stated),
                Err(wanted) => {
                    self.reply(wanted).await?;
                }
            }
        }
    }

    /// `statement`, read at once: what the block states, or the reply it
    /// waits on, which only the elaborator's block, read where its actions
    /// are found, waits on (`member_facts.rs`, `Now`).
    pub(crate) fn statement_now(self, global: Global) -> Result<Stated, Wanted> {
        let world = self.world;
        if global.source.members() != Source::Work || !world.elaborating() {
            return Ok(Stated::Acts(
                world.source(global.source).acts(global.member),
            ));
        }
        if !self.clock.sees_actions() {
            return Ok(Stated::Unseen);
        }
        let stated = StatedActs::of(self.held(Wanted::Actions).ok_or(Wanted::Actions)?);
        Ok(Stated::Acts(
            world
                .statements
                .get(stated.0)
                .get(global.member.index())
                .copied()
                .unwrap_or_default(),
        ))
    }

    /// Whether a definition unfolds for this reader, read at once as
    /// `statement_now` is: where the clock lets it
    /// (`World::unfolds_on_clock`), and it is stated no action (rule 6 of
    /// Rules: a call of an action never reduces).
    pub(crate) fn unfolds_now(self, global: Global) -> Result<bool, Wanted> {
        if !self.world.unfolds_on_clock(self.clock, global) {
            return Ok(false);
        }
        Ok(match self.statement_now(global)? {
            Stated::Acts(acts) => !acts.is_action(),
            Stated::Unseen => true,
        })
    }
}

/// That `asked`'s member read `member` of the block in work as no action,
/// where it did not see its statement: a need, which the block's end
/// checks against what it finds (`ActionTold::ReadAsNone`).
#[waits]
fn read_as_none<'w, 'b>(asked: Asked, member: Member, world: &'w World<'b>) -> () {
    let told = ActionTold::ReadAsNone {
        member: asked.member,
        of: member,
    };
    world.tell_actions(world.action_set([told])).await;
}

/// What a member's attempt in the elaborator's try told of actions, where
/// it did not see the block's statement of them (`Clock::before_actions`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ActionTold {
    /// `member` has a reason of its own to be an action.
    Own { member: Member },
    /// `member` mentions `of` where it runs.
    Mentions { member: Member, of: Member },
    /// `member` read `of` as no action.
    ReadAsNone { member: Member, of: Member },
}

impl ActionTold {
    /// The order what was told is read in: by what it is, then by its
    /// members, which the frame numbers.
    fn order(&self, other: &ActionTold) -> std::cmp::Ordering {
        let key = |told: &ActionTold| match *told {
            ActionTold::Own { member } => (0, member, member),
            ActionTold::Mentions { member, of } => (1, member, of),
            ActionTold::ReadAsNone { member, of } => (2, member, of),
        };
        key(self).cmp(&key(other))
    }
}

/// What the members' attempts told of actions: one fact of the block in
/// work, read whole by its try once every member's attempts have ended, a
/// set whose join is the union, so what an attempt that failed told goes
/// with it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) struct ActionsTold;

impl RuleValue for ActionsTold {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> ActionsTold {
        ActionsTold
    }
}

/// A set of what was told of actions, one handle for equal items
/// (`World::action_sets`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ActionsToldSet(InternedSet<ActionTold>);

impl ActionsToldSet {
    const EMPTY: ActionsToldSet = ActionsToldSet(InternedSet::EMPTY);
}

impl RuleValue for ActionsToldSet {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> ActionsToldSet {
        ActionsToldSet(InternedSet::of(id))
    }
}

impl Fact for ActionsTold {
    type Holds = ActionsToldSet;
    type Read = luminus_rules::ReadWhole;
}

impl<'b> Union<World<'b>> for ActionsTold {
    fn empty(self) -> ActionsToldSet {
        ActionsToldSet::EMPTY
    }
    fn union(self, old: ActionsToldSet, new: ActionsToldSet, world: &World<'b>) -> ActionsToldSet {
        ActionsToldSet(world.action_sets.union(old.0, new.0))
    }
    /// What is told names members, never a value.
    fn holds_a_hole(self, _: ActionsToldSet, _: &World<'b>) -> bool {
        false
    }
}

/// Which members of the block in work are actions, and at what rank: one
/// fact of the elaborator's block, told once by its try.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) struct ActionsStated;

impl RuleValue for ActionsStated {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> ActionsStated {
        ActionsStated
    }
}

/// What `ActionsStated` holds: each member's statement, in the order of
/// the block (`World::statements`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StatedActs(Handle<Box<[luminus_terms::Acts]>>);

impl RuleValue for StatedActs {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> StatedActs {
        StatedActs(Handle::of(id))
    }
}

impl Fact for ActionsStated {
    type Holds = StatedActs;
}

impl<'b> Join<World<'b>> for ActionsStated {
    /// Told once.
    fn join(self, old: StatedActs, new: StatedActs, _: &World<'b>) -> Option<StatedActs> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: StatedActs, _: &World<'b>) -> bool {
        true
    }
    fn holds_a_hole(self, _: StatedActs, _: &World<'b>) -> bool {
        false
    }
}

impl World<'_> {
    /// The set of `told`.
    fn action_set(&self, told: impl IntoIterator<Item = ActionTold>) -> ActionsToldSet {
        ActionsToldSet(self.action_sets.of(told))
    }

    /// Tells the elaborator's block what a member's attempt found of
    /// actions where it did not see their statement.
    fn tell_actions(&self, told: ActionsToldSet) -> Once<()> {
        tells::<ActionsTold>().tell(ElaborateBlock(self.order), ActionsTold, told)
    }

    /// The fact of the elaborator's block that states its actions.
    pub(crate) fn actions_stated_fact(&self) -> luminus_rules::BlockFact<ActionsStated> {
        owned(ElaborateBlock(self.order), ActionsStated)
    }

    /// What the members' attempts told of actions, in the order of what
    /// each is (`ActionTold::order`).
    pub fn actions_told_items(&self, told: ActionsToldSet) -> Vec<ActionTold> {
        self.action_sets
            .items_by(told.0, ActionTold::order)
            .into_iter()
            .copied()
            .collect()
    }

    /// States which members of the elaborator's block are actions, each
    /// member's in the order of the block: its try, once.
    pub fn state_actions(&self, stated: &[luminus_terms::Acts]) -> Once<()> {
        let stated = StatedActs(self.statements.intern(stated.into()));
        tells::<ActionsStated>().tell(ElaborateBlock(self.order), ActionsStated, stated)
    }
}

/// What the members' attempts told of actions, read whole by the
/// elaborator's try, with what acts there, once every attempt has ended.
#[waits]
pub fn actions_told<'w, 'b>(acting: luminus_rules::Acting, world: &'w World<'b>) -> ActionsToldSet {
    whole_value(acting, owned(ElaborateBlock(world.order), ActionsTold)).await
}
