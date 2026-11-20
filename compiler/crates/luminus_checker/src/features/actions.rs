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
//! reduces: an action never unfolds (`evaluate.rs`), and a binding of
//! such a call makes its name a new value (`sequences.rs`). A binder its
//! function's type calls through, and a key, is given only what may stand
//! in a type: what mentions no variable of the program and no action, and
//! ends (LUS4021, LUS5003).
//!
//! Time: O(1) to join two answers and for each mention; for a call, one
//! question of the type of its callee where it runs, one of each binder's
//! type where its argument mentions something rule 6 reads, and for an
//! argument that holds a code address the parts of its value down to the
//! functions it holds; at a member, the binders of its type. Space: one
//! value for each answer.

use luminus_rules::{Refusal, ask, rule};
use luminus_terms::{Block, Class, Declaration, Form, Kind, Member, Read, Term};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::answers::{Builds, Event, Stands};
use crate::features::properties::class::{Answer, TypeClass};
use crate::features::properties::{Property, binders_of};
use crate::values::{Closure, Elimination, Global, Head, Node, Source, Value};
use crate::world::{Asked, Bound, Context, Typed, Wrong};
use luminus_structures::Set;

/// A reason for the member around to be an action: one of its own, below
/// every rank, or a mention of an action of the block in work at a rank.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Reason {
    Own,
    Rank(std::num::NonZeroU32),
}

/// What a term runs that rule 6 reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Acting {
    /// The least reason it gives where it runs.
    pub(crate) acts: Option<Reason>,
    /// Whether it runs a call that is no term.
    pub(crate) new_value: bool,
    /// The lowest level of a variable of the program it mentions where
    /// it runs.
    pub(crate) open: Option<u32>,
}

impl Acting {
    pub(crate) const NOTHING: Acting = Acting {
        acts: None,
        new_value: false,
        open: None,
    };

    pub(crate) fn join(self, other: Acting) -> Acting {
        Acting {
            acts: least(self.acts, other.acts),
            new_value: self.new_value || other.new_value,
            open: least(self.open, other.open),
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
        Acting { acts: None, ..self }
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
#[derive(Clone, Default, Debug)]
pub(crate) struct Acts {
    acting: Acting,
    /// The function of a call, and its arguments, until the call is
    /// told.
    callee: Acting,
    given: Vec<Given>,
    /// What the name the last part binds holds and how it is bound,
    /// and whether that part runs a call that is no term.
    bound: (Option<Reason>, Bound, bool),
}

impl Acts {
    fn add(&mut self, acting: Acting) {
        self.acting = self.acting.join(acting);
    }

    /// What a branch of the rule starts from: nothing.
    pub(crate) fn branch(&self) -> Acts {
        Acts::default()
    }

    /// What two branches run.
    pub(crate) fn join(mut self, other: Acts) -> Acts {
        self.add(other.acting);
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
        match world.store.node(type_) {
            Node::Sort { .. } => self.acting.erased(),
            _ => self.acting,
        }
    }
}

/// Takes what `typed` runs where `stands` says, read where `asked`
/// stands.
#[rule]
pub(crate) fn place<'b>(
    asked: Asked,
    (mut acts, typed, stands): (Acts, Typed, Stands),
    world: &World<'b>,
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
            acts.add(acting);
        }
        Stands::Taken(_) => {
            here.runs_nothing(acting)?;
            acts.add(acting.erased());
        }
        Stands::Value
        | Stands::Binder(_)
        | Stands::Field { .. }
        | Stands::Projected(_)
        | Stands::LabelEntry { .. } => acts.add(acting),
        Stands::Opened { .. } | Stands::TakenApart => {
            acts.add(acting);
            let (holds, bound) = binding(acting, depth);
            acts.bound = (holds, bound, acting.new_value);
        }
        // A call of a join point runs what its function mentions.
        Stands::JoinFunction { .. } => {
            acts.add(acting);
            acts.bound = (acting.acts, Bound::Closed, false);
        }
        // Nothing runs in a `ghost` binding.
        Stands::Bound {
            ghost, constant, ..
        } => {
            match ghost {
                true => {
                    here.runs_nothing(acting)?;
                    acts.add(acting.erased());
                }
                false => acts.add(acting),
            }
            let (holds, bound) = match (constant, ghost) {
                (true, _) => (None, Bound::Constant),
                (false, true) => (None, Bound::Closed),
                (false, false) => binding(acting, depth),
            };
            acts.bound = (holds, bound, acting.new_value);
        }
        Stands::Argument { term, at, .. } => acts.given.push(Given {
            term,
            typed,
            acting,
            type_: at.type_,
            mark: at.mark,
            value: None,
        }),
        Stands::Callee => acts.callee = acting,
        // Nothing runs in an erased function; what the body of any other
        // runs is bound in it.
        Stands::Body(body) => {
            if body.kind == Kind::Erased {
                here.runs_nothing(acting)?;
            }
            acts.add(acting.body_of(body.kind));
        }
    }
    Ok(acts)
}

/// Takes what `event` says, read where `asked` stands.
#[rule]
pub(crate) fn event<'b>(
    asked: Asked,
    (mut acts, event): (Acts, Event),
    world: &World<'b>,
) -> Result<Acts, Refusal> {
    let here = Here::new(world, asked);
    match event {
        Event::Variable(index) => acts.add(here.variable_acting(index)),
        // What it runs comes before the mention.
        Event::Mention { global, type_ } => {
            let acting = mentioned(asked, (global, type_), world).await?;
            acts.add(acting);
        }
        Event::Call(call) => {
            let callee = Callee {
                value: call.value,
                type_: call.type_,
                acting: acts.callee,
                join: call.join,
                builds: call.builds != Builds::Nothing,
            };
            let mut given = std::mem::take(&mut acts.given);
            for (given, value) in given.iter_mut().zip(call.values) {
                given.value = Some(value);
            }
            let calling = called(asked, (callee, given), world).await?;
            acts.add(acts.callee);
            acts.add(calling.own);
            for acting in calling.arguments {
                acts.add(acting);
            }
        }
        Event::Branches {
            branches: Some(branches),
            ..
        } => acts.add(branches.acting.acting),
        Event::Moves => acts.add(Acting {
            new_value: true,
            ..Acting::NOTHING
        }),
        Event::Branches { branches: None, .. }
        | Event::Binds(_)
        | Event::Fields(_)
        | Event::Through(_)
        | Event::Close => {}
    }
    Ok(acts)
}

impl World<'_> {
    /// Whether `global` is stated an action, or is a declared function
    /// whose type its call reads.
    fn stated_action(&self, global: Global) -> bool {
        let block = self.source(global.source);
        matches!(
            block.declaration(global.member),
            Some(Declaration::Definition { .. } | Declaration::Declared { .. })
        ) && block.acts(global.member).is_action()
    }
}

impl Here<'_, '_> {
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
            new_value: false,
            open: (variable.bound == Bound::Program).then_some(level),
        }
    }
}

/// The reason a mention of `global`, of the type `type_`, gives where it
/// runs: one of the block in work stated an action its rank, one of
/// another block a reason of its own, and a declared function whose type
/// takes or gives a value used once a reason of its own.
#[rule]
fn mentioned<'b>(
    asked: Asked,
    (global, type_): (Global, Value),
    world: &World<'b>,
) -> Result<Acting, Refusal> {
    let block = world.source(global.source);
    let reason = match (block.declaration(global.member), block.acts(global.member)) {
        (
            Some(Declaration::Definition { .. } | Declaration::Declared { .. }),
            luminus_terms::Acts::Yes { rank },
        ) => Some(match global.source {
            Source::Work => Reason::Rank(rank),
            Source::Imported(_) => Reason::Own,
        }),
        (Some(Declaration::External { .. }), _) => {
            takes_or_gives(asked, (type_, Context::EMPTY), world)
                .await?
                .then_some(Reason::Own)
        }
        _ => None,
    };
    Ok(Acting {
        acts: reason,
        ..Acting::NOTHING
    })
}

/// Whether `type_`, read in `context`, is the type of a function that is
/// not erased and takes or gives a value used once: a binder
/// written `tracked`, or a binder or the result of a type known to be
/// used once as its mark holds it.
#[rule]
pub(crate) fn takes_or_gives<'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &World<'b>,
) -> Result<bool, Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let head = here.reader_in(context).weak_head(&mut budget.work(), type_);
    let head = head.map_err(|wrong| here.refuse(wrong))?;
    let Node::FunctionType { kind, closure } = world.store.node(head) else {
        return Ok(false);
    };
    // The library and the kernel read a function the checker runs as
    // one that runs here, where the text names only those that run or
    // are tracked.
    if kind == Kind::Erased {
        return Ok(false);
    }
    let reader = here.reader_in(context);
    let marks = binders_of(world, closure);
    let mut values = Vec::new();
    let mut inner = context;
    for index in 0..reader.binders(closure) {
        let mark = marks.get(index).copied().flatten();
        if mark == Some(Class::Tracked) {
            return Ok(true);
        }
        let binder = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(|wrong| here.refuse(wrong))?;
        if used_once(asked, (binder, inner, mark), world).await? {
            return Ok(true);
        }
        values.push(world.store.variable(world.depth(inner)));
        inner = world.bind(inner, binder, None);
    }
    let result = reader
        .result(&mut budget.work(), closure, &values)
        .map_err(|wrong| here.refuse(wrong))?;
    used_once(asked, (result, inner, None), world).await
}

/// Whether a value of `type_`, read in `context`, held under `mark`, is
/// known to be used once.
#[rule]
fn used_once<'b>(
    asked: Asked,
    (type_, context, mark): (Value, Context, Option<Class>),
    world: &World<'b>,
) -> Result<bool, Refusal> {
    let class = ask(world.property(Property::Class, type_, context, world.whole_clock()))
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
#[rule]
fn holding<'b>(
    asked: Asked,
    (type_, context, mark): (Value, Context, Option<Class>),
    world: &World<'b>,
) -> Result<Holding, Refusal> {
    let clock = world.whole_clock();
    let class = ask(world.property(Property::Class, type_, context, clock))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    let class = TypeClass::of_word(class.0).marked(mark);
    if class.in_program == Answer::No {
        return Ok(Holding {
            ghost: class.used_once == Answer::No,
            code: false,
        });
    }
    let code = ask(world.property(Property::Code, type_, context, clock))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(Holding {
        ghost: false,
        code: code.0 != 0,
    })
}

/// The binders of the function type `term`, written in `block`, that a
/// later binder's type or the result calls through, by their positions:
/// a call whose callee is the binder. One loop over the parts still to
/// read, each with the binders of the type before it and its own binders
/// opened around it.
pub(crate) fn calls_through(block: &Block, term: Term) -> Vec<u32> {
    let Form::FunctionType {
        binders, result, ..
    } = block.form(term)
    else {
        return Vec::new();
    };
    let mut called = Vec::new();
    let mut work: Vec<(Term, u32, u32)> = Vec::new();
    for position in 1..binders.len() {
        work.push((binders.get(position).type_, position as u32, 0));
    }
    work.push((result, binders.len() as u32, 0));
    let mut seen = Set::default();
    while let Some((term, before, inside)) = work.pop() {
        // A term that sees no binder of the type calls through none.
        if block.free_range(term) <= inside || !seen.insert((term, before, inside)) {
            continue;
        }
        let form = block.form(term);
        if let Form::Application { function, .. } = form
            && let Form::Variable(index) = block.form(function)
            && let Some(out) = index.checked_sub(inside)
            && out < before
        {
            called.push(before - 1 - out);
        }
        form.parts(|branch| block.branch_form(branch), &mut |part, more| {
            work.push((part, before, inside + more))
        });
    }
    called.sort_unstable();
    called.dedup();
    called
}

/// Whether each parameter of a function checked against the function
/// type of `closure` is a variable of the program to rule 6: each is,
/// but for a key, a binder held `ghost`, one the type calls through, and
/// any of a function that gives a type.
pub(crate) fn parameters(world: &World<'_>, closure: Closure) -> Vec<bool> {
    let block = world.source(closure.source);
    let Form::FunctionType {
        binders, result, ..
    } = block.form(closure.term)
    else {
        return Vec::new();
    };
    // The body of a function that gives a type is a type, where nothing
    // runs (rule 3 of Rules).
    let gives_type = matches!(block.form(result), Form::Sort(..));
    let through = calls_through(block, closure.term);
    (0..binders.len())
        .map(|position| {
            let binder = binders.get(position);
            !gives_type
                && binder.mark != Some(Class::Ghost)
                && !binder.constant
                && !through.contains(&(position as u32))
        })
        .collect()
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
#[derive(Clone, Debug)]
struct Calling {
    arguments: Vec<Acting>,
    own: Acting,
}

/// Rule 6 at a call of `callee` given `arguments`.
#[rule]
fn called<'b>(
    asked: Asked,
    (callee, arguments): (Callee, Vec<Given>),
    world: &World<'b>,
) -> Result<Calling, Refusal> {
    let here = Here::new(world, asked);
    let context = asked.context;
    let depth = world.depth(context);
    let mut budget = Budget::new();
    let head = here.read_type(&mut budget, callee.type_)?;
    let Node::FunctionType { kind, closure } = world.store.node(head) else {
        return Err(here.refuse(Wrong::Malformed));
    };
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
                Kind::Runs => callee_known(here, &mut budget, callee)?,
            };
        }
    }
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
            through
        }
        _ => Vec::new(),
    };
    let mut placed = Vec::with_capacity(arguments.len());
    // An iterator of its own: no borrow is held across a question.
    for (position, given) in arguments.clone().into_iter().enumerate() {
        let acting = given.acting;
        let at_through = through.contains(&(position as u32));
        let decides = (term && kind == Kind::Runs && !callee.builds) || at_through;
        if acting == Acting::NOTHING && !decides {
            placed.push(acting);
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
                match callee.builds && matches!(world.block.form(given.term), Form::Mention(..)) {
                    true => acting.held_as_name(),
                    false => acting,
                }
            }
        };
        placed.push(placing);
        if !decides || !held.code {
            continue;
        }
        let value = given.value.ok_or_else(|| here.refuse(Wrong::Malformed))?;
        let known = !acting.open_at(depth)
            && acting.acts.is_none()
            && !holds_action(here, &mut budget, value)?;
        if at_through {
            if !known {
                return Err(here.refuse(Wrong::CalledThroughNotKnown));
            }
            here.ends_here(world.standing(given.typed))?;
        } else if !known {
            term = false;
        }
    }
    own.new_value = !term;
    Ok(Calling {
        arguments: placed,
        own,
    })
}

/// Whether the function of a call that runs is known: a definition or a
/// declared function that is no action, a function written in place
/// whose body mentions none, a variable that is no variable of the
/// program, or a join point whose function mentions no action.
fn callee_known(here: Here<'_, '_>, budget: &mut Budget, callee: Callee) -> Result<bool, Refusal> {
    let world = here.world;
    if let Some(index) = callee.join {
        return Ok(world.variable(here.asked.context, index).acts.is_none());
    }
    let value = here.weak_head(budget, callee.value)?;
    Ok(match world.store.node(value) {
        Node::Function { closure, .. } => match closure.source {
            // A function of another block is reached only through a
            // definition that is no action, whose body runs none.
            Source::Imported(_) => true,
            Source::Work => callee.acting.acts.is_none(),
        },
        Node::Waits { head, spine } => {
            let eliminations = world.store.eliminations(spine);
            match head {
                Head::Global(global, _) => eliminations.is_empty() && !world.stated_action(global),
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
                Head::Cast(_) | Head::Repeated(_) | Head::Moved(_) | Head::Unanswered(_) => false,
            }
        }
        _ => false,
    })
}

/// Whether `value` holds an action as it computes: a definition stated
/// one, in a part of a value built of constructors and tuples. A function
/// written in place and a variable are read off the term, by what it
/// mentions. One loop over the parts still to read.
fn holds_action(here: Here<'_, '_>, budget: &mut Budget, value: Value) -> Result<bool, Refusal> {
    let world = here.world;
    let store = &world.store;
    let mut stack = vec![value];
    while let Some(value) = stack.pop() {
        budget.work().step().map_err(|wrong| here.refuse(wrong))?;
        match store.node(here.weak_head(budget, value)?) {
            Node::Rigid { arguments, .. } => stack.extend_from_slice(store.list(arguments)),
            Node::Tuple(fields) => stack.extend_from_slice(store.list(fields)),
            Node::Waits {
                head: Head::Global(global, _),
                spine,
            } if store.eliminations(spine).is_empty() && world.stated_action(global) => {
                return Ok(true);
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
#[rule]
pub(crate) fn member_acts<'b>(
    asked: Asked,
    (member, declared, body): (Member, Value, Typed),
    world: &World<'b>,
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
    match world.block.acts(member) {
        luminus_terms::Acts::No if reason.is_some() => Err(refuse(Wrong::ActionNotStated)),
        luminus_terms::Acts::Yes { rank }
            if reason.is_none_or(|reason| reason >= Reason::Rank(rank)) =>
        {
            Err(refuse(Wrong::ActionNotWitnessed))
        }
        _ => Ok(()),
    }
}
