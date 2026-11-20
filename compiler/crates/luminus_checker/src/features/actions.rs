//! Actions (`language/theory.md`, rule 6 of Rules, An action is not a
//! term; `language/syntax.md`, Blocks; `language/values.md`, Constants
//! and keys): which definitions are actions, and which calls are terms.
//!
//! **What an answer carries** (`Acting`, joined in what it reaches,
//! `termination.rs`): the least reason it gives the member around it to
//! be an action where it runs; whether it runs a call that is no term;
//! and the lowest level of a variable of the program it mentions where it
//! runs. A reason is one of its own, or a mention of an action of the
//! block in work at the rank the block states (`luminus_terms::Acts`),
//! and the least is kept. A rule joins its parts' in O(1).
//!
//! - A mention of an action gives a reason: one of the block in work its
//!   rank, one of another block a reason of its own; a declared function
//!   is an action by its type alone. A mention of a variable gives what
//!   its value holds (`Bound`, in the context), and mentions the variable
//!   where it is one of the program.
//! - A part that stands where nothing runs gives no reason and mentions
//!   nothing (`World::erased`): a type, read off its answer, whose type is
//!   a sort (rule 1 of Rules); an argument of a binder held `ghost`; a
//!   `ghost` binding; the body of an erased, tracked or checked function.
//!   The name of a definition given whole to a constructor or a tuple
//!   runs nothing either. A call that is no term there is refused
//!   (LUS4021); inside an expression it is no part a rule may read, since
//!   it is bound in front of its statement.
//! - A function is a value: the calls that are no term in its body are
//!   bound there, and what its body mentions counts where it stands.
//!
//! **A variable** (`Bound`) holds the least reason its value held, where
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
//! leaf for each mention or call that acts, and one node for each part
//! that stands where nothing runs.

use luminus_rules::{Refusal, ask, rule};
use luminus_terms::{Block, Class, Declaration, Form, Kind, Member, Read, Term};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::properties::class::{Answer, TypeClass};
use crate::features::properties::{Property, binders_of};
use crate::features::termination::{Reached, ReachedNode};
use crate::values::{Closure, Elimination, Global, Head, Node, Source, Value};
use crate::world::{Asked, Context, Typed, Wrong};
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
}

fn least<T: Ord>(one: Option<T>, other: Option<T>) -> Option<T> {
    match (one, other) {
        (Some(one), Some(other)) => Some(one.min(other)),
        (one, None) => one,
        (None, other) => other,
    }
}

/// What a variable is to rule 6: the least reason its value holds, and
/// whether it is a variable of the program.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Bound {
    pub(crate) holds: Option<Reason>,
    pub(crate) program: bool,
}

impl Bound {
    /// A variable that holds no action and is no variable of the
    /// program.
    pub(crate) const CLOSED: Bound = Bound {
        holds: None,
        program: false,
    };

    /// A variable of the program that holds no action.
    pub(crate) const PROGRAM: Bound = Bound {
        holds: None,
        program: true,
    };
}

impl World<'_> {
    /// What `reached` runs that rule 6 reads.
    pub(crate) fn acting(&self, reached: Reached) -> Acting {
        reached
            .0
            .map_or(Acting::NOTHING, |id| match self.reached.get(id) {
                ReachedNode::Acting(acting)
                | ReachedNode::Both { acting, .. }
                | ReachedNode::Scope { acting, .. }
                | ReachedNode::Masked { acting, .. } => *acting,
                ReachedNode::Call(_) | ReachedNode::MayNotEnd => Acting::NOTHING,
            })
    }

    /// A leaf that runs `acting`, or nothing.
    pub(crate) fn reached_acting(&self, acting: Acting) -> Reached {
        match acting == Acting::NOTHING {
            true => Reached::default(),
            false => self.reached_leaf(ReachedNode::Acting(acting)),
        }
    }

    /// What `reached` reaches, standing where what it runs counts as
    /// `acting`.
    fn masked(&self, reached: Reached, acting: Acting) -> Reached {
        let Some(id) = reached.0 else {
            return reached;
        };
        if self.acting(reached) == acting {
            return reached;
        }
        let inner = match self.reached.get(id) {
            ReachedNode::Acting(_) => return self.reached_acting(acting),
            ReachedNode::Masked { inner, .. } => *inner,
            _ => reached,
        };
        self.reached_leaf(ReachedNode::Masked {
            inner,
            may_not_end: self.may_not_end(inner),
            joins: self.calls_joins(inner),
            acting,
        })
    }

    /// What a part reaches where nothing runs: no reason and no variable
    /// of the program. A call that is no term stays, for the rule that
    /// placed it to refuse.
    pub(crate) fn erased(&self, reached: Reached) -> Reached {
        let acting = Acting {
            new_value: self.acting(reached).new_value,
            ..Acting::NOTHING
        };
        self.masked(reached, acting)
    }

    /// What the body of a function reaches where the function stands:
    /// its calls that are no term are bound in it.
    pub(crate) fn function_value(&self, reached: Reached) -> Reached {
        let acting = Acting {
            new_value: false,
            ..self.acting(reached)
        };
        self.masked(reached, acting)
    }

    /// What the body of a function of `kind` reaches where the function
    /// stands: the calls that are no term in it are bound there, and
    /// only one that runs gives a reason or mentions a variable of the
    /// program; nothing runs in the others (rule 6 of Rules).
    pub(crate) fn body_of(&self, kind: Kind, reached: Reached) -> Reached {
        match kind {
            Kind::Runs => self.function_value(reached),
            Kind::Erased | Kind::Tracked | Kind::Checked => self.masked(reached, Acting::NOTHING),
        }
    }

    /// What a part given whole to a constructor or a tuple reaches: the
    /// name of a definition there runs nothing.
    fn held_as_name(&self, reached: Reached) -> Reached {
        let acting = Acting {
            acts: None,
            ..self.acting(reached)
        };
        self.masked(reached, acting)
    }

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
    pub(crate) fn runs_nothing(self, reached: Reached) -> Result<(), Refusal> {
        match self.world.acting(reached).new_value {
            true => Err(self.refuse(Wrong::NoTermWhereNothingRuns)),
            false => Ok(()),
        }
    }

    /// Refuses a call that is no term inside an expression: it is bound
    /// in front of its statement (`language/syntax.md`, Blocks).
    pub(crate) fn bound_in_front(self, reached: Reached) -> Result<(), Refusal> {
        match self.world.acting(reached).new_value {
            true => Err(self.refuse(Wrong::NewValueInside)),
            false => Ok(()),
        }
    }

    /// What a mention of the variable `index` runs: what its value holds,
    /// and the variable where it is one of the program.
    pub(crate) fn variable_acting(self, index: u32) -> Reached {
        let world = self.world;
        let context = self.asked.context;
        let bound = world.bound_in(context, index);
        let level = world.depth(context) - 1 - index;
        world.reached_acting(Acting {
            acts: bound.holds,
            new_value: false,
            open: bound.program.then_some(level),
        })
    }
}

/// The reason a mention of `global`, of the type `type_`, gives where it
/// runs: one of the block in work stated an action its rank, one of
/// another block a reason of its own, and a declared function whose type
/// takes or gives a value used once a reason of its own.
#[rule]
pub(crate) fn mentioned<'b>(
    asked: Asked,
    (global, type_): (Global, Value),
    world: &World<'b>,
) -> Result<Reached, Refusal> {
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
    Ok(world.reached_acting(Acting {
        acts: reason,
        ..Acting::NOTHING
    }))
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

/// What each parameter of a function checked against the function type
/// of `closure` is to rule 6: a variable of the program, but for a key,
/// a binder held `ghost`, one the type calls through, and any of a
/// function that gives a type.
pub(crate) fn parameters(world: &World<'_>, closure: Closure) -> Vec<Bound> {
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
            Bound {
                holds: None,
                program: !gives_type
                    && binder.mark != Some(Class::Ghost)
                    && !binder.constant
                    && !through.contains(&(position as u32)),
            }
        })
        .collect()
}

/// What a binding gives its name: a new value is a variable of the
/// program; any other value holds what it runs, and is one where it
/// mentions one bound outside `depth`.
pub(crate) fn binding(acting: Acting, depth: u32) -> Bound {
    match acting.new_value {
        true => Bound::PROGRAM,
        false => Bound {
            holds: acting.acts,
            program: acting.open_at(depth),
        },
    }
}

/// The function of a call, as rule 6 reads it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Callee {
    pub(crate) value: Value,
    pub(crate) type_: Value,
    pub(crate) reached: Reached,
    /// The variable, counted from the innermost, that names the join
    /// point called, where it is one.
    pub(crate) join: Option<u32>,
    /// Whether the call builds a value of a `type` or a type.
    pub(crate) builds: bool,
}

/// An argument of a call, as rule 6 reads it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Given {
    pub(crate) term: Term,
    pub(crate) typed: Typed,
    /// What it reaches as its rule placed it.
    pub(crate) reached: Reached,
    pub(crate) type_: Value,
    pub(crate) mark: Option<Class>,
    pub(crate) value: Value,
}

/// What rule 6 makes of a call: what each argument reaches where it
/// stands, and what the call runs itself.
#[derive(Clone, Debug)]
pub(crate) struct Calling {
    pub(crate) arguments: Vec<Reached>,
    pub(crate) own: Reached,
}

/// Rule 6 at a call of `callee` given `arguments`.
#[rule]
pub(crate) fn called<'b>(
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
        let acting = world.acting(given.reached);
        let at_through = through.contains(&(position as u32));
        let decides = (term && kind == Kind::Runs && !callee.builds) || at_through;
        if acting == Acting::NOTHING && !decides {
            placed.push(given.reached);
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
        let reached = match erased {
            true => {
                here.runs_nothing(given.reached)?;
                world.erased(given.reached)
            }
            false => {
                here.bound_in_front(given.reached)?;
                match callee.builds && matches!(world.block.form(given.term), Form::Mention(..)) {
                    true => world.held_as_name(given.reached),
                    false => given.reached,
                }
            }
        };
        placed.push(reached);
        if !decides || !held.code {
            continue;
        }
        let known = !acting.open_at(depth)
            && acting.acts.is_none()
            && !holds_action(here, &mut budget, given.value)?;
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
        own: world.reached_acting(own),
    })
}

/// Whether the function of a call that runs is known: a definition or a
/// declared function that is no action, a function written in place
/// whose body mentions none, a variable that is no variable of the
/// program, or a join point whose function mentions no action.
fn callee_known(here: Here<'_, '_>, budget: &mut Budget, callee: Callee) -> Result<bool, Refusal> {
    let world = here.world;
    if let Some(index) = callee.join {
        return Ok(world.bound_in(here.asked.context, index).holds.is_none());
    }
    let value = here.weak_head(budget, callee.value)?;
    Ok(match world.store.node(value) {
        Node::Function { closure, .. } => match closure.source {
            // A function of another block is reached only through a
            // definition that is no action, whose body runs none.
            Source::Imported(_) => true,
            Source::Work => world.acting(callee.reached).acts.is_none(),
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
                        && index
                            .is_some_and(|index| !world.bound_in(here.asked.context, index).program)
                }
                Head::Join(_) => true,
                Head::Cast(_) | Head::Repeated(_) | Head::Moved(_) => false,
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
    let acting = world.acting(world.answer(body).reached);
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
