//! The search for tokens (`language/tokens.md`, The search for tokens):
//! the first of the language's ways of finding what the source leaves
//! out (`language/syntax.md`, What is left out).
//!
//! - **A request** is a hole the source leaves out, a binder a call leaves
//!   out or a `_`, asked for at a type held `tracked`. The question that
//!   asks for it at a type posts an action that reads that class
//!   (`TokenAsked`), beside the items of the later stages, and that action
//!   posts the item of a request: an action of the first stage, taken
//!   before those, once nothing else in its attempt can move, so what is
//!   still open in the request is what the request leaves open. A hole of
//!   any other type opens no trial, and the class of a type of no head
//!   (below) is not asked.
//! - **Its head** is what its type reads at its weak head: a `type` or a
//!   constructor applied, or a variable or a member that does not open,
//!   applied; its arguments are those of that application. An argument
//!   that stands as a hole is open, wholly, whether or not it is told:
//!   the search reads no absence, which two runs of it at one barrier
//!   would read in an order. Any other is fixed, and so is a hole that
//!   stands for a node the program writes, which its form decides.
//! - **The candidates** are what is met in scope where the hole stands
//!   (`hypothesis.rs`, `met_in_scope`): each variable and its fields at any
//!   depth, of a record or a tuple, whose type is held `tracked`, of a
//!   variable not marked `ghost`.
//! - **A candidate answers** where its type has the request's head and
//!   each argument the request fixes converts with its own. Where exactly
//!   one answers, each argument the request leaves open is required the
//!   same as the token's, in order, and the hole is told the token: an
//!   open argument told otherwise refuses the trial. Two candidates told
//!   apart only by a told argument both answer, and are counted apart. The
//!   search never guesses and never goes back (Jacobs et al., NFM 2011,
//!   `consume_chunk_core`; Pulte et al., POPL 2023, 2.5).
//! - **The count** of the hole (`holes.rs`) is the count of the token it
//!   was told, at the node it was left out at: the checker refuses a
//!   token used twice there.
//!
//! The search reads no use: a token a statement before spent is a
//! candidate still. Where two answer, or none does (an address the
//! arithmetic proves the same, a token opened by taking a value apart or
//! built, a move), the request is counted apart.
//!
//! Time: for a request, the reading of what is met in scope, and for each
//! candidate of its head one conversion of each argument it fixes.

use luminus_checker::{
    Comparison, Head, Hold, Node, Reader, SolutionNode, Standing, Value as CheckerValue, Wrong,
    held_at,
};
use luminus_rules::{
    Acting, Action, Array, Choice, ContentOrder, Datum, Hole, Refusal, Stage, indices, post,
    region, require, tell, waits,
};
use luminus_structures::Handle;
use luminus_terms::Class;

use crate::Elaborating;
use crate::decided::mention;
use crate::holes::{Left, Stands, entry, place_of};

/// A hole the source leaves out, a binder or a `_`, and the type it is
/// asked for at, as the question that asks for it reads it: the call's
/// entries and the binders it leaves out are there as written, where its
/// type hole reads each argument as a part of its own.
#[derive(Clone, Debug, luminus_rules::Identity, ContentOrder)]
pub struct Request {
    pub(crate) hole: Hole,
    pub(crate) type_: CheckerValue,
}

impl Elaborating<'_> {
    /// That `hole` is asked for at `type_`, a request where that type is
    /// held `tracked`.
    pub(crate) fn token_asked(&self, hole: Hole, type_: CheckerValue) -> TokenAsked {
        TokenAsked(self.requests.intern(Request { hole, type_ }))
    }
}

/// What a request asks of the search: its hole's description, the
/// question it reads the type at, how deep the hole's scope is, and the
/// type; none where the hole is no binder or `_` left out.
#[waits]
fn request_type<'w, 'b>(
    world: &'w Elaborating<'b>,
    request: Handle<Request>,
) -> Result<
    Option<(
        crate::holes::HoleDescription,
        luminus_checker::Asked,
        u32,
        CheckerValue,
    )>,
    Refusal,
> {
    let Request { hole: cell, type_ } = *world.requests.get(request);
    let hole = entry(cell, world).await;
    let (
        Stands::LeftOut {
            left: Left::Binder { .. } | Left::Hole,
            ..
        },
        Some(type_hole),
    ) = (hole.stands, hole.type_)
    else {
        return Ok(None);
    };
    let checker = &world.world;
    let depth = checker.scope_depth(hole.scope);
    let type_term = mention(world, type_hole, depth)
        .map_err(|()| checker.member_fault(checker.scope_member(hole.scope), Wrong::Malformed))?;
    let asked = checker.asked_at(hole.scope, type_term);
    Ok(Some((hole, asked, depth, type_)))
}

/// The stage of the search for tokens: the first of the language's ways
/// of finding what the source leaves out.
pub(crate) const TOKENS: Stage = Stage(1);

/// That a hole the source leaves out, asked for at a type, is a request
/// where that type is held `tracked`: an action that propagates, which
/// posts the search (`FromTokens`) for a request alone.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct TokenAsked(pub(crate) Handle<Request>);

impl Action for TokenAsked {
    type Owner = crate::forms::Forms;
}

/// The search posted for the hole of `action` where it is a request.
#[waits]
pub(crate) fn token_asked<'w, 'b>(
    action: TokenAsked,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let Some((hole, asked, _, goal)) = request_type(world, action.0).await? else {
        return Ok(());
    };
    // A type the search reads no head of, as a function type or a sort, is
    // no request: its class is not asked.
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let headed = headed(reader, goal, world)
        .await
        .map_err(|wrong| checker.member_fault(member, wrong))?;
    if headed.is_some() && held_at(asked, (goal, Standing::Runs), checker).await? == Hold::Tracked {
        post(FromTokens(action.0)).await;
    }
    Ok(())
}

/// That a hole the source leaves out, asked for at a type held `tracked`,
/// takes the token in scope that answers it: an action of the first stage,
/// posted by `TokenAsked`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct FromTokens(pub(crate) Handle<Request>);

impl Action for FromTokens {
    type Owner = crate::forms::Forms;
}

impl<'b> Choice<Elaborating<'b>> for FromTokens {
    const STAGE: Stage = TOKENS;
}

/// What a request or a candidate reads at its head: what it is applied
/// to there, and the arguments of that application.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Headed {
    Former(luminus_checker::Global),
    Variable(u32),
}

/// The hole of `action` told the one token in scope that answers it.
#[waits]
pub(crate) fn from_tokens<'w, 'b>(
    action: FromTokens,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let cell = world.requests.get(action.0).hole;
    let Some((hole, asked, depth, goal)) = request_type(world, action.0).await? else {
        return Ok(());
    };
    let Stands::LeftOut {
        statement, node, ..
    } = hole.stands
    else {
        return Ok(());
    };
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let reader = Reader::of(checker, under).in_run(region().await);
    let Some((head, arguments)) = headed(reader, goal, world).await.map_err(fault)? else {
        return Err(fault(Wrong::Malformed));
    };
    let mut open: Array<bool> = Array::new();
    for index in indices(0..arguments.len()) {
        let argument = arguments.read(world)[index];
        // An argument that stands as a hole is open, what it reads, told or
        // not, required the same as the token's; but a node the call
        // writes, which its form decides, is fixed.
        let at_hole = match reader.store().hole_as_it_stands(argument) {
            Some(argument) => {
                let stands = entry(argument, world).await.stands;
                !matches!(stands, Stands::Node { .. })
            }
            None => false,
        };
        open = open.with(at_hole, world);
    }
    let met = crate::hypothesis::met_in_scope(world, hole).await?;
    let mut answers: Array<usize> = Array::new();
    for at in indices(0..met.len()) {
        let (term, candidate, level) = met.read(world)[at];
        if checker.scope_mark(hole.scope, level) == Some(Class::Ghost) {
            continue;
        }
        let Some((its_head, its_arguments)) =
            headed(reader, candidate, world).await.map_err(fault)?
        else {
            continue;
        };
        if its_head != head || its_arguments.len() != arguments.len() {
            continue;
        }
        let at_candidate = checker.asked_at(hole.scope, term);
        if held_at(at_candidate, (candidate, Standing::Runs), checker).await? != Hold::Tracked {
            continue;
        }
        let mut fixed_same = true;
        for index in indices(0..arguments.len()) {
            if open.read(world)[index] {
                continue;
            }
            let (asked_for, its_own) = (
                arguments.read(world)[index],
                its_arguments.read(world)[index],
            );
            let same = reader
                .compare(depth, its_own, asked_for, Comparison::Same)
                .await
                .map_err(fault)?;
            if !same {
                fixed_same = false;
                break;
            }
        }
        if fixed_same {
            answers = answers.with(at, world);
        }
    }
    let &[answer] = answers.read(world) else {
        let form = match answers.is_empty() {
            true => NONE_ANSWERS,
            false => SEVERAL_ANSWER,
        };
        return Err(counted_apart(world, (statement, node, member), form));
    };
    let term = met.read(world)[answer].0;
    // The arguments the request leaves open are unified with the token's,
    // argument by argument, in order, so that one whose type names an
    // earlier one is unified after it.
    let its_arguments = match headed(reader, met.read(world)[answer].1, world)
        .await
        .map_err(fault)?
    {
        Some((_, its_arguments)) => its_arguments,
        None => return Err(fault(Wrong::Malformed)),
    };
    for index in indices(0..arguments.len()) {
        if !open.read(world)[index] {
            continue;
        }
        let (asked_for, its_own) = (
            arguments.read(world)[index],
            its_arguments.read(world)[index],
        );
        let same = (asked.context(), its_own, asked_for, Comparison::Same);
        require(checker.converts(asked, same), ()).await;
    }
    // A token is a value of its own, a variable or a field of one: told as
    // a term at the depth of the hole's scope, it is read with no
    // definition a binding gives its variable, which would leave its class
    // with no head (`luminus_checker`, `variable_shape`).
    tell(
        acting,
        cell,
        checker.solved(SolutionNode::Rebuilt(term, depth)),
    )
    .await;
    Ok(())
}

/// A request no candidate answers by conversion: where a token is built,
/// opened, moved or proved the same by the arithmetic, or where none is.
const NONE_ANSWERS: &str = "a token no candidate answers";

/// A request several candidates answer: where one was spent before, or
/// where the address or a later argument tells them apart, or where the
/// program must name one.
const SEVERAL_ANSWER: &str = "a token several candidates answer";

/// The refusal of a request the search does not answer yet, counted apart
/// at the node it was left out at.
fn counted_apart(
    world: &Elaborating<'_>,
    (statement, node, member): (u32, luminus_syntax::Node, luminus_terms::Member),
    form: &'static str,
) -> Refusal {
    world
        .world
        .node_fault(member, place_of(statement, node), Wrong::Unwritten(form))
}

/// What `value` reads at its weak head, where it is applied to a `type`, a
/// constructor, a member that does not open or a variable: that, and the
/// arguments it is applied to. None for any other value.
#[waits]
fn headed<'w, 'b>(
    reader: Reader<'w, 'b>,
    value: CheckerValue,
    world: &'w Elaborating<'b>,
) -> Result<Option<(Headed, Array<CheckerValue>)>, Wrong> {
    let read = reader.weak_head(value).await?;
    let store = reader.store();
    Ok(match store.node(read) {
        Node::Rigid {
            global, arguments, ..
        } => Some((
            Headed::Former(global),
            Array::of(store.list(arguments).iter().copied(), world),
        )),
        Node::Waits { head, spine } => {
            let headed = match head {
                Head::Global(global, _) => Headed::Former(global),
                Head::Variable(level) => Headed::Variable(level),
                _ => return Ok(None),
            };
            let mut arguments = Vec::new();
            for elimination in store.eliminations(spine) {
                let luminus_checker::Elimination::Apply(applied) = elimination else {
                    return Ok(None);
                };
                arguments.extend_from_slice(store.list(applied));
            }
            Some((headed, Array::of(arguments, world)))
        }
        _ => None,
    })
}
