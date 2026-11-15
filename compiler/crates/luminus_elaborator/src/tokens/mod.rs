//! The search for tokens (`language/tokens.md`, The search for tokens).
//!
//! **Where it runs.** A call whose binders it leaves out are a token of
//! one value, and the binders its type reads, gives them last
//! (`luminus_kernel`, `Argument::Last`, `Check::given_last`): the rule
//! walks the other arguments first, then asks the driver once where they
//! ended, where the search runs and writes its moves in front, and then
//! asks each binder given last again. So what a call bound in front gave
//! back is in scope, the token found is a variable written where its
//! binder stood, and the binders its request leaves open are made after
//! the moves, so a move that gives a new value, as `thaw` its part, is in
//! their scope. A request whose address is not known there waits as an
//! unknown for the end of its statement (`unify.rs`, `settle_token`),
//! where only a token as it stands answers it.
//!
//! **A request** is the type of the binder: a former and its arguments.
//! The search reads three of them by their type in the former's
//! declaration, with no list of names: the first of type `Pointer(_)` is
//! the address, one of type `Part` the part, one of type `Content(_)` the
//! content. So `Access`, `Allocation`, `Frozen` and `Seen` are chosen by
//! their address, and `Stake` by all its arguments.
//!
//! **Candidates** are the tokens of the scope whose type has that former,
//! each a local or a field at any depth of one held `tracked`
//! (`Check::held_local`, so a field of a value held `tracked` of a
//! `ghost type` is one; `unify.rs`, `Hypotheses`), that no use on the
//! path to here spent
//! (`Check::spent`). A local bound to a value is read through its value.
//!
//! **The answer.** Where the former has an address, the address chooses:
//! each candidate's is the same as the one asked, by conversion then by
//! decided equality, apart, or neither. A budget passed on any candidate
//! keeps the request from being answered (LUS9002); otherwise the pieces
//! proved the same answer, each cast to the address asked, and where none
//! is, one neither the same nor apart is LUS4008, and none at all LUS4018.
//! Pieces at one address are joined first, so one token at most answers
//! for an address, and the part asked is then split off it. A former with
//! no address is answered by the one candidate whose arguments the
//! request fixes are the same, and several are LUS4020. A content
//! `.Uninitialized` asked of one of class `free` is forgotten first, and
//! of one used once is LUS4006. Where no access answers a request that
//! leaves its part open, a `Frozen` at the address does: `thaw` gives an
//! access of some part, and after the statement `freeze` takes back what
//! the call gave back (`refrozen`).
//!
//! **Where the address is read.** An address is read as a root and steps
//! (`addresses.rs`). The candidates at the roots of the class of the
//! address asked answer first, each through the equations in scope that
//! define a root; where none of those answers, every other does. A token
//! above the address asked is cut down to it a step at a time, and pieces
//! below it are mended where their shell is at it, each piece found at its
//! own address (`pieces.rs`; `cut_down`, `mended_at`). A token in the
//! content of an access in scope is reached by cutting the access
//! (`opened_content`), and one in a field of a `tracked` value whose type
//! leaves one constructor by its indices by taking the value apart in
//! front (`opened_alone`). A request no token answers is built where its
//! type is a tuple type or leaves one constructor that can be built
//! (`buildable`, `Check::alone`).
//!
//! **Moves.** Each thing the search does to a token is a call of a
//! `tracked function` of `memory.lus` it writes, bound in front of the
//! statement (`split_part`, `join_part`, `forget`, `thaw`), given each token it
//! moves by its name, so the kernel counts and types it as any call.
//!
//! **Loops and join points.** A loop and a join point are handed every
//! token the search could take inside (`loops.rs`, `handed_locals`, never
//! the mark of a cell). At a call of a loop, a token a use on the path
//! spent is asked of the search, as a call asks one it leaves out
//! (`carried_operand`), and its exits meet as the ends of a `match` do
//! (`meetings.rs`), so every token it carries comes back out of it but one
//! an exit's value took. A loop that writes a local with an address hands
//! on the value of the cell as an erased binder with no name, before the
//! access, which holds `.Initialized(v)` of it (`with_cells`).
//!
//! The search never goes back: it reads what is in scope, writes each move
//! once and takes the one token that answers, as VeriFast, CN and Steel
//! take the unique match and never backtrack (Jacobs et al., NFM 2011,
//! `assertions.ml`, `consume_chunk_core`; Pulte et al., POPL 2023, 2.5;
//! Fromherz et al., ICFP 2021, 4).
//!
//! **Not written yet: the facts of the tokens.** The six facts of
//! `memory.lus` (`bounded`, `apart`, `held_ranges_do_not_overlap`,
//! `agree`, `below_frozen` and `placed`) of the tokens in scope are
//! hypotheses of a hole only where the hole speaks of what the fact speaks
//! of: `placed` where the goal or a hypothesis not stated of a token
//! mentions `address`, `size`, `align` or `Aligned`; `bounded` and the
//! part of `below_frozen` where it mentions a `Part` or its operations;
//! the others everywhere. A goal that holds an unknown speaks of
//! everything. A fact of two tokens is stated only where a problem of
//! decided arithmetic or of decided equality names what it speaks of in
//! each token: the addresses for `apart`, the starts and counts for
//! `held_ranges_do_not_overlap`, the contents for `agree`; it is not read
//! of two accesses inside two fields of one record, which are apart by
//! their paths. A request at an address that nothing ties to a second
//! token reads no pair. This bounds the cost: a hole reads the facts of
//! the tokens it mentions, so a scope of N tokens adds no fact, and no
//! pair, to a goal that mentions none.
//!
//! Time: for a request, O(the tokens of its former in scope), each one
//! comparison of two addresses and, where conversion does not answer, two
//! decided goals; O(the uses of each local) to tell it is spent; a move
//! is one call.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Budget, Fresh, Local, Parameter, Shape, Typed, Value};
use luminus_syntax::Node;
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::Operand;
use crate::roles::Role;
use crate::unknowns::Purpose;

mod address;
mod frozen;
mod mend;
mod moves;
mod report;
mod request;

use address::*;
use frozen::*;
use mend::*;
use moves::*;
use report::*;
use request::*;

pub(crate) use address::{access_address, access_holding, held_at, token_of_field};
pub(crate) use frozen::{refrozen, refrozen_in_front};
pub(crate) use moves::{held_local, memory_value, token_walked, value_operand, written};
pub(crate) use report::no_room;
pub(crate) use request::{Proved, address_of, prove};

/// The arguments of a token type the search reads by their type.
#[derive(Clone, Copy, Default)]
pub(super) struct Roles {
    pub(super) address: Option<usize>,
    pub(super) part: Option<usize>,
    pub(super) content: Option<usize>,
}

/// How a request is asked: whether moves may be written in front of its
/// statement, the local a meeting is given and does not search for, and
/// whether it is a meeting's, where what each path leaves is compared by
/// `meetings.rs` and the content asked chooses nothing.
#[derive(Clone, Copy)]
pub(super) struct Asking {
    pub(super) moves: bool,
    pub(super) given: Option<Local<Unknown>>,
    pub(super) meeting: bool,
}

/// A token type read by its former.
pub(super) struct Asked {
    pub(super) head: (usize, u32),
    pub(super) arguments: Vec<Value<Unknown>>,
    pub(super) roles: Roles,
    /// The type of each argument, as the former's binder reads it under
    /// the arguments before it: the type a comparison of it is decided at.
    pub(super) types: Vec<Value<Unknown>>,
}

/// A token in hand: the local and the fields read of it to reach it, and
/// its type.
#[derive(Clone)]
pub(crate) struct Held {
    pub(crate) local: Local<Unknown>,
    pub(crate) path: Vec<u32>,
    pub(crate) type_: Value<Unknown>,
}

/// A token a use on the path spent, with where.
pub(super) type Spent = (Held, Option<crate::names::Place>);

/// A call whose arguments are walked: which of its binders are given
/// last, the tokens asked among them with their types where they were
/// first asked, and what the search found for them, once it ran, before
/// any binder given last is asked again.
pub(crate) struct CallInWork {
    pub(super) last: Vec<bool>,
    pub(super) asked: Vec<(usize, Value<Unknown>)>,
    pub(super) found: Option<Vec<(usize, Answer)>>,
}

/// What the search found for a binder given last.
#[derive(Clone)]
pub(super) enum Answer {
    Held(Held),
    Waits,
    Built,
}

/// Walks a call, knowing which binders it leaves out: the tokens of one
/// value among them, and the binders their types read, are given last
/// (`luminus_kernel`, `Check::given_last`).
pub(crate) fn calling<'s, T>(
    check: &mut Ck<'s>,
    telescope: &luminus_kernel::Telescope,
    left_out: &[bool],
    walk: impl FnOnce(&mut Ck<'s>) -> Elab<T>,
) -> Elab<T> {
    let last = if left_out.contains(&true) {
        check.given_last(telescope, left_out)?.unwrap_or_default()
    } else {
        Vec::new()
    };
    check.run_mut().context.push(CallInWork {
        last,
        asked: Vec::new(),
        found: None,
    });
    let walked = walk(check);
    check.run_mut().context.pop::<CallInWork>();
    walked
}

/// Whether the call in work gives a binder last.
pub(crate) fn goes_last(check: &Ck<'_>, position: usize) -> bool {
    check
        .run()
        .context
        .last::<CallInWork>()
        .and_then(|call| call.last.get(position))
        .copied()
        .unwrap_or(false)
}

/// Notes a token the call in work gives last, with its type where it is
/// first asked.
pub(crate) fn asked_last(check: &mut Ck<'_>, position: usize, type_: Value<Unknown>) {
    if let Some(call) = check.run_mut().context.last_mut::<CallInWork>() {
        call.asked.push((position, type_));
    }
}

/// The tokens of the call in work given last, searched for where its
/// other arguments ended, before any binder given last is asked again:
/// the moves stand there, after what those arguments bound in front, and
/// before the binders given last are made.
pub(crate) fn search_call(check: &mut Ck<'_>, node: Node) -> Elab<()> {
    let Some(call) = check.run().context.last::<CallInWork>() else {
        return Ok(());
    };
    let asked = call.asked.clone();
    let mut found: Vec<(usize, Answer)> = Vec::with_capacity(asked.len());
    for (position, type_) in asked {
        let held = match find(check, node, type_, true)? {
            Found::Token(held) => Answer::Held(held),
            Found::Waits => Answer::Waits,
            Found::Built => Answer::Built,
            Found::Missing(_) => return Err(luminus_kernel::Wrong::Malformed.into()),
        };
        found.push((position, held));
    }
    // Several requests of the call one access answers take a half of
    // what is left each, in order, and the last the rest.
    for first in 0..found.len() {
        let Answer::Held(held) = found[first].1.clone() else {
            continue;
        };
        let sharing: Vec<usize> = (first + 1..found.len())
            .filter(|&other| {
                matches!(&found[other].1, Answer::Held(same)
                if same.local == held.local && same.path == held.path)
            })
            .collect();
        let Some(&last) = sharing.last() else {
            continue;
        };
        let mut rest = held;
        for at in std::iter::once(first).chain(sharing.iter().copied()) {
            if at == last {
                found[at].1 = Answer::Held(rest.clone());
                break;
            }
            let (half, other) = halved(check, node, rest)?;
            found[at].1 = Answer::Held(half);
            rest = other;
        }
    }
    if let Some(call) = check.run_mut().context.last_mut::<CallInWork>() {
        call.found = Some(found);
    }
    Ok(())
}

/// An access split into two halves of its part by `split_part`.
pub(super) fn halved(check: &mut Ck<'_>, node: Node, held: Held) -> Elab<(Held, Held)> {
    let Some(asked) = read(check, held.type_)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let (Some(at), Some(part)) = (asked.roles.address, asked.roles.part) else {
        return Err(several(check, node, std::iter::once(&held)));
    };
    let has = asked.arguments[part];
    let Some(half) = memory_value(check, Role::PartHalf, &[has])? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let address = value_operand(check, node, asked.arguments[at])?;
    let p = value_operand(check, node, half)?;
    let q = value_operand(check, node, half)?;
    let access = token_operand(check, node, &held)?;
    let made = moved(
        check,
        node,
        Role::SplitPart,
        vec![("at", address), ("p", p), ("q", q), ("access", access)],
        2,
    )?;
    Ok((held_local(check, made[0])?, held_local(check, made[1])?))
}

/// The token for a binder of the call in work given last, asked again:
/// the token the search found, or an unknown where it waits. None where
/// the binder is no token the call asked, which its driver then answers.
pub(crate) fn answered_last(
    check: &mut Ck<'_>,
    node: Node,
    parameter: Parameter<Unknown>,
    name: Option<String>,
) -> Elab<Option<Typed<Unknown>>> {
    let answer = check.run().context.last::<CallInWork>().and_then(|call| {
        call.found
            .as_ref()?
            .iter()
            .find(|(position, _)| *position == parameter.position)
            .cloned()
    });
    match answer {
        None => Ok(None),
        Some((_, Answer::Held(held))) => written(check, &held).map(Some),
        Some((_, Answer::Built)) => {
            crate::statements::block_value(check, node, None, Some(parameter.expected)).map(Some)
        }
        Some((_, Answer::Waits)) => {
            let later = check.later();
            Ok(Some(
                crate::expression::unknown_at(
                    check,
                    parameter.expected,
                    at_node(node),
                    Purpose::Token { name, later },
                )?
                .1,
            ))
        }
    }
}

/// What the search gives a request.
pub(super) enum Found {
    /// The token, after the moves written in front.
    Token(Held),
    /// What the request reads is not known yet: it waits.
    Waits,
    /// No token answers, and its type is a tuple type or has one
    /// constructor the module may write: it is built, each `tracked`
    /// field a request (`language/tokens.md`, Building).
    Built,
    /// No token answers: where one went, where a use on the path took it.
    Missing(Option<crate::names::Place>),
}

/// Answers a request that waited, at the end of its statement, where it
/// stands, with no move: the local found, or none where it still waits.
pub(crate) fn settled(
    check: &mut Ck<'_>,
    node: Node,
    type_: Value<Unknown>,
) -> Elab<Option<(Local<Unknown>, Vec<u32>)>> {
    match find(check, node, type_, false)? {
        Found::Token(held) => Ok(Some((held.local, held.path))),
        Found::Waits | Found::Built | Found::Missing(_) => Ok(None),
    }
}

/// The token that answers a request where paths meet, with the moves it
/// takes written in front: none where no token answers, and nothing is
/// built (`meetings.rs`).
pub(crate) fn answer(
    check: &mut Ck<'_>,
    node: Node,
    type_: Value<Unknown>,
    given: Option<luminus_kernel::Local<Unknown>>,
) -> Elab<Option<Held>> {
    let Some(asked) = read(check, type_)? else {
        return Ok(None);
    };
    let found = match asked.roles.address {
        Some(at) => by_address(
            check,
            node,
            &asked,
            at,
            Asking {
                moves: true,
                given,
                meeting: true,
            },
        )?,
        None => {
            let (mut live, spent) = candidates(check, asked.head)?;
            live.retain(|held| Some(held.local) != given);
            by_arguments(check, node, &asked, live, &spent, true)?
        }
    };
    Ok(match found {
        Found::Token(held) => Some(held),
        Found::Waits | Found::Built | Found::Missing(_) => None,
    })
}

/// The former at the head of a token type, as the search reads it.
pub(crate) fn former_of(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<(usize, u32)>> {
    Ok(read(check, type_)?.map(|asked| asked.head))
}

/// The search: the token that answers a request, with the moves it takes
/// written in front where `moves` allows them.
pub(super) fn find(
    check: &mut Ck<'_>,
    node: Node,
    type_: Value<Unknown>,
    moves: bool,
) -> Elab<Found> {
    let Some(asked) = read(check, type_)? else {
        if moves && buildable(check, type_)? {
            return Ok(Found::Built);
        }
        return Ok(Found::Waits);
    };
    let answer = |check: &mut Ck<'_>| match asked.roles.address {
        Some(at) => by_address(
            check,
            node,
            &asked,
            at,
            Asking {
                moves,
                given: None,
                meeting: false,
            },
        ),
        None => {
            let (live, spent) = candidates(check, asked.head)?;
            by_arguments(check, node, &asked, live, &spent, moves)
        }
    };
    let mut found = answer(check)?;
    // A token in the content of an access in scope is reached by cutting
    // the access (`language/tokens.md`, Opening), one cut at a time.
    while moves && matches!(found, Found::Missing(_)) && opened_content(check, node, asked.head)? {
        found = answer(check)?;
    }
    // So is a token in a field of a `tracked` value whose type leaves one
    // constructor, by taking the value apart.
    while moves && matches!(found, Found::Missing(_)) && opened_alone(check, node, asked.head)? {
        found = answer(check)?;
    }
    match found {
        // None answers: a value the module may build is built.
        Found::Missing(_) if moves && buildable(check, type_)? => Ok(Found::Built),
        Found::Missing(went) => {
            let (live, _) = candidates(check, asked.head)?;
            let request = crate::printer::printed(check, type_);
            let read: Vec<Named> = live
                .iter()
                .map(|held| {
                    let type_ = crate::printer::printed(check, held.type_);
                    // A token a move made has no name: its type names it.
                    match named(check, held) {
                        unnamed if unnamed == "`_`" => Named::Text(format!("`{type_}`")),
                        name => Named::Text(format!("{name}: `{type_}`")),
                    }
                })
                .collect();
            Err(missing(check, node, Some((request, read)), went))
        }
        found => Ok(found),
    }
}

/// Cuts an access in scope whose content holds, in a field, a token of
/// the former `head`: whether one was cut.
pub(super) fn opened_content(check: &mut Ck<'_>, node: Node, head: (usize, u32)) -> Elab<bool> {
    let Some((block, member)) = check.run_mut().role(Role::Access) else {
        return Ok(false);
    };
    let access_head = (
        crate::constructors::address(Some(block)).unwrap_or(0),
        member.index() as u32,
    );
    let (live, _) = candidates(check, access_head)?;
    for held in live {
        let Some([of, _, content, part]) = check.access_parts(held.type_)? else {
            continue;
        };
        if !matches!(check.content_value(content)?, Some(Some(_))) {
            continue;
        }
        let whole = check.is_whole(held.type_, part)?;
        let Ok(pieces) = check.cut_pieces(of, content, whole) else {
            continue;
        };
        let mut holds = false;
        for piece in pieces {
            if let luminus_kernel::Piece::Token { type_, .. } = piece
                && crate::unify::head_of(check, type_)? == Some(head)
            {
                holds = true;
            }
        }
        if holds {
            crate::pieces::cut(check, node, &held)?;
            return Ok(true);
        }
    }
    Ok(false)
}

/// Takes apart, in front, the innermost `tracked` value in scope whose
/// type has several constructors and leaves one by its indices, visible
/// here, a field of which has a token of the former `head`
/// (`language/tokens.md`, Opening): whether one was. A value of one
/// constructor needs none, since its fields are read through it. O(the
/// tokens live in scope, and the fields of the constructor of each).
pub(super) fn opened_alone(check: &mut Ck<'_>, node: Node, head: (usize, u32)) -> Elab<bool> {
    for (_, local) in crate::unify::live_tokens(check)?.into_iter().rev() {
        let weak = check.weak_head(check.local_type(local))?;
        if crate::expression::field_signs(check, weak)?.is_some()
            || crate::unify::private_constructor(check, weak)?
        {
            continue;
        }
        let Some(constructor) = crate::statements::alone(check, weak)? else {
            continue;
        };
        let Some(mut telescope) = check.fields_at(weak, constructor)? else {
            continue;
        };
        let mut holds = false;
        while !holds && telescope.given() < telescope.count() {
            let field = check.parameter(&telescope)?;
            holds = crate::unify::head_of(check, field)? == Some(head);
            check.bind(&mut telescope)?;
        }
        if holds && crate::front::taken_apart(check, node, local, constructor)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a value of a type is built where no token answers: a tuple
/// type, or a `type` that its indices leave one constructor of that can
/// be built (`Check::alone`), which the module may write.
pub(super) fn buildable(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    match check.shape(weak)? {
        (Shape::TupleType, _) => Ok(true),
        (Shape::Rigid(..), _) => Ok(crate::statements::alone(check, weak)?.is_some()
            && !crate::unify::private_constructor(check, weak)?),
        _ => Ok(false),
    }
}
