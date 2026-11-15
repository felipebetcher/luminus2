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

/// The arguments of a token type the search reads by their type.
#[derive(Clone, Copy, Default)]
struct Roles {
    address: Option<usize>,
    part: Option<usize>,
    content: Option<usize>,
}

/// A token type read by its former.
struct Asked {
    head: (usize, u32),
    arguments: Vec<Value<Unknown>>,
    roles: Roles,
    /// The type of the address, `Pointer(T)`, where there is one.
    address_type: Option<Value<Unknown>>,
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
type Spent = (Held, Option<crate::names::Place>);

/// A call whose arguments are walked: which of its binders are given
/// last, the tokens asked among them with their types where they were
/// first asked, and what the search found for them, once it ran, before
/// any binder given last is asked again.
pub(crate) struct CallInWork {
    last: Vec<bool>,
    asked: Vec<(usize, Value<Unknown>)>,
    found: Option<Vec<(usize, Answer)>>,
}

/// What the search found for a binder given last.
#[derive(Clone)]
enum Answer {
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
fn halved(check: &mut Ck<'_>, node: Node, held: Held) -> Elab<(Held, Held)> {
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
enum Found {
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
        Some(at) => by_address(check, node, &asked, at, (true, given))?,
        None => {
            let (mut live, spent) = candidates(check, asked.head)?;
            live.retain(|held| Some(held.local) != given);
            by_arguments(check, node, &asked, live, &spent)?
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
fn find(check: &mut Ck<'_>, node: Node, type_: Value<Unknown>, moves: bool) -> Elab<Found> {
    let Some(asked) = read(check, type_)? else {
        if moves && buildable(check, type_)? {
            return Ok(Found::Built);
        }
        return Ok(Found::Waits);
    };
    let answer = |check: &mut Ck<'_>| match asked.roles.address {
        Some(at) => by_address(check, node, &asked, at, (moves, None)),
        None => {
            let (live, spent) = candidates(check, asked.head)?;
            by_arguments(check, node, &asked, live, &spent)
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
fn opened_content(check: &mut Ck<'_>, node: Node, head: (usize, u32)) -> Elab<bool> {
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
fn opened_alone(check: &mut Ck<'_>, node: Node, head: (usize, u32)) -> Elab<bool> {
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
fn buildable(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    match check.shape(weak)? {
        (Shape::TupleType, _) => Ok(true),
        (Shape::Rigid(..), _) => Ok(crate::statements::alone(check, weak)?.is_some()
            && !crate::unify::private_constructor(check, weak)?),
        _ => Ok(false),
    }
}

/// The former of a token type and its arguments, with the role of each
/// the search reads; none where the type is not known yet to be one.
fn read(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<Asked>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, arguments), forced) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some(head) = crate::unify::head_of(check, forced)? else {
        return Ok(None);
    };
    let mut values = Vec::new();
    if let Some(arguments) = arguments {
        for position in 0..arguments.count() {
            values.push(check.argument_at(arguments, position)?);
        }
    }
    let (mut roles, mut address_type) = (Roles::default(), None);
    if values.is_empty() {
        return Ok(Some(Asked {
            head,
            arguments: values,
            roles,
            address_type,
        }));
    }
    let Some(declared) = check.head_type(forced)? else {
        return Ok(None);
    };
    let mut telescope = check.telescope(declared)?;
    for (position, &value) in values.iter().enumerate() {
        if telescope.given() >= telescope.count() {
            break;
        }
        let binder = check.parameter(&telescope)?;
        if roles.address.is_none() && former_is(check, binder, Role::Pointer)? {
            roles.address = Some(position);
            address_type = Some(binder);
        } else if roles.part.is_none() && former_is(check, binder, Role::Part)? {
            roles.part = Some(position);
        } else if roles.content.is_none() && former_is(check, binder, Role::Content)? {
            roles.content = Some(position);
        }
        check.give(&mut telescope, value)?;
    }
    Ok(Some(Asked {
        head,
        arguments: values,
        roles,
        address_type,
    }))
}

/// Whether an argument of a request is open: an unknown, or a binder of
/// its call given last, which the token found fixes.
fn is_open(check: &mut Ck<'_>, value: Value<Unknown>) -> Elab<bool> {
    let forced = check.force(value)?;
    Ok(check.stands_for_last(forced) || check.holds_unknown(value)?)
}

/// Whether a type is an application of the former of the library `name`.
fn former_is(check: &mut Ck<'_>, type_: Value<Unknown>, name: Role) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(of, _), _) = check.shape(weak)? else {
        return Ok(false);
    };
    let Some((block, member)) = check.run_mut().role(name) else {
        return Ok(false);
    };
    Ok(of.member == member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block)))
}

/// The address of a token type, where its former has one.
pub(crate) fn address_of(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    let Some(asked) = read(check, type_)? else {
        return Ok(None);
    };
    Ok(asked.roles.address.map(|at| asked.arguments[at]))
}

/// The tokens of a former in scope, innermost first: those no use on the
/// path to here spent, and those spent with where.
fn candidates(check: &mut Ck<'_>, head: (usize, u32)) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let tokens = crate::unify::tokens_here(check, head)?;
    sorted(check, tokens)
}

/// The tokens of a former in scope at the roots of the class of an
/// address (`addresses.rs`), innermost first by root: those no use on the
/// path to here spent, and those spent with where.
fn at_class(
    check: &mut Ck<'_>,
    head: (usize, u32),
    address: Value<Unknown>,
) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let roots = match crate::addresses::key(check, head, Some(address))? {
        crate::addresses::Root::Local(root) => crate::addresses::class(check, root)?
            .into_iter()
            .map(crate::addresses::Root::Local)
            .collect(),
        other => vec![other],
    };
    let mut tokens = Vec::new();
    for root in roots {
        tokens.extend(
            crate::unify::tokens_at(check, root)?
                .into_iter()
                .filter(|token| token.head == head),
        );
    }
    sorted(check, tokens)
}

/// Tokens of the scope sorted into those no use on the path to here
/// spent, and those spent with where.
fn sorted(check: &mut Ck<'_>, tokens: Vec<crate::unify::Token>) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let (mut live, mut spent) = (Vec::new(), Vec::new());
    let mut by_path = Vec::new();
    for token in tokens {
        // A local a join point, a label or a loop is handed stands for the
        // one outside, which its body reads no more.
        let origin = check.run().origin_of(token.local);
        let innermost = check
            .run()
            .standing_for(origin)
            .is_none_or(|(_, standing)| standing == token.local);
        if !innermost {
            continue;
        }
        // A field of a record a statement opened is the name the
        // statement gave it, used by that name or by the path.
        if let Some(field) = crate::unify::named_field(check, token.local, &token.path)? {
            if let Some(place) = check.spent_through_field(token.local, &token.path) {
                by_path.push((field, place));
            }
            continue;
        }
        // A record opened into names that its value does not name is
        // read through those names.
        if !token.path.is_empty() && check.opened_into_names(token.local) {
            continue;
        }
        let held = Held {
            local: token.local,
            path: token.path,
            type_: token.type_,
        };
        match crate::unify::spent_whole(check, held.local, &held.path, held.type_)? {
            Some(place) => spent.push((held, place)),
            None => live.push(held),
        }
    }
    // A name whose field a use by the path spent is spent there.
    for (field, place) in by_path {
        if let Some(at) = live
            .iter()
            .position(|held| held.local == field && held.path.is_empty())
        {
            spent.push((live.remove(at), place));
        }
    }
    Ok((live, spent))
}

/// Two addresses compared.
enum Same {
    /// One converts with the other.
    Converts,
    /// Decided equality proves them the same: the proof.
    Proved(Value<Unknown>),
    Apart,
    /// Neither is proved: what the arithmetic found.
    Doubt(String),
    /// This budget stopped the decision.
    Stopped(Budget),
}

/// The answer of a former with an address.
fn by_address(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    at: usize,
    (moves, given): (bool, Option<luminus_kernel::Local<Unknown>>),
) -> Elab<Found> {
    let address = asked.arguments[at];
    if is_open(check, address)? {
        return Ok(Found::Waits);
    }
    // The tokens of the class of the address first; where none of them
    // answers, every other token of the former, which only decided
    // equality can prove the same.
    let (mut live, mut spent) = at_class(check, asked.head, address)?;
    live.retain(|held| Some(held.local) != given);
    let mut same = Vec::new();
    let mut below = Vec::new();
    let mut doubt = None;
    let mut compared = Vec::with_capacity(live.len());
    for held in live {
        compared.push((held.local, held.path.clone()));
        compare(
            check,
            node,
            asked,
            (at, address),
            held,
            true,
            (&mut same, &mut below),
            &mut doubt,
        )?;
    }
    // A token above the address asked is cut down to it, one step at a
    // time; pieces below it are mended where their shell is at it.
    if same.is_empty() && moves {
        if let Some((held, steps)) = below.pop() {
            same.push((cut_down(check, node, held, &steps)?, None, true));
        } else if let content = asked_content(check, asked)?
            && let target = crate::addresses::read(check, address)?
            && let Some(mended) = mended_at(check, node, content, &target)?
        {
            same.push((mended, None, true));
        }
    }
    if same.is_empty() {
        let (live, others) = candidates(check, asked.head)?;
        for held in live.into_iter().filter(|held| Some(held.local) != given) {
            if compared.contains(&(held.local, held.path.clone())) {
                continue;
            }
            compare(
                check,
                node,
                asked,
                (at, address),
                held,
                false,
                (&mut same, &mut below),
                &mut doubt,
            )?;
        }
        spent.extend(others);
    }
    if same.is_empty() {
        if let Some(why) = doubt {
            let message = if why.is_empty() {
                Message::new(
                    "a token in scope is at an address neither proved the same as the one asked nor apart from it",
                )
            } else {
                Message::new(
                    "a token in scope is at an address neither proved the same as the one asked nor apart from it: {why}",
                )
                .with("why", Named::Text(why))
            };
            return Err(check.run_mut().error(
                Code::AddressesNeitherSameNorApart,
                at_node(node),
                message,
            ));
        }
        // A request that takes a part it leaves open reads only: a
        // `Frozen` at the address answers it, thawed.
        if moves
            && let Some(part) = asked.roles.part
            && is_open(check, asked.arguments[part])?
            && let Some(thawed) = thawed(check, node, asked, at, address)?
        {
            return Ok(Found::Token(thawed));
        }
        let went = spent.into_iter().find_map(|(held, place)| {
            let theirs = argument_of(check, held.type_, at).ok()?;
            check
                .converts_as_it_stands(theirs, address)
                .ok()?
                .then_some(place)
                .flatten()
        });
        return Ok(Found::Missing(went));
    }
    // Where some address converts, or is linked to the one asked, those
    // answer: an address proved the same otherwise, by a contradiction in
    // scope, names no piece of it.
    if same.iter().any(|(_, _, kept)| *kept) {
        same.retain(|(_, _, kept)| *kept);
    }
    if same.len() > 1 && asked.roles.part.is_none() {
        return Err(several(check, node, same.iter().map(|(held, _, _)| held)));
    }
    if !moves && (same.len() > 1 || same[0].1.is_some()) {
        return Err(no_room(check, node));
    }
    // Each piece at the address asked, then joined into one.
    let mut pieces = Vec::with_capacity(same.len());
    for (held, proof, _) in same {
        pieces.push(match proof {
            None => held,
            Some(_) => cast_to(check, node, held, at, address)?,
        });
    }
    let mut pieces = pieces.into_iter();
    let mut held = pieces.next().ok_or(luminus_kernel::Wrong::Malformed)?;
    for other in pieces {
        held = joined(check, node, address, held, other)?;
    }
    if let Some(part) = asked.roles.part {
        held = part_taken(check, node, asked, address, held, part, moves)?;
    }
    if let Some(content) = asked.roles.content {
        held = content_taken(check, node, asked, address, held, content, moves)?;
    }
    Ok(Found::Token(held))
}

/// A token proved at the address asked: the proof where its address does
/// not convert, and whether it answers where some address converts.
type AtAddress = (Held, Option<Value<Unknown>>, bool);

/// A token above the address asked, with the steps down to it.
type Above = (Held, Vec<crate::addresses::Step>);

/// A token compared with the address asked: kept among those proved the
/// same, with the proof where its address does not convert and whether it
/// answers where some address converts, which one of the class of the
/// address does (`linked`); or its doubt kept where it is neither the
/// same nor apart.
#[allow(clippy::too_many_arguments)]
fn compare(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    (at, address): (usize, Value<Unknown>),
    held: Held,
    linked: bool,
    (same, below): (&mut Vec<AtAddress>, &mut Vec<Above>),
    doubt: &mut Option<String>,
) -> Elab<()> {
    use crate::addresses::Relation;
    let theirs = argument_of(check, held.type_, at)?;
    let asked_address = crate::addresses::read(check, address)?;
    let held_address = crate::addresses::read(check, theirs)?;
    match crate::addresses::relation(check, &asked_address, &held_address)? {
        Relation::Same => {
            same.push((held, None, true));
            return Ok(());
        }
        Relation::Below(steps) => {
            below.push((held, steps));
            return Ok(());
        }
        Relation::Above | Relation::Apart => return Ok(()),
        Relation::Other if !asked_address.steps.is_empty() || !held_address.steps.is_empty() => {
            doubt.get_or_insert_with(String::new);
            return Ok(());
        }
        Relation::Other => {}
    }
    match same_address(check, node, asked, theirs, address)? {
        Same::Converts => same.push((held, None, true)),
        Same::Proved(proof) => same.push((held, Some(proof), linked)),
        Same::Apart => {}
        Same::Doubt(why) => {
            doubt.get_or_insert(why);
        }
        Same::Stopped(spent) => return Err(budget(check, node, spent)),
    }
    Ok(())
}

/// A token cut down to the address a request asks, one step at a time:
/// at each, the piece at the cell of the field of the step.
fn cut_down(
    check: &mut Ck<'_>,
    node: Node,
    held: Held,
    steps: &[crate::addresses::Step],
) -> Elab<Held> {
    let mut held = held;
    for &step in steps {
        let crate::addresses::Step::Field(asked) = step;
        let pieces = crate::pieces::cut(check, node, &held)?;
        let Some(piece) = pieces
            .into_iter()
            .find_map(|(piece, piece_held)| match piece {
                luminus_kernel::Piece::Cell { field, .. } if field == asked => Some(piece_held),
                _ => None,
            })
        else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        held = piece;
    }
    Ok(held)
}

/// The head of the `Shell` of the module of memory.
fn shell_head(check: &mut Ck<'_>) -> Option<(usize, u32)> {
    let (block, member) = check.run_mut().role(Role::Shell)?;
    Some((
        crate::constructors::address(Some(block)).unwrap_or(0),
        member.index() as u32,
    ))
}

/// The access at an address mended from the pieces of its cut, where its
/// shell is in scope: each piece is found at its own address, itself
/// mended where its own shell is there, and the content is the one asked,
/// the shell's where each piece holds what the shell's content has, or
/// the record of what the pieces hold (`language/memory.md`, The mend).
/// None where no shell is at the address.
fn mended_at(
    check: &mut Ck<'_>,
    node: Node,
    asked: Option<Value<Unknown>>,
    target: &crate::addresses::Address,
) -> Elab<Option<Held>> {
    let Some(head) = shell_head(check) else {
        return Ok(None);
    };
    let (live, _) = at_class(check, head, target.root)?;
    let mut shell = None;
    for held in live {
        let Some([_, at, ..]) = check.shell_parts(held.type_)? else {
            continue;
        };
        if crate::addresses::is_at(check, at, target)? {
            shell = Some(held);
            break;
        }
    }
    let Some(shell) = shell else {
        return Ok(None);
    };
    let Some([of, at, held_content, part, taken, _]) = check.shell_parts(shell.type_)? else {
        return Ok(None);
    };
    let access_type = memory_value(check, Role::Access, &[of, at, held_content, part])?
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    let whole = check.is_whole(access_type, part)?;
    // The pieces of the cut of what the shell holds, each found.
    let old = check.cut_pieces(of, held_content, whole)?;
    let named = named_tokens(check, taken)?;
    let mut found = Vec::with_capacity(old.len());
    let mut named = named.into_iter();
    let mut changed = Vec::new();
    let mut same_content = true;
    // Whether a cell that held a value of the shell's content is empty
    // now: no record of the fields as they are is then whole.
    let mut emptied_since = false;
    for piece in &old {
        match *piece {
            luminus_kernel::Piece::Cell { field, value, cell } => {
                let mut below = target.clone();
                below.steps.push(crate::addresses::Step::Field(field));
                let Some(held) = piece_at(check, node, &below)? else {
                    return Err(missing(check, node, None, None));
                };
                let Some([_, _, content, _]) = check.access_parts(held.type_)? else {
                    return Err(luminus_kernel::Wrong::Malformed.into());
                };
                let now = check.content_value(content)?;
                match (now, value) {
                    (Some(None), None) => {}
                    (Some(Some(now)), Some(was)) if check.converts_as_it_stands(now, was)? => {}
                    (Some(Some(now)), _) => {
                        same_content = false;
                        // A cell of a some-type holds the field packed
                        // with what it mentions: the record takes its
                        // value.
                        let now = match cell {
                            luminus_kernel::FieldCell::Mentions => {
                                let count = check.cell_binder_types(of, field, &[])?.len();
                                check.field_of(now, count as u32 - 1)?
                            }
                            _ => now,
                        };
                        changed.push((field, now));
                    }
                    (Some(None), Some(_)) => {
                        same_content = false;
                        emptied_since = true;
                    }
                    _ => same_content = false,
                }
                found.push(held);
            }
            luminus_kernel::Piece::Token {
                type_,
                single,
                scaled,
                ..
            } => {
                let type_ = crate::pieces::token_type(check, type_, scaled, part)?;
                let token = if single {
                    token_of_type(check, type_)?
                } else {
                    named.next().flatten()
                };
                let Some(token) = token else {
                    return Err(missing(check, node, None, None));
                };
                found.push(token);
            }
        }
    }
    // The content: the one asked, or the shell's where nothing changed,
    // or the record of what the pieces hold.
    let content = match asked {
        Some(content) => content,
        None if same_content => held_content,
        _ => {
            let before = check.content_value(held_content)?.flatten();
            let record = match emptied_since {
                true => None,
                false => crate::pieces::record_of(check, node, of, before, &changed)?,
            };
            let Some(record) = record else {
                return Err(check.run_mut().error(
                    Code::ReadOfCellNotFull,
                    at_node(node),
                    Message::new(
                        "a record is asked whole, and a field of it in the program holds no value",
                    ),
                ));
            };
            crate::pieces::content(check, of, Some(record))?
        }
    };
    if !check.converts_as_it_stands(content, held_content)? && !whole {
        return Err(check.run_mut().error(
            Code::AccessNotWhole,
            at_node(node),
            Message::new("a record held below part 1 is not changed: its mend asks part 1"),
        ));
    }
    // A piece asked empty that holds a value of class `free` is
    // forgotten first.
    let new = check.cut_pieces(of, content, whole)?;
    let mut pieces = Vec::with_capacity(found.len());
    for (piece, held) in new.into_iter().zip(found) {
        let held = match piece {
            luminus_kernel::Piece::Cell { value: None, .. } => emptied(check, node, held)?,
            _ => held,
        };
        pieces.push(held);
    }
    Ok(Some(crate::pieces::mend(
        check, node, &shell, content, pieces,
    )?))
}

/// An access emptied where it holds a value: forgotten where the value is
/// of class `free`, and LUS4006 where it is used once.
fn emptied(check: &mut Ck<'_>, node: Node, held: Held) -> Elab<Held> {
    let Some([of, at, content, _]) = check.access_parts(held.type_)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    if matches!(check.content_value(content)?, Some(None)) {
        return Ok(held);
    }
    let class = check.class_of(of)?;
    if class.in_program != luminus_kernel::Answer::Yes
        || class.used_once != luminus_kernel::Answer::No
    {
        return Err(check.run_mut().error(
            Code::CellCannotDie,
            at_node(node),
            Message::new(
                "an empty cell is asked, and the cell holds a value used once: move it out first",
            ),
        ));
    }
    let at = value_operand(check, node, at)?;
    let access = token_operand(check, node, &held)?;
    let made = moved(
        check,
        node,
        Role::Forget,
        vec![("at", at), ("access", access)],
        1,
    )?;
    held_local(check, made[0])
}

/// The token at an address, as it stands: an access there, or one mended
/// from its pieces where its shell is there.
fn piece_at(
    check: &mut Ck<'_>,
    node: Node,
    target: &crate::addresses::Address,
) -> Elab<Option<Held>> {
    let Some((block, member)) = check.run_mut().role(Role::Access) else {
        return Ok(None);
    };
    let head = (
        crate::constructors::address(Some(block)).unwrap_or(0),
        member.index() as u32,
    );
    let (live, _) = at_class(check, head, target.root)?;
    for held in live {
        let Some([_, at, ..]) = check.access_parts(held.type_)? else {
            continue;
        };
        if crate::addresses::is_at(check, at, target)? {
            return Ok(Some(held));
        }
    }
    mended_at(check, node, None, target)
}

/// The content a request fixes, where it fixes one.
fn asked_content(check: &mut Ck<'_>, asked: &Asked) -> Elab<Option<Value<Unknown>>> {
    match asked.roles.content {
        Some(position) if !is_open(check, asked.arguments[position])? => {
            Ok(Some(asked.arguments[position]))
        }
        _ => Ok(None),
    }
}

/// The tokens a shell names in `taken`, in order, each a local no use on
/// the path to here spent, where it is one.
fn named_tokens(check: &mut Ck<'_>, taken: Value<Unknown>) -> Elab<Vec<Option<Held>>> {
    let Some(named) = check.named_pieces(taken)? else {
        return Ok(Vec::new());
    };
    let mut tokens = Vec::with_capacity(named.len());
    for (_, token) in named {
        tokens.push(match check.read_through(token)? {
            Value::Local(local) if check.spent(local, &[]).is_none() => {
                Some(held_local(check, local)?)
            }
            _ => None,
        });
    }
    Ok(tokens)
}

/// A token in scope of a type all of whose values are one.
fn token_of_type(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<Held>> {
    let Some(head) = crate::unify::head_of(check, type_)? else {
        return Ok(None);
    };
    let (live, _) = candidates(check, head)?;
    for held in live {
        if check.converts_as_it_stands(held.type_, type_)? {
            return Ok(Some(held));
        }
    }
    Ok(None)
}

/// The answer of a former with no address: the one candidate each
/// argument of whose type the request fixes is the same, by conversion;
/// the open ones the token fixes.
fn by_arguments(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    live: Vec<Held>,
    spent: &[Spent],
) -> Elab<Found> {
    let mut fixed = Vec::with_capacity(asked.arguments.len());
    for &argument in &asked.arguments {
        fixed.push(!is_open(check, argument)?);
    }
    let mut fitting = Vec::new();
    'candidates: for held in live {
        for (position, &argument) in asked.arguments.iter().enumerate() {
            if !fixed[position] {
                continue;
            }
            let theirs = argument_of(check, held.type_, position)?;
            if !check.converts_as_it_stands(theirs, argument)? {
                continue 'candidates;
            }
        }
        fitting.push(held);
    }
    match fitting.len() {
        0 => Ok(Found::Missing(spent.first().and_then(|(_, place)| *place))),
        1 => Ok(Found::Token(fitting.swap_remove(0))),
        _ => Err(several(check, node, fitting.iter())),
    }
}

/// An argument of a token type, by its position.
fn argument_of(check: &mut Ck<'_>, type_: Value<Unknown>, position: usize) -> Elab<Value<Unknown>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok(check.argument_at(arguments, position)?)
}

/// Compares the address of a candidate with the one asked: by conversion,
/// then by decided equality, which proves them the same or apart.
fn same_address(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    theirs: Value<Unknown>,
    address: Value<Unknown>,
) -> Elab<Same> {
    if check.converts_as_it_stands(theirs, address)? {
        return Ok(Same::Converts);
    }
    let Some(of) = asked.address_type else {
        return Ok(Same::Apart);
    };
    // What the decision logs stands nowhere: only its answer is read.
    check
        .apart(|check| decided_address(check, node, of, theirs, address))
        .0
}

/// Two addresses that do not convert, compared by decided equality.
fn decided_address(
    check: &mut Ck<'_>,
    node: Node,
    of: Value<Unknown>,
    theirs: Value<Unknown>,
    address: Value<Unknown>,
) -> Elab<Same> {
    let goal = crate::expression::equal_of_role(check, node, [of, theirs, address])?;
    let why = match prove(check, node, goal)? {
        Proved::Yes(proof) => return Ok(Same::Proved(proof)),
        Proved::Stopped(budget) => return Ok(Same::Stopped(budget)),
        Proved::No(why) => why,
    };
    let Some(apart) = crate::contents::library_value(check, Role::Not, &[goal])? else {
        return Ok(Same::Doubt(why));
    };
    Ok(match prove(check, node, apart)? {
        Proved::Yes(_) => Same::Apart,
        Proved::Stopped(budget) => Same::Stopped(budget),
        Proved::No(_) => Same::Doubt(why),
    })
}

/// A goal decided where the search stands.
pub(crate) enum Proved {
    Yes(Value<Unknown>),
    No(String),
    Stopped(Budget),
}

/// Decides a goal quietly, from the hypotheses where the search stands:
/// its proof, or what was found against it.
pub(crate) fn prove(check: &mut Ck<'_>, node: Node, goal: Value<Unknown>) -> Elab<Proved> {
    let trial = crate::elaboration::attempt(check);
    let made = (|| {
        let typed = check.written_typed(goal)?;
        let expected = check.as_expected(&typed)?;
        let (unknown, hole) =
            crate::expression::unknown_at(check, expected, at_node(node), Purpose::Made)?;
        let decided = crate::unify::in_own_scope(check, unknown, |check, own| {
            crate::decided::decided(
                check,
                own,
                goal,
                at_node(node),
                crate::decided::Asked::Quietly,
            )
        })?;
        Ok::<_, Stop>((decided, hole))
    })();
    match made {
        Ok((crate::decided::Decided::Filled, hole)) => {
            crate::elaboration::keep(check, trial);
            Ok(Proved::Yes(check.value(&hole)?))
        }
        Ok((crate::decided::Decided::Fails(why), _)) => {
            crate::elaboration::give_up(check, trial);
            Ok(Proved::No(why))
        }
        Ok((crate::decided::Decided::Stopped(budget), _)) => {
            crate::elaboration::give_up(check, trial);
            Ok(Proved::Stopped(budget))
        }
        Ok((crate::decided::Decided::NotAGoal, _)) | Err(Stop::Refusal(_)) => {
            crate::elaboration::give_up(check, trial);
            Ok(Proved::No(String::new()))
        }
        Err(stop) => {
            crate::elaboration::give_up(check, trial);
            Err(stop)
        }
    }
}

/// A piece cast to the address asked, along the proof that the two are
/// the same, bound in front with no name.
fn cast_to(
    check: &mut Ck<'_>,
    node: Node,
    held: Held,
    at: usize,
    address: Value<Unknown>,
) -> Elab<Held> {
    let expected = check.replaced(held.type_, &[at as u32], address)?;
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    // The cast is a statement in front of the one in work, and the token
    // is used there, as a move uses it.
    let token = token_walked(check, &held)?;
    let made = check.in_front(statement, token, |check, token| {
        let began = check.began();
        let part = token.part();
        let cast = match crate::casts::cast_where_equal(check, node, part, expected)? {
            Ok(cast) => cast,
            Err(_) => return Err(luminus_kernel::Wrong::Malformed.into()),
        };
        crate::front::opened(check, node, &began, cast, 1)
    })?;
    match made.as_deref() {
        Some(&[local]) => held_local(check, local),
        _ => Err(no_room(check, node)),
    }
}

/// The access a `Frozen` in scope at the address, or above it, gives by
/// `thaw`, of a part it leaves open, cut down to the address asked
/// (`cut_down`), so that a `Frozen` of a record answers a read of a
/// field; the address of the `Frozen` is kept to be frozen again after
/// the statement (`refrozen`). None where no `Frozen` is at the address
/// or above it.
fn thawed(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    at: usize,
    address: Value<Unknown>,
) -> Elab<Option<Held>> {
    let Some((block, member)) = check.run_mut().role(Role::Frozen) else {
        return Ok(None);
    };
    let head = (
        crate::constructors::address(Some(block)).unwrap_or(0),
        member.index() as u32,
    );
    let mut facts = crate::unify::facts_here(check, head)?;
    let asked_address = crate::addresses::read(check, address)?;
    // An address in read-only static data has its `Frozen` wherever it
    // is made (`language/values.md`, The address of a constant).
    for (address_of, frozen_of) in [
        (Role::TextAddress, Role::TextFrozen),
        (Role::ConstantAddress, Role::ConstantFrozen),
    ] {
        if let Some(arguments) = memory_call(check, asked_address.root, address_of)?
            && let Some(fact) = memory_value(check, frozen_of, &arguments)?
        {
            let type_ = check
                .type_of_waiting(fact)?
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            facts.push((fact, type_));
        }
    }
    for (fact, type_) in facts {
        let Some(frozen) = read(check, type_)? else {
            continue;
        };
        let (Some(position), Some(content)) = (frozen.roles.address, frozen.roles.content) else {
            continue;
        };
        let theirs = frozen.arguments[position];
        let held_address = crate::addresses::read(check, theirs)?;
        use crate::addresses::Relation;
        let steps = match crate::addresses::relation(check, &asked_address, &held_address)? {
            Relation::Same => Vec::new(),
            Relation::Below(steps) => steps,
            Relation::Other if asked_address.steps.is_empty() && held_address.steps.is_empty() => {
                match same_address(check, node, asked, theirs, address)? {
                    Same::Converts => Vec::new(),
                    Same::Stopped(spent) => return Err(budget(check, node, spent)),
                    _ => continue,
                }
            }
            Relation::Above | Relation::Apart | Relation::Other => continue,
        };
        // The cell type is the `Frozen`'s own, which is the record's
        // where it is at an address above the one asked.
        let Some(of) = pointed(check, &frozen)? else {
            return Ok(None);
        };
        let content = frozen.arguments[content];
        let operands = vec![
            ("T", value_operand(check, node, of)?),
            ("at", value_operand(check, node, theirs)?),
            ("content", value_operand(check, node, content)?),
            ("frozen", value_operand(check, node, fact)?),
        ];
        let made = moved(check, node, Role::Thaw, operands, 2)?;
        let _ = at;
        check.run_mut().logs.thawed.push((theirs, node));
        let held = held_local(check, made[1])?;
        return Ok(Some(cut_down(check, node, held, &steps)?));
    }
    Ok(None)
}

/// Freezes again, after the statement that thawed them, the accesses a
/// `Frozen` gave since `since`: each `freeze` at its address, a statement
/// whose access the search finds, given back by the call that read it.
pub(crate) fn refrozen<'s>(check: &mut Ck<'s>, since: usize) -> Elab<()> {
    let thawed = check.run_mut().logs.thawed.split_off(since);
    for (address, node) in thawed {
        let mut walk = move |check: &mut Ck<'s>| frozen_again(check, node, address);
        let since = crate::unify::Since::begin(check);
        crate::statements::bind_walked(check, node, &mut walk)?;
        crate::unify::settle_statement(check, since)?;
    }
    Ok(())
}

/// Freezes again, in front of the statement in work, the accesses a
/// `Frozen` gave since `since` to a read, which gave them back: so a read
/// through a `Frozen` is whole wherever it stands, at the end of a path
/// as well as in a statement.
pub(crate) fn refrozen_in_front(check: &mut Ck<'_>, since: usize) -> Elab<()> {
    let thawed = check.run_mut().logs.thawed.split_off(since);
    for (address, node) in thawed {
        let began = check.began();
        let call = frozen_again(check, node, address)?;
        if crate::front::bound_local(check, node, &began, call)?.is_none() {
            return Err(luminus_kernel::Wrong::Malformed.into());
        }
    }
    Ok(())
}

/// The call `freeze(at = address)`, its access found by the search.
fn frozen_again(check: &mut Ck<'_>, node: Node, address: Value<Unknown>) -> Elab<Typed<Unknown>> {
    let freeze = crate::cells::role(check, node, Role::Freeze)?.clone_walked(check)?;
    let at = value_operand(check, node, address)?;
    crate::expression::call_written(check, node, freeze, vec![(Some("at"), at)])
}

/// Two pieces at one address joined into one by `join_part`.
fn joined(
    check: &mut Ck<'_>,
    node: Node,
    address: Value<Unknown>,
    left: Held,
    right: Held,
) -> Elab<Held> {
    let at = value_operand(check, node, address)?;
    let left = token_operand(check, node, &left)?;
    let right = token_operand(check, node, &right)?;
    let made = moved(
        check,
        node,
        Role::JoinPart,
        vec![("at", at), ("left", left), ("right", right)],
        1,
    )?;
    held_local(check, made[0])
}

/// The part asked taken of a token: the token where it holds that part,
/// and otherwise that part split off it by `split_part`, the rest staying
/// in scope; LUS4019 where it holds less.
fn part_taken(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    address: Value<Unknown>,
    held: Held,
    position: usize,
    moves: bool,
) -> Elab<Held> {
    let wanted = asked.arguments[position];
    let has = argument_of(check, held.type_, position)?;
    if is_open(check, wanted)? || check.converts_as_it_stands(wanted, has)? {
        return Ok(held);
    }
    let Some(rest) = rest_of(check, node, wanted, has)? else {
        return Err(part_short(check, node, asked, address, &held, position));
    };
    if !moves {
        return Err(no_room(check, node));
    }
    let at = value_operand(check, node, address)?;
    let p = value_operand(check, node, wanted)?;
    let q = value_operand(check, node, rest)?;
    let access = token_operand(check, node, &held)?;
    let made = moved(
        check,
        node,
        Role::SplitPart,
        vec![("at", at), ("p", p), ("q", q), ("access", access)],
        2,
    )?;
    held_local(check, made[0])
}

/// What is left of a part `has` once `wanted` is taken of it, where
/// `wanted` is below it: the other side of a `part_sum` that holds
/// `wanted`, the other half where `wanted` is `part_half(has)`, and the
/// difference of two closed parts. None where none of these is known.
fn rest_of(
    check: &mut Ck<'_>,
    node: Node,
    wanted: Value<Unknown>,
    has: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    if let Some(sum) = memory_call(check, has, Role::PartSum)?
        && let [one, other] = sum[..]
    {
        if check.converts_as_it_stands(one, wanted)? {
            return Ok(Some(other));
        }
        if check.converts_as_it_stands(other, wanted)? {
            return Ok(Some(one));
        }
    }
    if let Some(half) = memory_call(check, wanted, Role::PartHalf)?
        && let [of] = half[..]
        && check.converts_as_it_stands(of, has)?
    {
        return Ok(Some(wanted));
    }
    // Two closed parts: `a / b` less `c / d` is `(a d - c b) / (b d)`.
    let (Some((a, b)), Some((c, d))) = (closed_part(check, has)?, closed_part(check, wanted)?)
    else {
        return Ok(None);
    };
    use luminus_structures::natural::{difference, product};
    let Some(top) = difference(&product(&a, &d), &product(&c, &b)) else {
        return Ok(None);
    };
    if top.is_empty() {
        return Ok(None);
    }
    let bottom = product(&b, &d);
    let (Some(top), Some(bottom)) = (natural(check, node, &top)?, natural(check, node, &bottom)?)
    else {
        return Ok(None);
    };
    memory_value(check, Role::PartFraction, &[top, bottom])
}

/// A member of the module of memory at its arguments, as a value.
pub(crate) fn memory_value(
    check: &mut Ck<'_>,
    name: Role,
    arguments: &[Value<Unknown>],
) -> Elab<Option<Value<Unknown>>> {
    let Some((block, member)) = check.run_mut().role(name) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    Ok(Some(check.member_at(target, arguments)?))
}

/// The arguments of a value that is a call of a member of the module of
/// memory, read as written; none for any other value.
fn memory_call(
    check: &mut Ck<'_>,
    value: Value<Unknown>,
    name: Role,
) -> Elab<Option<Vec<Value<Unknown>>>> {
    let Some((home, named)) = check.run_mut().role(name) else {
        return Ok(None);
    };
    // A call of a member with no body is a rigid value, and of a
    // definition a neutral one.
    let read = check.read_through(value)?;
    let arguments = match read {
        Value::Neutral(neutral) => match crate::equality::called(check, neutral) {
            Some((Some(block), member, arguments))
                if member == named && std::sync::Arc::ptr_eq(home, block) =>
            {
                arguments
            }
            _ => return Ok(None),
        },
        _ => match check.shape(read)? {
            (Shape::Rigid(of, Some(arguments)), _)
                if of.member == named
                    && of
                        .block
                        .is_some_and(|block| std::sync::Arc::ptr_eq(home, block)) =>
            {
                arguments
            }
            _ => return Ok(None),
        },
    };
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    Ok(Some(values))
}

/// The top and the bottom of a closed part, in lowest terms.
fn closed_part(check: &mut Ck<'_>, part: Value<Unknown>) -> Elab<Option<(Vec<u32>, Vec<u32>)>> {
    let (Some(top), Some(bottom)) = (
        memory_value(check, Role::PartTop, &[part])?,
        memory_value(check, Role::PartBottom, &[part])?,
    ) else {
        return Ok(None);
    };
    let top = check.weak_head(top)?;
    let bottom = check.weak_head(bottom)?;
    match (check.closed_natural(top)?, check.closed_natural(bottom)?) {
        (Some(top), Some(bottom)) => Ok(Some((top, bottom))),
        _ => Ok(None),
    }
}

/// A closed `Natural` as a value.
fn natural(check: &mut Ck<'_>, node: Node, words: &[u32]) -> Elab<Option<Value<Unknown>>> {
    let Some(of) = crate::contents::library_value(check, Role::Natural, &[])? else {
        return Ok(None);
    };
    let _ = node;
    let typed = check.written_typed(of)?;
    let expected = check.as_expected(&typed)?;
    let typed = check.number(Fresh::NEW, expected, false, words)?;
    Ok(Some(check.value(&typed)?))
}

/// The content asked of a token: the token where its content is that one,
/// and where `.Uninitialized` is asked of a content of class `free`, the
/// token after `forget`.
fn content_taken(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    address: Value<Unknown>,
    held: Held,
    position: usize,
    moves: bool,
) -> Elab<Held> {
    let wanted = asked.arguments[position];
    let has = argument_of(check, held.type_, position)?;
    if is_open(check, wanted)? || check.converts_as_it_stands(wanted, has)? {
        return Ok(held);
    }
    if !is_empty(check, wanted)? || is_empty(check, has)? {
        return Ok(held);
    }
    let Some(of) = pointed(check, asked)? else {
        return Ok(held);
    };
    // A content used once is not forgotten: it is moved out first.
    let class = check.class_of(of)?;
    if class.in_program != luminus_kernel::Answer::Yes
        || class.used_once != luminus_kernel::Answer::No
    {
        return Err(check.run_mut().error(
            Code::CellCannotDie,
            at_node(node),
            Message::new(
                "an empty cell is asked, and the cell holds a value used once: move it out first",
            ),
        ));
    }
    if !moves {
        return Err(no_room(check, node));
    }
    let at = value_operand(check, node, address)?;
    let access = token_operand(check, node, &held)?;
    let made = moved(
        check,
        node,
        Role::Forget,
        vec![("at", at), ("access", access)],
        1,
    )?;
    held_local(check, made[0])
}

/// Whether a content is `.Uninitialized`.
fn is_empty(check: &mut Ck<'_>, content: Value<Unknown>) -> Elab<bool> {
    let weak = check.weak_head(content)?;
    let (Shape::Rigid(written, _), _) = check.shape(weak)? else {
        return Ok(false);
    };
    let Some((block, member)) = check.run_mut().role(Role::Content) else {
        return Ok(false);
    };
    let empty = check
        .run()
        .constructors(Some(block), member)
        .and_then(|constructors| constructors.first())
        .map(|constructor| constructor.member);
    Ok(Some(written.member) == empty)
}

/// What the address of a request points to: `T` of its `Pointer(T)`.
fn pointed(check: &mut Ck<'_>, asked: &Asked) -> Elab<Option<Value<Unknown>>> {
    let Some(of) = asked.address_type else {
        return Ok(None);
    };
    let weak = check.weak_head(of)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    Ok(Some(check.argument_at(arguments, 0)?))
}

/// A token as a part, walked where it is asked: the local and the fields
/// read of it.
pub(crate) fn written(check: &mut Ck<'_>, held: &Held) -> Elab<Typed<Unknown>> {
    let subjects: Vec<luminus_kernel::Subject> =
        held.path.iter().map(|_| check.subject()).collect();
    let mut part = check.variable(Fresh::NEW, held.local)?;
    for (&field, subject) in held.path.iter().zip(subjects.into_iter().rev()) {
        part = check.projection(Fresh::NEW, part, &subject, field)?;
    }
    Ok(part)
}

/// A token as the operand of a move.
fn token_operand(check: &mut Ck<'_>, node: Node, held: &Held) -> Elab<Operand> {
    let part = token_walked(check, held)?;
    Ok(Operand::Walked { node, part })
}

/// A token walked apart, so that its use stands where the statement in
/// front that takes it does, as a move takes its tokens.
pub(crate) fn token_walked(
    check: &mut Ck<'_>,
    held: &Held,
) -> Elab<luminus_kernel::Walked<Unknown>> {
    let held = held.clone();
    check.walked_apart(|check| written(check, &held))
}

/// A value as the operand of a move.
pub(crate) fn value_operand(
    check: &mut Ck<'_>,
    node: Node,
    value: Value<Unknown>,
) -> Elab<Operand> {
    let part = check.walked_apart(|check| Ok::<_, Stop>(check.written_typed(value)?))?;
    Ok(Operand::Walked { node, part })
}

/// A local a move gave, as a token in hand.
pub(crate) fn held_local(check: &mut Ck<'_>, local: Local<Unknown>) -> Elab<Held> {
    let type_ = check.local_type(local);
    Ok(Held {
        local,
        path: Vec::new(),
        type_,
    })
}

/// A move: the call of a `tracked function` of the module of memory,
/// bound in front of the statement and opened into `count` names with
/// none written, or the one name where it gives no tuple.
fn moved(
    check: &mut Ck<'_>,
    node: Node,
    name: Role,
    operands: Vec<(&'static str, Operand)>,
    count: usize,
) -> Elab<Vec<Local<Unknown>>> {
    let function = crate::cells::role(check, node, name)?;
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    let operands: Vec<(Option<&'static str>, Operand)> = operands
        .into_iter()
        .map(|(name, operand)| (Some(name), operand))
        .collect();
    // The move is a statement in front of the one in work: it is walked
    // where that one began, in no position entered since.
    let made = check.in_front(statement, operands, |check, operands| {
        let function = function.clone_walked(check)?;
        let began = check.began();
        let call = crate::expression::call_written(check, node, function, operands)?;
        crate::front::opened(check, node, &began, call, count)
    })?;
    match made {
        Some(made) => Ok(made),
        None => Err(no_room(check, node)),
    }
}

/// LUS4019 where a token holds less than the part asked: the token, the
/// part it holds and the part asked, with a note where each part of a
/// token at the same address that a use spent went
/// (`language/tokens.md`, What a request takes).
fn part_short(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    address: Value<Unknown>,
    held: &Held,
    position: usize,
) -> Stop {
    let wanted = crate::printer::printed(check, asked.arguments[position]);
    let has = match argument_of(check, held.type_, position) {
        Ok(has) => crate::printer::printed(check, has),
        Err(_) => "_".to_owned(),
    };
    // A token a move made has no name: its type names it.
    let token = match named(check, held) {
        unnamed if unnamed == "`_`" => {
            format!("the token `{}`", crate::printer::printed(check, held.type_))
        }
        token => token,
    };
    let message = Message::new("part {asked} is asked, and {token} holds part {held}")
        .with("asked", Named::Text(wanted))
        .with("token", Named::Text(token))
        .with("held", Named::Text(has));
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::AccessNotWhole,
        check.run().place(at_node(node)),
        message,
    );
    let spent =
        at_class(check, asked.head, address).map_or_else(|_| Vec::new(), |(_, spent)| spent);
    for (went, place) in spent {
        let Some(place) = place else {
            continue;
        };
        let part = match argument_of(check, went.type_, position) {
            Ok(part) => crate::printer::printed(check, part),
            Err(_) => continue,
        };
        diagnostic = diagnostic.with_note(
            place,
            Message::new("part {part} went here").with("part", Named::Text(part)),
        );
    }
    check.run_mut().logs.diagnostics.push(diagnostic);
    Stop::Reported
}

/// The error of a request no token answers: LUS4018, naming the request
/// and the tokens of its former in scope, the candidates the search read,
/// with where the token at that address went, where a use spent one.
fn missing(
    check: &mut Ck<'_>,
    node: Node,
    request: Option<(String, Vec<Named>)>,
    went: Option<crate::names::Place>,
) -> Stop {
    let message = match request {
        None => Message::new("no token in scope answers this: none of its type is here"),
        Some((request, read)) if read.is_empty() => Message::new(
            "no token in scope answers `{request}`: none of its former is in scope",
        )
        .with("request", Named::Text(request))
        .with("candidates", Named::List(read)),
        Some((request, read)) => Message::new(
            "no token in scope answers `{request}`; the tokens of its former in scope are {candidates}",
        )
        .with("request", Named::Text(request))
        .with("candidates", Named::List(read)),
    };
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::NoAccessHere,
        check.run().place(at_node(node)),
        message,
    );
    if let Some(went) = went {
        diagnostic = diagnostic.with_note(went, Message::new("the token went here"));
    }
    check.run_mut().logs.diagnostics.push(diagnostic);
    Stop::Reported
}

/// The error of several tokens that answer one request: LUS4020, naming
/// them.
fn several<'h>(check: &mut Ck<'_>, node: Node, held: impl Iterator<Item = &'h Held>) -> Stop {
    let names: Vec<String> = held.map(|held| named(check, held)).collect();
    check.run_mut().error(
        Code::SeveralTokensAnswer,
        at_node(node),
        Message::new("several tokens answer this: {names}; name the one meant")
            .with("names", Named::Text(names.join(", "))),
    )
}

/// A token as the program names it: its local and its fields.
fn named(check: &Ck<'_>, held: &Held) -> String {
    let mut text = check.run().named_local(held.local).to_owned();
    for field in &held.path {
        text.push_str(&format!(".{field}"));
    }
    format!("`{text}`")
}

/// The error of a budget passed while a request was decided.
fn budget(check: &mut Ck<'_>, node: Node, budget: Budget) -> Stop {
    check.run_mut().error(
        Code::BudgetPassed,
        at_node(node),
        crate::elaboration::passed("the decision of a token searched for", budget),
    )
}

/// The error of a request whose answer needs a move where none can be
/// written: it waited past its call.
pub(crate) fn no_room(check: &mut Ck<'_>, node: Node) -> Stop {
    check.run_mut().error(
        Code::CannotInfer,
        at_node(node),
        Message::new(
            "the token asked here is found only by a move the checker cannot write here: give it by name",
        ),
    )
}

/// The token a `tracked` field of the record in the cell at `address`
/// holds, out of the content of the access there by its cut
/// (`language/memory.md`, A record in a cell): of the access at the
/// address, or of one above it cut down to it. None where no access in
/// scope covers the address. O(the accesses in scope).
pub(crate) fn token_of_field(
    check: &mut Ck<'_>,
    node: Node,
    address: Value<Unknown>,
    field: u32,
) -> Elab<Option<Held>> {
    use crate::addresses::Relation;
    let Some((block, member)) = check.run_mut().role(Role::Access) else {
        return Ok(None);
    };
    let access_head = (
        crate::constructors::address(Some(block)).unwrap_or(0),
        member.index() as u32,
    );
    let asked = crate::addresses::read(check, address)?;
    let (live, _) = candidates(check, access_head)?;
    for held in live {
        let Some([_, theirs, _, _]) = check.access_parts(held.type_)? else {
            continue;
        };
        let theirs = crate::addresses::read(check, theirs)?;
        let held = match crate::addresses::relation(check, &asked, &theirs)? {
            Relation::Same => held,
            Relation::Below(steps) => cut_down(check, node, held, &steps)?,
            Relation::Above | Relation::Apart | Relation::Other => continue,
        };
        for (piece, piece_held) in crate::pieces::cut(check, node, &held)? {
            if let luminus_kernel::Piece::Token { field: taken, .. } = piece
                && taken == field
            {
                return Ok(Some(piece_held));
            }
        }
        return Ok(None);
    }
    Ok(None)
}

/// The content the innermost access in scope at an address holds, a
/// local or a field of one, among the tokens of its root; none where
/// none is. O(the tokens of the root).
pub(crate) fn held_at(check: &mut Ck<'_>, address: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
    let Value::Local(root) = crate::addresses::root(check, address)? else {
        return Ok(None);
    };
    for token in crate::unify::tokens_at(check, crate::addresses::Root::Local(root))? {
        if let Some((at, content)) = access_parts(check, token.type_)?
            && check.converts_as_it_stands(at, address)?
        {
            return Ok(Some(content));
        }
    }
    Ok(None)
}

/// The type of an `Access` with its content `.Initialized(value)` in
/// place of the one it has, the content held of type `held`; none for
/// any other type.
pub(crate) fn access_holding(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    held: Value<Unknown>,
    value: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    if access_parts(check, type_)?.is_none() {
        return Ok(None);
    }
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    let Some((block, member)) = check.run_mut().role(Role::Content) else {
        return Ok(None);
    };
    let Some(initialized) = check
        .run()
        .constructors(Some(block), member)
        .and_then(|constructors| constructors.get(1))
        .map(|constructor| constructor.member)
    else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, initialized);
    values[2] = check.member_at(target, &[held, value])?;
    memory_value(check, Role::Access, &values)
}

/// The address of an `Access`; none for any other type.
pub(crate) fn access_address(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    Ok(access_parts(check, type_)?.map(|(at, _)| at))
}

/// The address and the content of an `Access`; none for any other type.
fn access_parts(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    if !former_is(check, type_, Role::Access)? {
        return Ok(None);
    }
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if arguments.count() < 3 {
        return Ok(None);
    }
    Ok(Some((
        check.argument_at(arguments, 1)?,
        check.argument_at(arguments, 2)?,
    )))
}
