//! The search for tokens (`language/tokens.md`, The search for tokens).
//!
//! **Where it runs.** A binder whose type is a token of one value that a
//! call leaves out is given last (`luminus_kernel`, `Argument::Last`): the
//! rule of the call asks it again once the other arguments are walked,
//! where the binder stood. So what a call bound in front of the statement
//! gave back is in scope, and so is each move the search writes in front:
//! the token found is a variable of the scope, written where its binder
//! stood, and no unknown stands for it. A request whose address is not
//! known there waits as an unknown for the end of its statement
//! (`unify.rs`, `settle_token`), where only a token as it stands answers
//! it.
//!
//! **A request** is the type of the binder: a former and its arguments.
//! The search reads three of them by their type in the former's
//! declaration, with no list of names: the first of type `Pointer(_)` is
//! the address, one of type `Part` the part, one of type `Content(_)` the
//! content. So `Access`, `Allocation`, `Frozen` and `Seen` are chosen by
//! their address, and `Stake` by all its arguments.
//!
//! **Candidates** are the tokens of the scope whose type has that former,
//! each a local or a field at any depth of one (`unify.rs`,
//! `Hypotheses`), that no use on the path to here spent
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
//! no address is answered by the one candidate whose type fits the
//! request, and several are LUS4020. A content `.Uninitialized` asked of
//! one of class `free` is forgotten first.
//!
//! **Moves.** Each thing the search does to a token is a call of a
//! `tracked function` of `memory.lus` it writes, bound in front of the
//! statement (`split_part`, `join_part`, `forget`), given each token it
//! moves by its name, so the kernel counts and types it as any call.
//!
//! The search never goes back: it reads what is in scope, writes each move
//! once and takes the one token that answers, as VeriFast, CN and Steel
//! take the unique match and never backtrack (Jacobs et al., NFM 2011,
//! `assertions.ml`, `consume_chunk_core`; Pulte et al., POPL 2023, 2.5;
//! Fromherz et al., ICFP 2021, 4). The earlier compiler tried a move and
//! elaborated the statement again, and moves fought.
//!
//! Time: for a request, O(the tokens of its former in scope), each one
//! comparison of two addresses and, where conversion does not answer, two
//! decided goals; O(the uses of each local) to tell it is spent; a move
//! is one call.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Fresh, Local, Parameter, Shape, Typed, Value};
use luminus_syntax::Node;
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Role, Stop, node as at_node};
use crate::expression::Operand;
use crate::library::Name;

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
struct Held {
    local: Local<Unknown>,
    path: Vec<u32>,
    type_: Value<Unknown>,
}

/// A token a use on the path spent, with where.
type Spent = (Held, Option<crate::names::Place>);

/// What the search gives a request.
enum Found {
    /// The token, after the moves written in front.
    Token(Held),
    /// What the request reads is not known yet: it waits.
    Waits,
}

/// The token for a binder a call leaves out, asked last: the token found,
/// walked where the binder stood, or an unknown the end of the statement
/// answers where the request waits.
pub(crate) fn answer(
    check: &mut Ck<'_>,
    node: Node,
    parameter: Parameter<Unknown>,
    name: Option<String>,
) -> Elab<Typed<Unknown>> {
    let type_ = parameter.expected.type_();
    match find(check, node, type_, true)? {
        Found::Token(held) => written(check, &held),
        Found::Waits => {
            let later = check.later();
            Ok(crate::expression::unknown_at(
                check,
                parameter.expected,
                at_node(node),
                Role::Token { name, later },
            )?
            .1)
        }
    }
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
        Found::Waits => Ok(None),
    }
}

/// The search: the token that answers a request, with the moves it takes
/// written in front where `moves` allows them.
fn find(check: &mut Ck<'_>, node: Node, type_: Value<Unknown>, moves: bool) -> Elab<Found> {
    let Some(asked) = read(check, type_)? else {
        return Ok(Found::Waits);
    };
    let (live, spent) = candidates(check, asked.head)?;
    match asked.roles.address {
        Some(at) => by_address(check, node, (&asked, type_), at, (live, spent), moves),
        None => by_arguments(check, node, type_, live, &spent),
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
        if roles.address.is_none() && former_is(check, binder, Name::Pointer)? {
            roles.address = Some(position);
            address_type = Some(binder);
        } else if roles.part.is_none() && former_is(check, binder, Name::Part)? {
            roles.part = Some(position);
        } else if roles.content.is_none() && former_is(check, binder, Name::Content)? {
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

/// Whether a type is an application of the former of the library `name`.
fn former_is(check: &mut Ck<'_>, type_: Value<Unknown>, name: Name) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(of, _), _) = check.shape(weak)? else {
        return Ok(false);
    };
    let now = check.run().statement_index;
    let Some((block, member)) =
        check
            .run_mut()
            .library_member_of(crate::names::LibraryModule::Memory, name, Some(now))
    else {
        return Ok(false);
    };
    Ok(of.member == member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block)))
}

/// The tokens of a former in scope, innermost first: those no use on the
/// path to here spent, and those spent with where.
fn candidates(check: &mut Ck<'_>, head: (usize, u32)) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let tokens = crate::unify::tokens_here(check, head)?;
    let (mut live, mut spent) = (Vec::new(), Vec::new());
    for token in tokens {
        // A local a join point, a label or a loop is handed stands for the
        // one outside, which its body reads no more.
        let origin = check.run().origin_of(token.local);
        let innermost = check
            .run()
            .standing_for(origin)
            .is_none_or(|(_, standing)| standing == token.local);
        if check.local_value(token.local).is_some() || !innermost {
            continue;
        }
        let held = Held {
            local: token.local,
            path: token.path,
            type_: token.type_,
        };
        match check.spent(held.local, &held.path) {
            Some(place) => spent.push((held, place)),
            None => live.push(held),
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
    /// A budget stopped the decision.
    Stopped,
}

/// The answer of a former with an address.
fn by_address(
    check: &mut Ck<'_>,
    node: Node,
    (asked, type_): (&Asked, Value<Unknown>),
    at: usize,
    (live, spent): (Vec<Held>, Vec<Spent>),
    moves: bool,
) -> Elab<Found> {
    let address = asked.arguments[at];
    if check.holds_unknown(address)? {
        return Ok(Found::Waits);
    }
    let mut same = Vec::new();
    let mut doubt = None;
    for held in live {
        let theirs = argument_of(check, held.type_, at)?;
        match same_address(check, node, asked, theirs, address)? {
            Same::Converts => same.push((held, None)),
            Same::Proved(proof) => same.push((held, Some(proof))),
            Same::Apart => {}
            Same::Doubt(why) => {
                doubt.get_or_insert(why);
            }
            Same::Stopped => return Err(budget(check, node)),
        }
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
        let went = spent.into_iter().find_map(|(held, place)| {
            let theirs = argument_of(check, held.type_, at).ok()?;
            check
                .converts_as_it_stands(theirs, address)
                .ok()?
                .then_some(place)
                .flatten()
        });
        return Err(missing(check, node, type_, went));
    }
    if same.len() > 1 && asked.roles.part.is_none() {
        return Err(several(check, node, same.iter().map(|(held, _)| held)));
    }
    if !moves && (same.len() > 1 || same[0].1.is_some()) {
        return Err(no_room(check, node));
    }
    // Each piece at the address asked, then joined into one.
    let mut pieces = Vec::with_capacity(same.len());
    for (held, proof) in same {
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

/// The answer of a former with no address: the one candidate whose type
/// fits the request.
fn by_arguments(
    check: &mut Ck<'_>,
    node: Node,
    type_: Value<Unknown>,
    live: Vec<Held>,
    spent: &[Spent],
) -> Elab<Found> {
    let mut fitting = Vec::new();
    for held in live {
        let trial = crate::elaboration::attempt(check);
        let fits = check.fits(held.type_, type_);
        crate::elaboration::give_up(check, trial);
        match fits {
            Ok(()) => fitting.push(held),
            // What the request asks is not known yet.
            Err(luminus_kernel::Refusal::Stuck(_)) => return Ok(Found::Waits),
            Err(luminus_kernel::Refusal::Wrong(_)) => {}
        }
    }
    match fitting.len() {
        0 => {
            let went = spent.first().and_then(|(_, place)| *place);
            Err(missing(check, node, type_, went))
        }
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
    let goal = crate::expression::equal_in_file(check, node, [of, theirs, address])?;
    let why = match prove(check, node, goal)? {
        Proved::Yes(proof) => return Ok(Same::Proved(proof)),
        Proved::Stopped => return Ok(Same::Stopped),
        Proved::No(why) => why,
    };
    let Some(apart) = crate::contents::library_value(check, Name::Not, &[goal])? else {
        return Ok(Same::Doubt(why));
    };
    Ok(match prove(check, node, apart)? {
        Proved::Yes(_) => Same::Apart,
        Proved::Stopped => Same::Stopped,
        Proved::No(_) => Same::Doubt(why),
    })
}

/// A goal decided where the search stands.
enum Proved {
    Yes(Value<Unknown>),
    No(String),
    Stopped,
}

/// Decides a goal quietly, from the hypotheses where the search stands:
/// its proof, or what was found against it.
fn prove(check: &mut Ck<'_>, node: Node, goal: Value<Unknown>) -> Elab<Proved> {
    let trial = crate::elaboration::attempt(check);
    let made = (|| {
        let typed = check.written_typed(goal)?;
        let expected = check.as_expected(&typed)?;
        let (unknown, hole) =
            crate::expression::unknown_at(check, expected, at_node(node), Role::Made)?;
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
        Ok((crate::decided::Decided::Stopped, _)) => {
            crate::elaboration::give_up(check, trial);
            Ok(Proved::Stopped)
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
    let began = check.began();
    let part = written(check, &held)?;
    let cast = match crate::expression::cast_where_equal(check, node, part, expected)? {
        Ok(cast) => cast,
        Err(_) => return Err(luminus_kernel::Wrong::Malformed.into()),
    };
    let Ok(Ok(bound)) = crate::front::bound(check, node, &began, cast) else {
        return Err(no_room(check, node));
    };
    let Value::Local(local) = check.value(&bound)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let type_ = check.local_type(local);
    Ok(Held {
        local,
        path: Vec::new(),
        type_,
    })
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
        Name::JoinPart,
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
    if check.holds_unknown(wanted)? || check.converts_as_it_stands(wanted, has)? {
        return Ok(held);
    }
    let Some(rest) = rest_of(check, node, wanted, has)? else {
        return Err(check.run_mut().error(
            Code::AccessNotWhole,
            at_node(node),
            Message::new("the part asked is more than the token in scope holds"),
        ));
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
        Name::SplitPart,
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
    if let Some(sum) = crate::contents::library_call(check, has, &[Name::PartSum])?
        && let [one, other] = sum.arguments[..]
    {
        if check.converts_as_it_stands(one, wanted)? {
            return Ok(Some(other));
        }
        if check.converts_as_it_stands(other, wanted)? {
            return Ok(Some(one));
        }
    }
    if let Some(half) = crate::contents::library_call(check, wanted, &[Name::PartHalf])?
        && let [of] = half.arguments[..]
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
    crate::contents::library_value(check, Name::PartFraction, &[top, bottom])
}

/// The top and the bottom of a closed part, in lowest terms.
fn closed_part(check: &mut Ck<'_>, part: Value<Unknown>) -> Elab<Option<(Vec<u32>, Vec<u32>)>> {
    let (Some(top), Some(bottom)) = (
        crate::contents::library_value(check, Name::PartTop, &[part])?,
        crate::contents::library_value(check, Name::PartBottom, &[part])?,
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
    let Some(of) = crate::contents::library_value(check, Name::Natural, &[])? else {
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
    if check.holds_unknown(wanted)? || check.converts_as_it_stands(wanted, has)? {
        return Ok(held);
    }
    if !is_empty(check, wanted)? || is_empty(check, has)? {
        return Ok(held);
    }
    let Some(of) = pointed(check, asked)? else {
        return Ok(held);
    };
    let class = check.class_of(of)?;
    if class.in_program != luminus_kernel::Answer::Yes
        || class.used_once != luminus_kernel::Answer::No
    {
        return Ok(held);
    }
    if !moves {
        return Err(no_room(check, node));
    }
    let at = value_operand(check, node, address)?;
    let access = token_operand(check, node, &held)?;
    let made = moved(
        check,
        node,
        Name::Forget,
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
    let now = check.run().statement_index;
    let Some((block, member)) = check.run_mut().library_member(Name::Content, Some(now)) else {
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
fn written(check: &mut Ck<'_>, held: &Held) -> Elab<Typed<Unknown>> {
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
    let held = held.clone();
    let part = check.walked_apart(|check| written(check, &held))?;
    Ok(Operand::Walked { node, part })
}

/// A value as the operand of a move.
fn value_operand(check: &mut Ck<'_>, node: Node, value: Value<Unknown>) -> Elab<Operand> {
    let part = check.walked_apart(|check| Ok::<_, Stop>(check.written_typed(value)?))?;
    Ok(Operand::Walked { node, part })
}

/// A local a move gave, as a token in hand.
fn held_local(check: &mut Ck<'_>, local: Local<Unknown>) -> Elab<Held> {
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
    name: Name,
    operands: Vec<(&'static str, Operand)>,
    count: usize,
) -> Elab<Vec<Local<Unknown>>> {
    let home = crate::cells::home(check, node)?;
    let function = crate::cells::library_in(check, node, name, home)?;
    let function = function.clone_walked(check)?;
    let began = check.began();
    let operands = operands
        .into_iter()
        .map(|(name, operand)| (Some(name), operand))
        .collect();
    let call = crate::expression::call_written(check, node, function, operands)?;
    match crate::front::opened(check, node, &began, call, count)? {
        Some(made) => Ok(made),
        None => Err(no_room(check, node)),
    }
}

/// The error of a request no token answers: LUS4018, with where the token
/// at that address went, where a use spent one.
fn missing(
    check: &mut Ck<'_>,
    node: Node,
    type_: Value<Unknown>,
    went: Option<crate::names::Place>,
) -> Stop {
    let _ = type_;
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::NoAccessHere,
        check.run().place(at_node(node)),
        Message::new("no token in scope answers this: none of its type is here"),
    );
    if let Some(went) = went {
        diagnostic = diagnostic.with_note(went, Message::new("the token went here"));
    }
    check.run_mut().diagnostics.push(diagnostic);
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
    let run = check.run();
    let mut text = run
        .locals
        .get(&held.local)
        .and_then(|binder| run.binders[*binder as usize].name)
        .unwrap_or("_")
        .to_owned();
    for field in &held.path {
        text.push_str(&format!(".{field}"));
    }
    format!("`{text}`")
}

/// The error of a budget passed while a request was decided.
fn budget(check: &mut Ck<'_>, node: Node) -> Stop {
    check.run_mut().error(
        Code::BudgetPassed,
        at_node(node),
        Message::new("a budget of the decision passed while a token was searched for"),
    )
}

/// The error of a request whose answer needs a move where none can be
/// written: it waited past its call.
fn no_room(check: &mut Ck<'_>, node: Node) -> Stop {
    check.run_mut().error(
        Code::CannotInfer,
        at_node(node),
        Message::new(
            "the token asked here is found only by a move the checker cannot write here: give it by name",
        ),
    )
}

/// The content the innermost access in scope at an address holds, a
/// local or a field of one, as `found` reads them; none where none is.
pub(crate) fn held_at(check: &mut Ck<'_>, address: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
    let locals: Vec<Value<Unknown>> = check
        .run()
        .scope
        .iter()
        .rev()
        .map(|entry| entry.local)
        .collect();
    for local in locals {
        let Value::Local(variable) = local else {
            continue;
        };
        let mut work = vec![(check.local_type(variable), Vec::new())];
        while let Some((held, inside)) = work.pop() {
            if let Some((at, content)) = access_parts(check, held)? {
                if check.converts_as_it_stands(at, address)? {
                    return Ok(Some(content));
                }
                continue;
            }
            let Ok(Some((fields, _))) = crate::expression::field_signs(check, held) else {
                continue;
            };
            let head = crate::unify::head_of(check, held)?;
            if head.is_some() && inside.contains(&head) {
                continue;
            }
            let mut inside = inside;
            inside.push(head);
            let Some(mut telescope) = fields.telescope else {
                continue;
            };
            let mut inner = Vec::with_capacity(fields.count);
            for _ in 0..fields.count {
                let field_type = check.parameter(&telescope)?;
                check.bind(&mut telescope)?;
                inner.push((field_type, inside.clone()));
            }
            work.extend(inner.into_iter().rev());
        }
    }
    Ok(None)
}

/// The address and the content of an `Access`; none for any other type.
fn access_parts(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    if !former_is(check, type_, Name::Access)? {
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
