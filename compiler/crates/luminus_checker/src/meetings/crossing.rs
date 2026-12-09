//! **What crosses.** The first end that falls through fixes the tokens
//! that cross: every token live there, each at the type it has there. At
//! every other end each is asked: an outside token still unused on that
//! path is that token, and any other is a request of the search at the
//! type so far with its opened parts open, which compares each part it
//! fixes by conversion and by decided equality under what that path
//! holds, the content of an access among them, and casts the token to a
//! part proved the same, so that part converts where the meeting is
//! decided (`luminus_checker_tokens`, `content_taken`); where no token answers, the
//! token of its former that keeps the most of it. The end asks them as a
//! call asks its found binders: those that fix their address and part
//! first, and a token one answers is no candidate of another, so the
//! order of the scope chooses nothing. A token an end leaves
//! that nothing asked is LUS4023, and so is a request no token of its
//! former answers, or two that keep as much. After the `match`, an outside
//! token that every end left as it was is that token still, and does not
//! cross.
//!
//! **Logs** (`language/syntax.md`, Where paths meet, Logs). Each token
//! live where the meeting began whose former declares a log is noted
//! (`begin`). A token that crosses takes as the start of each of its
//! logs the index there of the one it stands for: itself, the outside
//! token a loop's binder stands for, or else the one of its former that
//! keeps the most of its other arguments, where those that keep as much
//! have one index there, and the log's monoid at that one's arguments,
//! which stand at every end and after the meeting (`logged`); with none
//! its index is a part as any other. At each end a value reaches, once what crosses is answered,
//! the start is taken off the index its token has there
//! (`log_entries::taken_off`, `entries_left`). Where the index differs
//! between the ends, the part opened there is the entries, a part of its
//! own kind (`Opening::Entries`): its value at each end is what the end
//! added, it is shared, kept or read back over a variable as any other,
//! and the token's type after is `join(start, part)` there. An end whose
//! index does not hold the start so is LUS2001 there, a log only grows
//! (`opened_at`); each other end gives its token cast along the laws the
//! taking off used (`entries_cast`). A meeting no value reaches, an end
//! pressed for a request that waits and the exits of a loop add nothing
//! to this: an end no value reaches takes nothing off, and the press comes
//! before what an end leaves is read.
//!
//! An unknown a path of the meeting made, in the scope from its depth on,
//! that a value still holds is what the meeting waits on where its paths
//! meet (`made_inside`).
//!
//! Time: at each end, for each token that crosses one request of the
//! search, with the tokens answered before it aside, and one comparison,
//! O(the parts of its type), and for each of its logs with a start one
//! taking off, O(the layers its index adds). Space: for each end, one
//! token for each that crosses, and the entries of each log.

use crate::meetings::meeting::{Change, Crossing, Logged};
use crate::meetings::opened::part_at;
use crate::walk::root::Walking;
use crate::walk::root::lend;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::heads::{Most, argument_types, arguments, covering, differing, most};
use luminus_checker_asking::token_requests::Held;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads as _;
use luminus_rules::terms::{Read as _, Unknown};
use luminus_rules::{Nesting, Value};

/// What the first end that falls through leaves fixes what crosses:
/// every token live there, each with the parts opened that name a local
/// of the `match`.
pub(super) fn fixed(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
    given: Option<luminus_rules::Local>,
) -> Stopping<Vec<Held>> {
    let depth = check.meetings[meeting].depth;
    // What crosses, fixed by the first end and asked of each later one
    // (`language/syntax.md`, Where paths meet). It is made after the press
    // (`met`, `pressed`): what woke is taken up and no request on the path
    // still waits, so no move a search made is placed before this point
    // after it. Asked again at this point from a later end, the driver of
    // the search would go back over the paths walked since
    // (`luminus_rules_use_count`, `search.rs`, `stand`), a read that grows
    // with the paths and not with what it reads.
    let live = left(&mut check.asking(), given)?;
    let mut crossing = Vec::with_capacity(live.len());
    let mut answers = Vec::with_capacity(live.len());
    for (position, held) in live {
        let outside = (position < depth).then(|| (held.local, held.path.clone()));
        // A token a loop carries stands for the outside one it was.
        let origin = match held.path.is_empty() {
            true => {
                let origin = check.checker.scope.origin_of(held.local);
                let level =
                    check.checker.scope.locals().get(&origin).map(|&binder| {
                        check.checker.scope.binders()[binder as usize].level as usize
                    });
                level.is_some_and(|level| level < depth).then_some(origin)
            }
            false => None,
        };
        let mut opened = Vec::new();
        if let Some(arguments) = arguments(&mut check.asking(), held.type_)? {
            for (at, argument) in arguments.into_iter().enumerate() {
                inside(check, argument, depth, vec![at as u32], &mut opened)?;
            }
        } else if names_inside(&mut check.checker, held.type_, depth)? {
            return Err(stays_in_branch(&mut check.checker, node));
        }
        let logs = logged(
            &mut lend!(check, Asking),
            &mut check.meetings,
            meeting,
            &held,
            origin,
        )?;
        crossing.push(Crossing {
            outside,
            origin,
            type_: held.type_,
            opened,
            logs,
        });
        answers.push(held);
    }
    check.meetings.change(meeting, |at| {
        ((), Change::Crossing(at.crossing.replace(crossing)))
    });
    Ok(answers)
}

/// The logs of a token that crosses with their starts: for each log its
/// former declares, the index there of the token of that former live
/// where the meeting began that it stands for. That is the token itself
/// where the first end left it unspent, or the outside one a loop's
/// binder stands for; else the one that keeps the most of its arguments
/// that are no log (`covering`), where those that keep as much have one
/// index at each log. None where no token of its former was live there:
/// its index is then a part as any other.
// tidy(decides converts_with_parts_open): the starts of a log that keep as much, one where their
// indices are one
fn logged(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    meetings: &mut crate::meetings::meeting::Meetings<'_>,
    meeting: usize,
    held: &Held,
    origin: Option<luminus_rules::Local>,
) -> Stopping<Vec<Logged>> {
    let starts = meetings[meeting]
        .starts
        .clone()
        .ok_or(luminus_rules::Wrong::malformed())?;
    if starts.is_empty() {
        return Ok(Vec::new());
    }
    let positions =
        luminus_checker_asking::log_entries::log_positions(&mut check.asking(), held.type_)?;
    if positions.is_empty() {
        return Ok(Vec::new());
    }
    let itself = starts.iter().find(|start| {
        (start.local == held.local && start.path == held.path)
            || (start.path.is_empty() && Some(start.local) == origin)
    });
    let chosen: Vec<Held> = match itself {
        Some(start) => vec![start.clone()],
        None => {
            let former = luminus_checker_asking::token_requests::token_head(
                &mut check.asking(),
                held.type_,
            )?;
            let mut candidates = Vec::new();
            for start in starts {
                if former.is_none()
                    || luminus_checker_asking::token_requests::token_head(
                        &mut check.asking(),
                        start.type_,
                    )? != former
                {
                    continue;
                }
                let mut differ = differing(&mut check.asking(), held.type_, &[], start.type_)?;
                differ.retain(|path| {
                    !positions
                        .iter()
                        .any(|&position| path.first() == Some(&(position as u32)))
                });
                candidates.push((start, differ));
            }
            covering(candidates)
        }
    };
    let Some(first) = chosen.first() else {
        return Ok(Vec::new());
    };
    // The monoid takes the index too: read at an end's, it would hold a
    // variable of that end's scope, and the type written after the
    // meeting would hold what `join(start, part)` opens to, not the call.
    let logs = luminus_checker_asking::log_entries::logs_of(&mut check.asking(), first.type_)?;
    let mut logged = Vec::with_capacity(logs.len());
    for log in logs {
        let at = [log.position as u32];
        let Some((start, _)) = part_at(&mut check.asking(), first.type_, &at)? else {
            return Ok(Vec::new());
        };
        for other in &chosen[1..] {
            match part_at(&mut check.asking(), other.type_, &at)? {
                Some((index, _)) if check.asking().converts_with_parts_open(index, start)? => {}
                _ => return Ok(Vec::new()),
            }
        }
        logged.push(Logged { log, start });
    }
    Ok(logged)
}

/// What each token an end leaves for those that cross added to the start
/// of each of its logs, taken off where the end stands
/// (`log_entries::taken_off`): none for a log whose index there does not
/// hold the start under what the path added.
pub(super) fn entries_left(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    meetings: &mut crate::meetings::meeting::Meetings<'_>,
    meeting: usize,
    answers: &[Held],
) -> Stopping<Vec<Vec<Option<luminus_checker_asking::log_entries::Taken>>>> {
    let mut entries = Vec::with_capacity(answers.len());
    for (at, held) in answers.iter().enumerate() {
        let logs = meetings[meeting]
            .crossing
            .as_ref()
            .map_or_else(Vec::new, |crossing| crossing[at].logs.clone());
        let mut taken = Vec::with_capacity(logs.len());
        for Logged { log, start } in logs {
            let position = log.position as u32;
            let Some((index, _)) = part_at(&mut check.asking(), held.type_, &[position])? else {
                taken.push(None);
                continue;
            };
            let path = [
                luminus_rules::Step::Unfold,
                luminus_rules::Step::Argument(position),
            ];
            taken.push(luminus_checker_asking::log_entries::taken_off(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                &log,
                start,
                (index, &path),
            )?);
        }
        entries.push(taken);
    }
    Ok(entries)
}

/// What an end after the first answers for each token that crosses, and
/// the parts its answers open. The end asks them as a call asks its
/// found binders (`luminus_checker_tokens`, `search.rs`, `search_call`): first an
/// outside token still unused, which is that token, and each request
/// whose address and part no opened part holds open, which its address
/// chooses; then the rest in order. A token one answers answers no
/// other, so the order of the tokens in scope changes nothing.
pub(super) fn answered(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
    given: Option<luminus_rules::Local>,
) -> Stopping<Vec<Held>> {
    let count = check.meetings[meeting]
        .crossing
        .as_ref()
        .map_or(0, Vec::len);
    let mut answers: Vec<Option<Held>> = vec![None; count];
    for first in [true, false] {
        for at in 0..count {
            if answers[at].is_some() {
                continue;
            }
            let (outside, type_, opened) = {
                let crossing = &check.meetings[meeting].crossing.as_ref().unwrap()[at];
                (
                    crossing.outside.clone(),
                    crossing.type_,
                    crossing.opened.clone(),
                )
            };
            // An outside token still unused on this path is that token.
            if let Some((local, path)) = outside
                && luminus_checker_state::path_index::spent(&mut check.checker, local, &path)?
                    .is_none()
                && let Some(held) = live_as(&mut check.asking(), local, &path)?
            {
                answers[at] = Some(held);
                continue;
            }
            if first && !place_fixed(&mut check.asking(), node, (type_, &opened))? {
                continue;
            }
            let taken: Vec<Held> = answers.iter().flatten().cloned().collect();
            let held = match request(&mut check.tokens(), node, (type_, &opened), (&taken, given))?
            {
                Some(held) => held,
                None => kept_most(&mut check.asking(), node, (type_, &opened), (&taken, given))?,
            };
            let differ = differing(&mut check.asking(), type_, &opened, held.type_)?;
            if check.meetings[meeting].crossing.is_some() {
                check.meetings.change(meeting, |meeting| {
                    let opened = &mut meeting.crossing.as_mut().unwrap()[at].opened;
                    let length = opened.len();
                    opened.extend(differ);
                    ((), Change::OpenedGrew { at, length })
                });
            }
            answers[at] = Some(held);
        }
    }
    let answers: Vec<Held> = answers.into_iter().flatten().collect();
    // A token this end leaves that nothing asked crosses on no path.
    for (_, held) in left(&mut check.asking(), given)? {
        let taken = answers
            .iter()
            .any(|answer| answer.local == held.local && answer.path == held.path);
        if !taken {
            return Err(tokens_differ(
                &mut check.checker,
                node,
                "this path leaves a token the first path of the `match` does not: use it, or leave it on every path",
            ));
        }
    }
    Ok(answers)
}

/// Whether the request of a token that crosses, its opened parts open,
/// is at an address and fixes its part (`luminus_checker_tokens`,
/// `part_fixed_at_address`), read on the request made and given up.
fn place_fixed(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    node: Node,
    (type_, opened): (Value, &[Vec<u32>]),
) -> Stopping<bool> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let (asked, _) = open_arguments(&mut check.asking(), node, type_, opened)?;
        let fixed =
            luminus_checker_tokens::search::part_fixed_at_address(&mut check.asking(), asked)?;
        Ok(Tried::<(), bool>::GivenUp(fixed))
    })?;
    Ok(match tried {
        Tried::GivenUp(fixed) => fixed,
        Tried::Kept(()) => false,
    })
}

/// The tokens an end leaves: those live there, but what its value holds.
fn left(
    check: &mut Asking<'_, '_>,
    given: Option<luminus_rules::Local>,
) -> Stopping<Vec<(usize, Held)>> {
    let mut live = luminus_checker_asking::unify::live_held(check)?;
    live.retain(|(_, held)| Some(held.local) != given);
    Ok(live)
}

/// A token of the scope at a local and a path, where no use spent it.
fn live_as(
    check: &mut Asking<'_, '_>,
    local: luminus_rules::Local,
    path: &[u32],
) -> Stopping<Option<Held>> {
    Ok(luminus_checker_asking::unify::live_held(check)?
        .into_iter()
        .map(|(_, held)| held)
        .find(|held| held.local == local && held.path == path))
}

/// The search asked for a token of `type_` with the arguments that hold
/// an opened part open: the token, after its moves, or none where none
/// answers, with nothing written. The end's value holds what it gives,
/// and answers nothing; a token that answered a request of the end
/// before it answers it no more, as in a call.
// tidy(forces_wait paths_meet): what crosses an end of a meeting is asked where paths meet
fn request(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    node: Node,
    (type_, opened): (Value, &[Vec<u32>]),
    (answered, given): (&[Held], Option<luminus_rules::Local>),
) -> Stopping<Option<Held>> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let (asked, holes) = open_arguments(&mut check.asking(), node, type_, opened)?;
        let Some(held) = luminus_checker_tokens::search::answer(
            &mut check.tokens(),
            (
                node,
                luminus_checker_tokens::waits::stages::Boundary::paths_meet(),
            ),
            asked,
            (given, answered),
        )?
        else {
            return Ok(Tried::GivenUp(()));
        };
        // An argument held open stands for what the answer has there,
        // which the search's comparison may leave waiting, as on a part
        // of a loop's head not decided yet: nothing else fixes it.
        if !holes.is_empty() {
            let theirs = arguments(&mut check.asking(), held.type_)?.unwrap_or_default();
            for (unknown, at) in holes {
                if check.checker.rules.writer().solution(unknown).is_none()
                    && let Some(&value) = theirs.get(at)
                {
                    check
                        .checker
                        .rules
                        .writing()
                        .solve_to(unknown, value, None)?
                        .refused_as_none()?;
                }
            }
        }
        Ok(Tried::Kept(held))
    })?;
    Ok(match tried {
        Tried::Kept(held) => Some(held),
        Tried::GivenUp(()) => None,
    })
}

/// A token type with each argument that holds an opened part an unknown
/// of the type of its binder, with those unknowns and their places.
fn open_arguments(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    node: Node,
    type_: Value,
    opened: &[Vec<u32>],
) -> Stopping<(Value, Vec<(Unknown, usize)>)> {
    let Some(mut values) = arguments(&mut check.asking(), type_)? else {
        return Ok((type_, Vec::new()));
    };
    let mut holes = Vec::new();
    let types = argument_types(&mut check.asking(), type_, &values)?;
    for (at, value) in values.iter_mut().enumerate() {
        if opened.iter().any(|path| path.first() == Some(&(at as u32))) {
            let Some(&binder) = types.get(at) else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            let typed = check.checker.rules.writing().written_typed(binder)?;
            let expected = check.typing().as_expected(&typed)?;
            let (unknown, hole) = luminus_checker_asking::unify::unknown_at(
                check.checker(),
                expected,
                at_node(node),
                luminus_checker_state::unknowns::Purpose::Made,
            )?;
            *value = check.typing().value(&hole)?;
            holes.push((unknown, at));
        }
    }
    if holes.is_empty() {
        return Ok((type_, holes));
    }
    Ok((
        check
            .typing()
            .with_arguments(type_, &values)?
            .unwrap_or(type_),
        holes,
    ))
}

/// Where no token answers a request, the token of its former that keeps
/// the most of it (`keeping_most`). LUS4023 where none is of the former,
/// or none keeps the most.
fn kept_most(
    check: &mut Asking<'_, '_>,
    node: Node,
    (type_, opened): (Value, &[Vec<u32>]),
    (answered, given): (&[Held], Option<luminus_rules::Local>),
) -> Stopping<Held> {
    match most(check, (type_, opened), (answered, given))? {
        Most::One(held) => Ok(held),
        Most::None => Err(missing(check.checker, node)),
        Most::Several => Err(tokens_differ(
            check.checker,
            node,
            "two tokens here could be the one the first path of the `match` leaves, and neither keeps more of it: use one before the end",
        )),
    }
}

/// LUS4023 at a meeting, in these words: none where a part of the
/// statement failed, which was taken back with the tokens it would leave
/// and take, so what the paths leave may rest on it (`a_part_failed`).
fn tokens_differ(check: &mut Checker<'_>, node: Node, words: &'static str) -> Stop {
    if luminus_checker_state::unknowns::a_part_failed(
        check,
        luminus_checker_state::unknowns::Asked::WherePathsMeet,
    ) {
        return Stop::Reported;
    }
    check.error_found_by(
        Code::TokensDifferWherePathsMeet,
        "syntax.md#where-paths-meet",
        at_node(node),
        Message::new(words),
    )
}

/// The error of a token the first end leaves that this one has none of.
fn missing(check: &mut Checker<'_>, node: Node) -> Stop {
    tokens_differ(
        &mut *check,
        node,
        "the first path of the `match` leaves a token this one does not: leave it here too, or use it on that path",
    )
}

/// The error of a token whose type names what only its branch has.
fn stays_in_branch(check: &mut Checker<'_>, node: Node) -> Stop {
    tokens_differ(
        &mut *check,
        node,
        "a token here has a type that names what only this branch has: give it in the value of the branch",
    )
}

/// The parts of a value that name a local of the scope from `depth` on,
/// as deep as the value is a head called on arguments.
pub(super) fn inside(
    check: &mut Walking<'_>,
    value: Value,
    depth: usize,
    path: Vec<u32>,
    found: &mut Vec<Vec<u32>>,
) -> Stopping<()> {
    if !names_inside(&mut check.checker, value, depth)? {
        return Ok(());
    }
    match arguments(&mut check.asking(), value)? {
        Some(arguments) if !arguments.is_empty() => {
            for (at, argument) in arguments.into_iter().enumerate() {
                let mut deeper = path.clone();
                deeper.push(at as u32);
                check.nested(|check| inside(check, argument, depth, deeper, found))?;
            }
        }
        _ => found.push(path),
    }
    Ok(())
}

/// The first unknown with no solution a value holds that was made in the
/// scope from `depth` on: what a path of the meeting made and has not
/// fixed yet. O(the value), and for each unknown the binders of its scope.
pub(crate) fn made_inside(
    check: &mut Checker<'_>,
    value: Value,
    depth: usize,
) -> Stopping<Option<Unknown>> {
    for unknown in check.rules.converting().unknowns_left(value)? {
        let scope = check
            .rules
            .scope_depth(unknown)
            .unwrap_or(luminus_rules::terms::Depth::OUTERMOST);
        let innermost = scope.binders().rev().find_map(|level| {
            let local = check.rules.scope_local(unknown, level)?;
            check.scope.locals().get(&local).copied()
        });
        if innermost
            .is_some_and(|binder| check.scope.binders()[binder as usize].level as usize >= depth)
        {
            return Ok(Some(unknown));
        }
    }
    Ok(None)
}

/// Whether a value names a local bound in the scope from `depth` on that
/// the scope outside cannot read. A name bound to a value is that value
/// (`language/syntax.md`, Blocks), and the writer writes one out of scope
/// as its value (`luminus_rules_typing`, `quote.rs`): so a local of the meeting
/// bound to a value is read through, and only a variable, a local with
/// no value, is what only the path has. O(the values read through), each
/// local once.
// tidy(ends): each local once, by `seen`
pub(super) fn names_inside(check: &mut Checker<'_>, value: Value, depth: usize) -> Stopping<bool> {
    let mut read = vec![value];
    let mut seen: luminus_structures::Set<luminus_rules::Local> =
        luminus_structures::Set::default();
    while let Some(value) = read.pop() {
        for local in check.rules.counting().locals_named(value)? {
            let level = check
                .scope
                .locals()
                .get(&local)
                .map(|&binder| check.scope.binders()[binder as usize].level as usize);
            if !level.is_some_and(|level| level >= depth) || !seen.insert(local) {
                continue;
            }
            match check.rules.converting().local_value(local) {
                Some(bound_to) => read.push(bound_to),
                None => return Ok(true),
            }
        }
    }
    Ok(false)
}
