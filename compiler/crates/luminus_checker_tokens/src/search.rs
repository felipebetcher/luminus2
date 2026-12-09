//! The search for a token: the requests of a call answered in turn
//! (`search_call`), the candidates of one request and the one chosen
//! (`find`, `chosen`), and what answers at the end of a statement.
//!
//! Time: for a request, O(the tokens of its former in scope).

use crate::call::{Answer, CallInWork, HowAsked, Left, Spent, requests};
use crate::moves::{Taken, content_taken, held_local, sliced, split};
use crate::search::address::{by_address, cast_fit, cut_down, taken};
use crate::search::contradiction::{
    contradiction_in_front, contradicts, refuted_arguments, refuted_in_front,
};
use crate::search::errors::{budget, missing, named, no_room, several};
use crate::search::facts::{fact_found, facts_answering};
use crate::search::opened::{buildable, held_where_hidden, opened_alone, opened_content};
use crate::search::request::{
    Proved, answering, argument_of, at_class, by_arguments, candidates, prove,
};
use crate::view::Tokens;
use crate::waits::waiting::{blocking, claimed, claims_wait, deferred, deferred_typed};
use luminus_abstract_syntax::Node;
use luminus_checker_asking::token_requests::given_last_in;
use luminus_checker_asking::token_requests::is_open;
use luminus_checker_asking::token_requests::{Asked, Bound, Headed, Held, Matched, read};
use luminus_checker_asking::unify::is_fact;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_state::waited::{AnswerOrWait, Juncture, Reader, Waited};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::Unknown;
use luminus_rules::{Local, Value};

pub mod address;
pub mod contradiction;
pub(crate) mod errors;
pub(crate) mod facts;
pub mod motives;
pub(crate) mod opened;
pub(crate) mod relation;
pub mod request;
pub(crate) mod stage;

/// The tokens and facts of the call in work given last, searched for
/// where its other arguments ended, before any binder given last is asked
/// again: the moves stand there, after what those arguments bound in
/// front, and before the binders given last are made.
///
/// A request that exactly one candidate answers is taken first, and this
/// repeats until none is left that one answers: a token one takes whole
/// answers no other (`language/tokens.md`, Where the search runs). The
/// rest are then answered in the order of the callee's binders; a fact
/// several answer whose open argument another request of the call reads
/// waits for the end of the statement, where the token that request
/// found has fixed it. This is the frame inference of Steel, the atoms
/// with one candidate first and no backtracking (Fromherz et al., ICFP
/// 2021, 4). O(the requests squared) counts of candidates.
fn search_call(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<()> {
    if check.tokens.frames.last::<CallInWork>().is_none() {
        return Ok(());
    }
    let requested = requests(check)?;
    let mut answers: Vec<Option<Answer>> = Vec::with_capacity(requested.len());
    for (_, type_, left) in &requested {
        answers.push(match left {
            Left::No => None,
            Left::ToItsStatementEnd => Some(Answer::AtItsStatementEnd { moves: None }),
            Left::ToADefault(binders) => Some(crate::waits::waiting::left_to_a_default(
                check,
                node,
                *type_,
                binders.clone(),
            )?),
        });
    }
    let asked: Vec<(usize, Value)> = requested
        .into_iter()
        .map(|(position, type_, _)| (position, type_))
        .collect();
    let mut taken: Vec<Held> = Vec::new();
    // The requests one candidate answers, one at a time.
    while let Some(next) = {
        let mut next = None;
        for (index, &(_, type_)) in asked.iter().enumerate() {
            if answers[index].is_some() {
                continue;
            }
            // One whose count of candidates waits is not known to be
            // answered by one: it is answered in turn with the rest,
            // where its own search waits on what it read (`answered`).
            let answered = answered_by_one(check, node, type_, &taken);
            let by_one =
                Waited::read_again_by(answered, check.checker, Reader::Search)?.unwrap_or(false);
            if by_one {
                next = Some(index);
                break;
            }
        }
        next
    } {
        let answer = answered(check, node, asked[next].1, &taken)?;
        if let Answer::Held(held) = &answer
            && taken_whole(&mut check.asking(), held)?
        {
            taken.push(held.clone());
        }
        answers[next] = Some(answer);
    }
    // A request at an address that fixes its part takes it first; then
    // those that leave it open share the token that covers their
    // addresses.
    for index in 0..asked.len() {
        if answers[index].is_none() && part_fixed_at_address(&mut check.asking(), asked[index].1)? {
            // It is answered by a piece of exactly its part, which the
            // call takes: no later request reads it again.
            let answer = answered(check, node, asked[index].1, &taken)?;
            if let Answer::Held(held) = &answer {
                taken.push(held.clone());
            }
            answers[index] = Some(answer);
        }
    }
    shared(check, node, &asked, &mut answers)?;
    // The rest, in order.
    for index in 0..asked.len() {
        if answers[index].is_some() {
            continue;
        }
        let type_ = asked[index].1;
        let others: Vec<Value> = asked
            .iter()
            .enumerate()
            .filter(|&(other, _)| other != index)
            .map(|(_, &(_, type_))| type_)
            .collect();
        if is_fact(&mut check.asking(), type_)?
            && fixed_by_another(&mut check.asking(), type_, &others)?
        {
            answers[index] = Some(Answer::AtItsStatementEnd { moves: None });
            continue;
        }
        let answer = answered(check, node, type_, &taken)?;
        if let Answer::Held(held) = &answer
            && taken_whole(&mut check.asking(), held)?
        {
            taken.push(held.clone());
        }
        answers[index] = Some(answer);
    }
    let mut found: Vec<(usize, Answer)> = asked
        .iter()
        .zip(answers)
        .map(|(&(position, _), answer)| {
            (
                position,
                answer.unwrap_or(Answer::AtItsStatementEnd { moves: None }),
            )
        })
        .collect();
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
    emptied_first(check, node, &asked, &mut found)?;
    check.tokens.frames.change_last::<CallInWork, ()>(|call| {
        let before = call.found.replace(found);
        ((), Box::new(move |call| call.found = before))
    });
    Ok(())
}

/// A cell a binder of the call asks empty, of a content a token found
/// holds, is forgotten first where it is not proved empty
/// (`language/memory.md`, Forgetting): the token is cut at the cell, the
/// cell forgotten (`moves.rs`, `forgotten`) and the pieces mended to the
/// content with `.Uninitialized` there, as `forget_at` of `memory.lus`
/// does. O(the cells asked empty times the requests), beside the moves.
fn emptied_first(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &[(usize, Value)],
    found: &mut [(usize, Answer)],
) -> Stopping<()> {
    let emptied = match check.tokens.frames.last::<CallInWork>() {
        Some(call) => call.emptied.clone(),
        None => return Ok(()),
    };
    for (cells, index) in emptied {
        for (at, &(_, type_)) in asked.iter().enumerate() {
            let Answer::Held(held) = found[at].1.clone() else {
                continue;
            };
            let Some(request) = read(&mut check.asking(), type_)? else {
                continue;
            };
            let Some(position) = request.roles.content else {
                continue;
            };
            // The request whose content is the cells the equation reads.
            let Some(Some(theirs)) = luminus_checker_asking::heads::content_value(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                request.arguments[position],
            )?
            else {
                continue;
            };
            if !check.asking().converts_where_it_stands(theirs, cells)? {
                continue;
            }
            if let Some(emptied) = sliced::forgotten_at(check, node, held, index)? {
                found[at].1 = Answer::Held(emptied);
            }
        }
    }
    Ok(())
}

/// Whether a request is at an address and fixes its part: one its
/// address chooses, which the requests of a call and of the end of a
/// path ask before those that leave either open.
pub fn part_fixed_at_address(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    type_: Value,
) -> Stopping<bool> {
    let Some(asked) = read(check, type_)? else {
        return Ok(false);
    };
    let (Some(at), Some(part)) = (asked.roles.address, asked.roles.part) else {
        return Ok(false);
    };
    Ok(!is_open(check, asked.arguments[at])? && !is_open(check, asked.arguments[part])?)
}

/// The requests of a call that leave their part open and whose addresses
/// one token covers, at an address or above it, share it
/// (`language/tokens.md`, What a request takes): each takes a half of
/// what is left, in the order of the callee's binders, the last the
/// rest, and each share is then cut down to its address. So a request at
/// a field and one at its record take a half each, the record its half
/// whole. The shares are planned before any move, as VeriFast carries a
/// struct's fraction to each field it opens and splits the fraction asked
/// off after (`assertions.ml`, `match_coef`). O(the requests squared)
/// beside the moves.
// tidy(waits carried): answers for good: a share is taken where its group stands, and what waits is
// not empty yet
fn shared(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &[(usize, Value)],
    answers: &mut [Option<Answer>],
) -> Stopping<()> {
    let mut sources: Vec<(usize, Held, Vec<luminus_checker_asking::addresses::Step>)> = Vec::new();
    for (index, &(_, type_)) in asked.iter().enumerate() {
        if answers[index].is_some() {
            continue;
        }
        match Waited::keeping(source_of(check, node, type_))? {
            AnswerOrWait::Answer(Some((held, steps))) => sources.push((index, held, steps)),
            AnswerOrWait::Answer(None) => {}
            // Whether a token at its address is its source waits: the
            // request waits, its moves kept in a place, and is answered
            // once that is solved (`deferred`).
            AnswerOrWait::Waits(on) => {
                answers[index] = Some(deferred(check, node, type_, None, on)?)
            }
        }
    }
    let mut done = vec![false; sources.len()];
    for first in 0..sources.len() {
        if done[first] {
            continue;
        }
        let group: Vec<usize> = (first..sources.len())
            .filter(|&other| !done[other] && same_token(&sources[other].1, &sources[first].1))
            .collect();
        if group.len() < 2 {
            continue;
        }
        let mut rest = sources[first].1.clone();
        for (turn, &member) in group.iter().enumerate() {
            done[member] = true;
            let share = if turn + 1 == group.len() {
                rest.clone()
            } else {
                let (half, other) = halved(check, node, rest)?;
                rest = other;
                half
            };
            let (index, _, ref steps) = sources[member];
            let share = cut_down(check, node, share, steps)?;
            let Some(request) = read(&mut check.asking(), asked[index].1)? else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            let share = match (request.roles.address, request.roles.content) {
                (Some(_), Some(content)) => {
                    match content_taken(check, node, &request, share, content, (true, false))? {
                        crate::moves::Taken::Held(held) => held,
                        // A share is taken where its group stands, and
                        // waits for nothing: what waits is not empty yet.
                        crate::moves::Taken::Waits { held, .. } => {
                            crate::moves::forgotten(check, node, held, true)?
                        }
                    }
                }
                _ => share,
            };
            answers[index] = Some(Answer::Held(share));
        }
    }
    Ok(())
}

/// The token a request at an address that leaves its part open is cut
/// from, with no move: one in scope at the address, or else one above
/// it, with the steps down. None where the address is open, the former
/// has no part, or only decided equality would place a token there.
fn source_of(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
) -> Stopping<Option<(Held, Vec<luminus_checker_asking::addresses::Step>)>> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        return Ok(None);
    };
    let (Some(at), Some(part)) = (asked.roles.address, asked.roles.part) else {
        return Ok(None);
    };
    let address = asked.arguments[at];
    if is_open(&mut check.asking(), address)?
        || !is_open(&mut check.asking(), asked.arguments[part])?
    {
        return Ok(None);
    }
    let asked_address = luminus_checker_asking::addresses::read(&mut check.asking(), address)?;
    let (live, _) = at_class(check, asked.key(), address)?;
    let mut above = None;
    for held in live {
        let theirs = argument_of(check, held.type_, at)?;
        let held_address = luminus_checker_asking::addresses::read(&mut check.asking(), theirs)?;
        match crate::search::relation::relation(check, node, &asked_address, &held_address)? {
            crate::search::relation::Relation::Same => return Ok(Some((held, Vec::new()))),
            crate::search::relation::Relation::Inside(steps) => above = Some((held, steps)),
            crate::search::relation::Relation::Equal
            | crate::search::relation::Relation::Covers
            | crate::search::relation::Relation::Apart
            | crate::search::relation::Relation::Overlap
            | crate::search::relation::Relation::Doubt(_)
            | crate::search::relation::Relation::Other
            | crate::search::relation::Relation::Stopped(_) => {}
        }
    }
    Ok(above)
}

/// What the search answers a request of a call, with the moves it takes
/// written in front, no token taken whole by an earlier request of the
/// call among its candidates.
// tidy(waits carried): keeps: a request deferred is kept as a step on its unknown (`deferred`)
pub(crate) fn answered(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    taken: &[Held],
) -> Stopping<Answer> {
    // The keeper of a request of a call that waits: its moves kept in a
    // place, or the request where its binder is asked again.
    Ok(
        match Waited::keeping(find_among(check, node, type_, true, taken))? {
            AnswerOrWait::Answer(Found::Token(held)) => Answer::Held(held),
            AnswerOrWait::Answer(Found::Fact(value)) => Answer::Fact(value),
            AnswerOrWait::Answer(Found::AtItsStatementEnd) => {
                Answer::AtItsStatementEnd { moves: None }
            }
            AnswerOrWait::Answer(Found::Built) => Answer::Built,
            AnswerOrWait::Answer(Found::Refuted(at)) => Answer::Refuted(at),
            AnswerOrWait::Answer(Found::Deferred { held, on }) => {
                deferred(check, node, type_, Some(held), on)?
            }
            AnswerOrWait::Waits(on) => deferred(check, node, type_, None, on)?,
            AnswerOrWait::Answer(Found::Missing(_)) => {
                return Err(luminus_rules::Wrong::malformed().into());
            }
        },
    )
}

/// Whether exactly one candidate answers a request as things stand, with
/// no move: a fact, or a token of a former with no address, that one
/// candidate answers, those taken whole aside. A former with an address
/// is chosen by its address, which `answered` reads in order.
fn answered_by_one(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    taken: &[Held],
) -> Stopping<bool> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        return Ok(false);
    };
    if is_fact(&mut check.asking(), type_)? {
        return Ok(matches!(
            facts_answering(check, node, &asked)?.as_slice(),
            [_]
        ));
    }
    if asked.roles.address.is_some() || refuted_by_a_value(check)? {
        return Ok(false);
    }
    let (mut live, _) = candidates(check, asked.key())?;
    live.retain(|held| !taken.iter().any(|other| same_token(other, held)));
    Ok(answering(check, node, &asked, live)?.0.len() == 1)
}

/// Whether a value in scope is of a type no constructor of which can be
/// built, as the `Empty` after a meeting no path of which a value
/// reaches: a contradiction read in one lookup, where the search does
/// nothing, and reads no candidate, not even to count them
/// (`language/tokens.md`, Where the hypotheses contradict). O(those
/// values).
fn refuted_by_a_value(check: &mut Tokens<'_, '_>) -> Stopping<bool> {
    Ok(luminus_checker_asking::unify::never_built_here(&mut check.asking())?.is_some())
}

/// Whether a token is taken whole by a request: its former has no part.
fn taken_whole(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    held: &Held,
) -> Stopping<bool> {
    Ok(read(check, held.type_)?.is_some_and(|asked| asked.roles.part.is_none()))
}

/// Whether two tokens in hand are one.
pub(crate) fn same_token(one: &Held, other: &Held) -> bool {
    one.local == other.local && one.path == other.path
}

/// Whether an argument a request leaves open, a binder of its call given
/// last, is read by another request of the call, whose token fixes it.
fn fixed_by_another(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    type_: Value,
    others: &[Value],
) -> Stopping<bool> {
    let Some(asked) = read(check, type_)? else {
        return Ok(false);
    };
    let mut open = Vec::new();
    for &argument in &asked.arguments {
        given_last_in(check, argument, &mut open)?;
    }
    for local in open {
        for &other in others {
            if check.checker.rules.converting().names_local(other, local)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// A token split into two halves of its part, through its former's
/// instance of `Fractional` (`moves.rs`, `split`).
pub(crate) fn halved(check: &mut Tokens<'_, '_>, node: Node, held: Held) -> Stopping<(Held, Held)> {
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(part) = asked.roles.part else {
        return Err(several(check.checker, node, true, std::iter::once(&held)));
    };
    let has = asked.arguments[part];
    let half = check.checker.needed(
        Role::PartHalf,
        at_node(node),
        "several open requests at one token",
    )?;
    let half = luminus_checker_asking::library::applied(&mut check.asking(), half, &[has])?;
    split(check, node, &held, (half, half))
}

/// What the search gives a request. Where what it reads waits on an
/// unknown not solved yet, as a claim that blocks it or a decision of its
/// address, the search waits on it (`Stop::Waits`), its moves taken back
/// (`find_among`).
// tidy(keeps_wait): a wait that carries the token chosen, as Agda's `Blocked` carries its value:
// its keepers claim the token, every other reader passes it up
pub(crate) enum Found {
    /// The token, after the moves written in front.
    Token(Held),
    /// The fact (`facts.rs`).
    Fact(Value),
    /// What the request reads is not known yet, as its head: it is
    /// answered where its statement ends, by a token as it stands
    /// (`language/tokens.md`, Where the search runs). No unknown names
    /// what fixes it, so it is no wait on one.
    AtItsStatementEnd,
    /// No token answers, and its type is a tuple type or has one
    /// constructor the module may write: it is built, each `tracked`
    /// field a request (`language/tokens.md`, Building).
    Built,
    /// No token answers: where one went, where a use on the path took it.
    Missing(Option<luminus_names::names::Place>),
    /// No token answers, and the hypotheses in scope contradict: the
    /// contradiction is a value of every type (`language/syntax.md`, A
    /// branch that contradicts). Where a token's address was proved the
    /// same by no more than decided equality, it is written at that
    /// token's type, which fixes what the request leaves open as a token
    /// found does, and no token is taken.
    Refuted(Option<Value>),
    /// The token that answers, whose part the deciders cannot compare
    /// with the part asked until that unknown is solved: nothing is
    /// written, and the request waits (`waiting.rs`). A wait that carries
    /// the token chosen, as Agda's `Blocked` carries its value beside its
    /// blocker: whoever keeps the request claims that token
    /// (`found`, `answered`), and every other reader passes it up as the
    /// wait it is (`Stop::Waits`).
    Deferred { held: Held, on: Unknown },
}

/// What answers a request that waited, at the end of its statement. What
/// answers it may not be known until an unknown is solved: it waits on
/// it (`Stop::Waits`).
pub(crate) enum AnswerAtEnd {
    /// A token: the local and the fields read of it.
    Token(Local, Vec<u32>),
    /// A fact, which no use counts.
    Fact(Value),
    /// The contradiction in scope, a value of every type, with the
    /// arguments the request left open decided by it too.
    Refuted,
}

/// Answers a request that waited, at the end of its statement, where it
/// stands, with no move, the tokens `aside` no candidate: what answers
/// it, or none where it still waits.
// tidy(waits carried): passes: a request deferred at its end passes up as the checker's wait
pub(crate) fn answer_at_end(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    aside: &[Held],
) -> Stopping<Option<AnswerAtEnd>> {
    match find_among(check, node, type_, false, aside)? {
        Found::Token(held) => Ok(Some(AnswerAtEnd::Token(held.local, held.path))),
        Found::Fact(value) => Ok(Some(AnswerAtEnd::Fact(value))),
        Found::Deferred { on, .. } => Err(luminus_checker_state::checker::waits(on)),
        Found::Refuted(_) => {
            refuted_arguments(&mut check.searching(), node, type_)?;
            Ok(Some(AnswerAtEnd::Refuted))
        }
        Found::AtItsStatementEnd | Found::Built | Found::Missing(_) => Ok(None),
    }
}

/// The token that answers a request where paths meet, with the moves it
/// takes written in front: none where no token answers, and nothing is
/// built (`luminus_checker`, `meetings.rs`). The requests of one end are
/// asked as those of a call are, so a token `taken` by one asked before
/// it answers it no more. Where paths meet, what a path leaves is read
/// there, so a request there that waits is pressed (`stages.rs`,
/// `pressed`; `language/tokens.md`, A request that waits).
pub fn answer(
    check: &mut Tokens<'_, '_>,
    (node, at): (Node, crate::waits::stages::Boundary),
    type_: Value,
    (given, taken): (Option<luminus_rules::Local>, &[Held]),
) -> Stopping<Option<Held>> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        return Ok(None);
    };
    crate::waits::stages::pressed(check, at, |check| {
        let asking = HowAsked {
            moves: true,
            given,
            taken,
            meeting: true,
        };
        let found = by_head(check, node, (type_, &asked), asking);
        now_or_waits(check, found)
    })
}

/// A request answered by the tokens of its head in scope, those that are
/// no candidate of it as it is asked aside: by its address where its
/// former has one, else by its arguments. The one reader of which tokens
/// a request may take, for a call and a meeting alike.
fn by_head(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (type_, asked): (Value, &Asked),
    asking: HowAsked<'_>,
) -> Stopping<Found> {
    match asked.roles.address {
        Some(at) => by_address(check, node, (type_, asked), at, asking),
        None => {
            let (mut live, spent) = candidates(check, asked.key())?;
            live.retain(|held| asking.candidate(held));
            by_arguments(check, node, asked, live, &spent, asking.moves)
        }
    }
}

/// What a request the contradiction answered takes (`Found::Refuted`):
/// a value of the type asked, or of the type of the token whose address
/// only decided equality proved the same, bound in front. It stands for
/// the token, which no move took, and whoever asked reads it as it reads
/// a token (`language/tokens.md`, Where the hypotheses contradict). O(one
/// decided goal for each unknown its arguments hold).
pub(crate) fn refuted_token(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
) -> Stopping<Held> {
    refuted_arguments(&mut check.searching(), node, type_)?;
    match contradiction_in_front(check, node, type_)? {
        Some(local) => held_local(&mut check.checker.rules, local),
        None => Err(no_room(check.checker, node)),
    }
}

/// The token that answers a request of the type `type_` where the
/// statement in work stands, with the moves it takes written in front of
/// it; none where none answers. A request that waits keeps its moves in a
/// place in front of the statement, written once what it waits on is
/// solved (`waiting.rs`, `deferred`), and the token is the first name of
/// that place, of the type asked: the rest of the statement reads it as
/// it would the token (`language/tokens.md`, A request that waits).
// tidy(waits carried): keeps a deferred request as a step; in front of a statement where nothing
// runs, no place
pub fn found(check: &mut Tokens<'_, '_>, node: Node, type_: Value) -> Stopping<Option<Held>> {
    let typed = (type_, Some(type_));
    // The one keeper of a request of a statement that waits: its moves
    // kept in a place in front of the statement.
    let answer = match Waited::keeping(find(check, node, type_, true))? {
        AnswerOrWait::Answer(Found::Token(held)) => return Ok(Some(held)),
        AnswerOrWait::Answer(Found::Deferred { held, on }) => {
            deferred_typed(check, node, typed, Some(held), on)?
        }
        AnswerOrWait::Waits(on) => deferred_typed(check, node, typed, None, on)?,
        AnswerOrWait::Answer(Found::Refuted(at)) => {
            return refuted_token(check, node, at.unwrap_or(type_)).map(Some);
        }
        AnswerOrWait::Answer(
            Found::Fact(_) | Found::AtItsStatementEnd | Found::Built | Found::Missing(_),
        ) => {
            return Ok(None);
        }
    };
    match answer {
        Answer::Moved(token) => Ok(Some(held_local(&mut check.checker.rules, token)?)),
        // No place stands in front of a statement where nothing runs, and
        // a statement that runs has one.
        Answer::Held(_)
        | Answer::Refuted(_)
        | Answer::Fact(_)
        | Answer::AtItsStatementEnd { .. }
        | Answer::Built
        | Answer::Deferred { .. } => Err(no_room(check.checker, node)),
    }
}

/// A proof a move owes, left to the deciders where its statement ends, as
/// a binder the call of a move leaves out is (`stages.rs`): a hole of
/// `goal`, which waits there on what it reads, so a move's proof is never
/// pressed where the move is written, and which says `failing`, in the
/// section given, where it fails. O(1) beside the goal written.
pub(crate) fn owed_proof(
    check: &mut Searching<'_, '_>,
    node: Node,
    goal: Value,
    (code, section, message): (Code, &'static str, Message),
) -> Stopping<Value> {
    let goal = check.typing().as_type(goal)?;
    let (hole, typed) = luminus_checker_asking::unify::unknown_at(
        check.checker(),
        goal,
        at_node(node),
        Purpose::Hole,
    )?;
    check.searching.fails_saying(
        hole,
        luminus_checker_goals::view::Failing::Said(code, section, message),
    );
    Ok(check.typing().value(&typed)?)
}

/// What the search found, as a step that must have it where it stands
/// reads it: the token, or none; or what it waits on, which for a request
/// a claim keeps waiting is what the request that claimed waits on, the
/// unknown pressing it can fix.
// tidy(waits carried): passes: a request deferred passes up as the checker's wait
fn now_or_waits(check: &mut Tokens<'_, '_>, found: Stopping<Found>) -> Stopping<Option<Held>> {
    match Waited::keeping(found)? {
        AnswerOrWait::Answer(Found::Token(held)) => Ok(Some(held)),
        AnswerOrWait::Answer(Found::Deferred { on, .. }) => {
            Err(luminus_checker_state::checker::waits(on))
        }
        AnswerOrWait::Waits(until) => Err(luminus_checker_state::checker::waits(
            crate::waits::waiting::claim_waits_on(check, until).unwrap_or(until),
        )),
        AnswerOrWait::Answer(
            Found::Fact(_)
            | Found::AtItsStatementEnd
            | Found::Built
            | Found::Missing(_)
            | Found::Refuted(_),
        ) => Ok(None),
    }
}

/// The search: the token that answers a request, with the moves it takes
/// written in front where `moves` allows them.
pub(crate) fn find(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    moves: bool,
) -> Stopping<Found> {
    find_among(check, node, type_, moves, &[])
}

/// The search, with the tokens `taken` aside.
// tidy(forces_wait claim_read): a later request reads what an earlier one that waits takes
// (`language/tokens.md`, A request that waits)
// tidy(waits carried): passes: a deferred request passes up unchanged
pub(crate) fn find_among(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    moves: bool,
    taken: &[Held],
) -> Stopping<Found> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        if moves && buildable(check, type_)? {
            return Ok(Found::Built);
        }
        return Ok(Found::AtItsStatementEnd);
    };
    if is_fact(&mut check.asking(), type_)? {
        return match fact_found(check, node, &asked, moves)? {
            Found::Missing(_) => Err(missing(&mut check.asking(), node, None, (None, None))),
            found @ (Found::Token(_)
            | Found::Fact(_)
            | Found::AtItsStatementEnd
            | Found::Built
            | Found::Refuted(_)
            | Found::Deferred { .. }) => Ok(found),
        };
    }
    if refuted_by_a_value(check)? {
        return Ok(Found::Refuted(None));
    }
    // A token a request that waits claimed answers this one after that
    // one: this one waits.
    if blocking(check, node, &asked)?.is_some() {
        // It reads what the request before it takes, where it stands: the
        // claims are pressed here, and only one that still holds keeps
        // this request waiting, as the claim tells next.
        let pressed = crate::waits::stages::pressed(
            check,
            crate::waits::stages::Boundary::claim_read(),
            |check| claims_wait(check, false),
        );
        Waited::answered_at(pressed, Juncture::ClaimRead)?;
    }
    // Blocked by the claim, it waits on the unknown the claim ends at,
    // which the moves of the request before it fill.
    if let Some((until, _)) = blocking(check, node, &asked)? {
        return Err(luminus_checker_state::checker::waits(until));
    }
    // A decision the choice or a move rests on that reads an unknown not
    // solved yet waits on it (`reinterpreted.rs`, `valid_proof`;
    // `moves.rs`, `content_proved`): the attempt takes back the moves
    // written before it, and the wait passes up to the caller that keeps
    // the request, its moves then written whole in their place
    // (`waiting.rs`).
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let found = chosen(check, node, (type_, &asked), moves, taken)?;
        Ok(luminus_checker_state::checker::Tried::<Found, ()>::Kept(
            found,
        ))
    })?;
    match tried {
        luminus_checker_state::checker::Tried::Kept(found) => Ok(found),
        luminus_checker_state::checker::Tried::GivenUp(()) => {
            Err(luminus_rules::Wrong::malformed().into())
        }
    }
}

/// The token the search chooses for a request no claim blocks, with the
/// moves it takes written in front where `moves` allows them, no token in
/// `taken` among its candidates.
// tidy(waits carried): passes: a deferred request passes up unchanged
fn chosen(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (type_, asked): (Value, &Asked),
    moves: bool,
    taken: &[Held],
) -> Stopping<Found> {
    let asking = HowAsked {
        moves,
        given: None,
        taken,
        meeting: false,
    };
    let answer = |check: &mut Tokens<'_, '_>| by_head(check, node, (type_, asked), asking);
    let mut found = answer(check)?;
    // A token in the content of an access in scope is reached by cutting
    // the access (`language/tokens.md`, Opening), one cut at a time.
    while moves && matches!(found, Found::Missing(_)) && opened_content(check, node, &asked.head)? {
        found = answer(check)?;
    }
    // So is a token in a field of a `tracked` value whose type leaves one
    // constructor, by taking the value apart.
    while moves && matches!(found, Found::Missing(_)) && opened_alone(check, node, &asked.head)? {
        found = answer(check)?;
    }
    let found = match found {
        // None answers: a value the module may build is built.
        Found::Missing(_) if moves && buildable(check, type_)? => Found::Built,
        Found::Missing(_) if contradicts(check, node)? => Found::Refuted(None),
        // A value in scope would answer it where its constructor is
        // visible: it is its module's to open (`language/tokens.md`,
        // Opening).
        Found::Missing(_) if moves && held_where_hidden(check, &asked.head)? => {
            return Err(check.checker.error_found_by(
                Code::TokensOpenedOutsideModule,
                "tokens.md#the-search-for-tokens",
                at_node(node),
                Message::new(
                    "a value in scope holds a token this asks, and its constructor is not visible here: its module opens it, by a function it exports",
                ),
            ));
        }
        Found::Missing(went) => {
            let (live, _) = candidates(check, asked.key())?;
            // A candidate whose type holds a part a call of a loop opened,
            // where a step waited on that part (`language/values.md`,
            // `loop`, What is written).
            let mut opened = None;
            for held in &live {
                opened = luminus_checker_asking::heads::opened_at(&mut check.asking(), held.type_)?;
                if opened.is_some() {
                    break;
                }
            }
            let request = luminus_checker_report::printer::printed(check.checker, type_);
            let read: Vec<Named> = live
                .iter()
                .map(|held| {
                    let type_ = luminus_checker_report::printer::printed(check.checker, held.type_);
                    // A token a move made has no name: its type names it.
                    match named(check.checker, held) {
                        unnamed if unnamed == "`_`" => Named::Text(format!("`{type_}`")),
                        name => Named::Text(format!("{name}: `{type_}`")),
                    }
                })
                .collect();
            return Err(missing(
                &mut check.asking(),
                node,
                Some((request, read, asked.head.clone())),
                (went, opened),
            ));
        }
        found @ (Found::Token(_)
        | Found::Fact(_)
        | Found::AtItsStatementEnd
        | Found::Built
        | Found::Refuted(_)
        | Found::Deferred { .. }) => found,
    };
    if moves && matches!(found, Found::Refuted(_)) {
        refuted_in_front(check, node)?;
    }
    Ok(found)
}

/// The way back up from the driver of a call and the driver of stages
/// to the search, set where this crate's part is made (`view.rs`,
/// `SearchAbove`).
const SEARCH_ABOVE: crate::view::SearchAbove = crate::view::SearchAbove {
    call: search_call,
    token: stage::token,
};

impl crate::view::TokensKept<'_> {
    /// What the search for tokens keeps over a block, empty, with the way
    /// back up to the search.
    pub fn new() -> Self {
        Self::with_search_above(SEARCH_ABOVE)
    }
}

impl Default for crate::view::TokensKept<'_> {
    fn default() -> Self {
        Self::new()
    }
}
