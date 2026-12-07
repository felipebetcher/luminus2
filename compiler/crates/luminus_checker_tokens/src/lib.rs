//! The search for tokens (`language/tokens.md`, The search for tokens).
//!
//! **Where it runs.** A call whose binders it leaves out are a token of
//! one value or a fact (`facts.rs`), and the binders its type reads,
//! gives them last
//! (`luminus_rules`, `Asking::answer_last`, `Check::given_last`): the rule
//! walks the other arguments first, then answers that they are walked
//! (`CallStep::OthersWalked`), where the search runs and writes its moves
//! in front, and then asks each binder given last again. So what a call bound in front gave
//! back is in scope, the token found is a variable written where its
//! binder stood, and the binders its request leaves open are made after
//! the moves, so a move that gives a new value, as `thaw` its part, is in
//! their scope. A request that mentions, in any argument, an unknown that
//! is no open argument of its call, neither a binder it gives last nor
//! what the value it made for one it leaves out holds open
//! (`CallInWork`, `left_out`),
//! waits as an unknown for the end of its statement
//! (`luminus_checker_asking`, `token_requests.rs`,
//! `waits_for_its_statement`; `stages.rs`, `token`), where only a token
//! as it stands answers it. A request whose part the deciders
//! cannot compare yet waits with its token, its moves reserved in front
//! and written once what it waited on is solved (`waiting.rs`).
//!
//! **A request** is the type of the binder: a head and its arguments
//! (`Head`, `luminus_checker_asking`, `token_requests.rs`, `headed`). The head is what the type reduces to:
//! a declared former, or a value that does not reduce, a type variable
//! `P`, a spine such as `A.Owned` of a key record `A`, or a `match` that
//! waits on a variable, the arguments being those of its last call; one
//! that opens to such a `match` through a call of a definition,
//! `May(waits, thread)`, is that definition with the call's arguments. A
//! request that waits on an unknown waits for the end of its statement,
//! and one no token answers there is LUS2002 (`stages.rs`, `unanswered`). The search reads three of them by their
//! type in the type of the head, a former's declaration or the type of
//! the spine, with no list of names: the first of type `Pointer(_)` is
//! the address, one of type `Part` the part, one of type `Content(_)` the
//! content. So `Access`, `Allocation`, `Frozen`, `Seen` and `A.Owned` are
//! chosen by their address, and `Stake` by all its arguments. A binder
//! whose type is not known where the call is read, as `inside: P` with
//! `P` fixed by a later argument, is given last too, and searched for
//! where the other arguments ended if its type is then a token's
//! (`requests`). One whose type is headed by a binder the same call gives
//! last, as `give: Give` beside `trade: Trade(Give, Get)`, is not known
//! there either: it waits for the end of its statement, where the token
//! that fixes the binder is written.
//!
//! **Candidates** are the tokens of the scope whose type has that head,
//! each a local or a field at any depth of one held `tracked`
//! (`Check::held_local`, so a field of a value held `tracked` of a
//! `ghost type` is one; `luminus_checker_asking`, `unify.rs`, `Hypotheses`), that no use on the
//! path to here spent
//! (`Check::spent`). A local bound to a value is read through its value.
//!
//! **The answer.** Where the former has an address, the address chooses,
//! unless it is open, as a binder the call leaves out: then it is an open
//! argument as any other, and the candidates that answer must stand at
//! one address (`address.rs`, `at_open_address`). Otherwise
//! each candidate's is the same as the one asked, by conversion then by
//! decided equality, apart, or neither. A budget passed on any candidate
//! keeps the request from being answered (LUS9002); otherwise the pieces
//! proved the same answer, each cast to the address asked, and where none
//! is, one whose decision waits on an unknown makes the request wait for
//! it (`waiting.rs`), one neither the same nor apart is LUS4008, and none
//! at all LUS4018.
//! Where the request fixes its part and exactly one piece at the address
//! holds it, that piece answers alone; otherwise the pieces are joined
//! first, so one token at most answers for an address, and the part
//! asked is then split off it. A former with
//! no address is answered by the one candidate whose arguments the
//! request fixes are proved the same (`same_argument`) and whose
//! arguments it leaves open, wholly or in part, match them as one pattern
//! (`matching`), and several are LUS4020; the unifier then fixes what
//! was open where the token is written at its binder. An argument at a
//! log that the request leaves open as `join(t, u)` is answered by the
//! entries of the candidate's taken `t` off (`luminus_checker_asking`, `log_entries.rs`): the
//! candidate is cast along what the laws show, and what stands in the
//! place of `u` is given the entries, which no comparison of the two
//! indices would fix (`found_for_last`); a candidate whose index does not
//! hold `t` is LUS2001. Every argument a request fixes is compared so, and a token
//! proved the same that does not convert is cast to the request. A
//! content the address chose that is not proved the same is LUS3002. In
//! one call the requests one candidate answers are taken first; then the
//! requests at an address that fix their part take it, and those that
//! leave it open share the token that covers their addresses, a half
//! each, before any move is written (`search_call`, `shared`). Where no
//! token answers and the scope contradicts, the contradiction answers
//! (`Found::Refuted`), and so where a token is in doubt or an address is
//! proved the same by no more than decided equality, which proves any two
//! one there (`language/tokens.md`, Where the hypotheses contradict): no
//! token is taken, and the answer is written at the type of such a token,
//! which fixes what the request leaves open. The contradiction is then
//! left in scope, a statement of `Empty` in front of the statement
//! (`refuted_in_front`), so what follows, in whatever part it stands,
//! reads it in one lookup. A content
//! `.Uninitialized` asked of one of class `free` is forgotten first, and
//! of one used once is LUS4006. Where no access answers a request that
//! leaves its part open, a fact at the address does, of the former the
//! instance of `Freezable` at the request's former names: `thaw` gives an
//! access of some part, and `freeze` takes back what the call gave back
//! where the path closes the scope the thaw stands in (`frozen.rs`). A
//! token with a part, with an address or none, is taken by part of the
//! pieces that answer it (`taken`).
//!
//! **Where the address is read.** An address is read as a root and steps
//! (`luminus_checker_asking`, `addresses.rs`). The candidates at the roots of the class of the
//! address asked answer first, each through the equations in scope that
//! define a root; where none of those answers, every other does. A token
//! above the address asked is cut down to it a step at a time, and pieces
//! below it are mended where their shell is at it, each piece found at its
//! own address (`pieces.rs`; `cut_down`, `mended_at`), or, of an array,
//! where they tile it in order of address (`sliced.rs`, `mended`). A cell
//! a binder of the call asks empty, `content_at(cells, i) ==
//! .Uninitialized`, of a token found, is forgotten first
//! (`emptied_first`). An address that waits on a `match`, as it stands,
//! through an equation in scope or through a token's, is answered under
//! each constructor of the scrutinee, and what the cases find is taken
//! apart in front by a `match` the search writes (`cases.rs`). A token in the
//! content of an access in scope is reached by cutting the access
//! (`opened_content`), and one in a field of a `tracked` value whose type
//! leaves one constructor by its indices by taking the value apart in
//! front (`opened_alone`). A request no token answers is built where its
//! type is a tuple type or leaves one constructor that can be built
//! (`buildable`, `Check::alone`).
//!
//! **Moves.** Each thing the search does to a token is a call through the
//! instance of a trait of `memory.lus` at its former (`Fractional`,
//! `Forgettable`, `Freezable`), bound in front of the statement
//! (`moves.rs`), given each token it moves by its name, so the rules
//! count and types it as any call.
//!
//! **Loops and join points.** A loop and a join point are handed every
//! token the search could take inside (`luminus_checker`, `handed.rs`, `handed_locals`, never
//! the mark of a cell). At a call of a loop, a token a use on the path
//! spent is asked of the search, as a call asks one it leaves out
//! (`carried_operand`), and its exits meet as the ends of a `match` do
//! (`luminus_checker`, `meetings.rs`), so every token it carries comes back out of it but one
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
//!
//! tidy(scope token_roles): the search for tokens
//!
//! tidy(scope ends): the checker, whose every walk ends

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_conversion`, `weak_head.rs`).
// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

use crate::view::TokensKept;
use luminus_checker_asking::view::AskingKept;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_search::view::HoldsSearching;
use luminus_checker_search::view::Searching;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Answered as _, Reading as _};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::members::Members;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_reduced::Node;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::terms::Unknown;
use luminus_rules::{Budget, Fresh, Local, Typed, Value};

use crate::view::Tokens;
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::token_requests::*;
use luminus_checker_asking::token_requests::{Head, given_last_in};
use luminus_checker_asking::token_requests::{address_of, is_open, matching, token_head};
use luminus_checker_asking::unify::is_fact;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::unknowns::Purpose;
use luminus_names::role_table::Role;

pub mod address;
pub mod called;
mod cases;
pub mod checked;
mod divided;
pub(crate) mod errors;
mod facts;
pub(crate) mod frozen;
pub use frozen::Thawed;
pub mod fuel;
pub mod in_front;
mod mend;
pub mod motives;
pub mod moves;
pub mod pieces;
pub mod proof_casts;
mod reinterpreted;
pub(crate) mod relation;
pub mod request;
mod sliced;
pub mod stages;
pub mod view;
mod viewed;
pub mod waiting;

use crate::errors::*;
use address::*;
use cases::*;
use facts::*;
use frozen::*;
use mend::*;
use moves::*;
use request::*;
use viewed::*;
use waiting::*;

use crate::errors::no_room;
pub(crate) use facts::fact;
pub(crate) use moves::{held_local, token_walked, value_operand, written};
pub(crate) use request::{Proved, prove};

/// The head of the former that plays a role of the library.
/// A role offered: none where the run plays none, and no token is of it.
fn role_head(check: &mut Members<'_>, role: Role) -> Option<Head> {
    let played = check.offered(role)?;
    Some(Head::former(played.block(), played.member()))
}

/// How a request is asked: whether moves may be written in front of its
/// statement, the local a meeting is given and does not search for, the
/// tokens the requests of its call answered before it took, which none
/// answers again, and whether it is a meeting's, where what each path
/// leaves is compared by `luminus_checker`, `meetings.rs` and the content asked chooses
/// nothing.
#[derive(Clone, Copy)]
pub(crate) struct HowAsked<'t> {
    pub(crate) moves: bool,
    pub(crate) given: Option<Local>,
    pub(crate) taken: &'t [Held],
    pub(crate) meeting: bool,
}

impl HowAsked<'_> {
    /// Whether a token in hand is a candidate of the request.
    pub(crate) fn candidate(&self, held: &Held) -> bool {
        Some(held.local) != self.given && !self.taken.iter().any(|other| same_token(other, held))
    }
}

/// A token a use on the path spent, with where.
pub(crate) type Spent = (Held, Option<luminus_names::names::Place>);

/// A call whose arguments are walked (`checked.rs`, `driven`): which of its
/// binders are given last, the variables that stand for those given so
/// far, the tokens asked among them with their types and marks where
/// they were first asked, the values it made for the other binders it
/// leaves out, and what the search found for them, once it ran, before
/// any binder given last is asked again.
pub(crate) struct CallInWork {
    pub(crate) last: Vec<bool>,
    /// The value made for each binder the call leaves out and does not
    /// give last (`called.rs`, `left_out`), an unknown when made: what
    /// it holds open where the search runs, the unknown or those it was
    /// solved or pruned to, is an open argument of the call, which a
    /// request of it may mention (`language/tokens.md`, Where the search
    /// runs).
    pub(crate) left_out: Vec<Value>,
    /// The values the search found for binders given last that it does
    /// not fix by the token it writes: the entries of a log
    /// (`luminus_checker_asking`, `log_entries.rs`), by the variable that stands for the binder.
    pub(crate) entries: Vec<(Value, Value)>,
    pub(crate) asked: Vec<(usize, Value, Option<luminus_rules::terms::Class>)>,
    /// The cells its binders given last ask empty: the content and the
    /// index of each `content_at(cells, i) == .Uninitialized`.
    pub(crate) emptied: Vec<(Value, Value)>,
    pub(crate) found: Option<Vec<(usize, Answer)>>,
}

impl CallInWork {
    /// A call that gives last the binders `last` says.
    pub(crate) fn new(last: Vec<bool>) -> Self {
        Self {
            last,
            left_out: Vec::new(),
            entries: Vec::new(),
            asked: Vec::new(),
            emptied: Vec::new(),
            found: None,
        }
    }
}

/// What the search found for a binder given last. Its wait, `Deferred`,
/// carries the token chosen, which the call keeps where its binder is
/// asked again (`waiting.rs`, `deferred_here`), as `Found::Deferred` does.
#[derive(Clone)]
// tidy(keeps_wait): a request deferred with the token it chose, which the call keeps where its
// binder is asked again (`waiting.rs`, `deferred_here`)
pub(crate) enum Answer {
    Held(Held),
    /// None, in a scope that contradicts: the contradiction answers, at
    /// the type of a token whose address only decided equality proved the
    /// same where there is one (`Found::Refuted`).
    Refuted(Option<Value>),
    /// A fact, copied: no use is counted of it.
    Fact(Value),
    /// Left to the end of its statement (`Found::AtItsStatementEnd`),
    /// with the place kept for its moves where it has one (`waiting.rs`,
    /// `left_to_a_default`).
    AtItsStatementEnd {
        moves: Option<luminus_checker_state::unknowns::PlaceOfMoves>,
    },
    Built,
    /// The request waits, its moves in the place kept for them in front:
    /// the first name of the place, the token (`waiting.rs`).
    Moved(Local),
    /// The request waits where nothing runs, on the token it chose: kept
    /// with no place where its binder is asked again, and answered as it
    /// stands once that unknown is solved (`waiting.rs`, `deferred_here`).
    Deferred {
        held: Held,
        on: Unknown,
    },
}

/// Which binders of a call a driver gives last, knowing which it leaves
/// out and which written entries wait for their type
/// (`called::waits_for_its_type`): the tokens of one value among them,
/// the facts, the entries whose type is a binder left out, and the
/// binders their types read (`luminus_rules`, `Check::given_last`). None
/// where none is left out.
pub fn given_last(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    telescope: &luminus_rules::Telescope,
    left_out: &[bool],
    waits_for_its_type: &[bool],
) -> Stopping<Vec<bool>> {
    if !left_out.contains(&true) {
        return Ok(Vec::new());
    }
    let asking = check
        .typing()
        .given_last(telescope, left_out, waits_for_its_type)?;
    let mut searched: Vec<usize> = Vec::new();
    for (position, type_) in asking.asked() {
        if is_fact(&mut check.asking(), type_)? {
            searched.push(position);
        }
    }
    Ok(asking
        .answer(&mut check.typing(), &searched)?
        .unwrap_or_default())
}

/// The variable that stands for a binder the call in work gives last,
/// until the rule asks it again.
pub(crate) fn stands_for(
    check: &mut AskingKept<'_>,
    position: usize,
    variable: luminus_rules::Local,
) {
    check.stands_for(position, variable);
}

/// Notes the value the search found for what a variable that stands for
/// a binder given last stands in: the entries of a log, which the binder
/// is given where it is asked again (`answered_last`). Nothing where the
/// value stands for no binder given last.
pub(crate) fn found_for_last(
    check: &mut Tokens<'_, '_>,
    variable: Value,
    value: Value,
) -> Stopping<()> {
    let variable = check.checker.rules.converting().force(variable)?;
    if check
        .asking
        .innermost_given_last()
        .iter()
        .any(|(_, standing)| Value::from(*standing) == variable)
    {
        check.tokens.frames.change_last::<CallInWork, ()>(|call| {
            call.entries.push((variable, value));
            (
                (),
                Box::new(|call| {
                    call.entries.pop();
                }),
            )
        });
    }
    Ok(())
}

/// Whether a value names, anywhere in it, a variable that stands for a
/// binder given last of a call in work (`given_last_in`): what is bound
/// after the statement of the call begins, which nothing written in front
/// of that statement may name. O(the calls in work and what they give
/// last, each a walk of the value).
pub(crate) fn names_given_last(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    value: Value,
) -> Stopping<bool> {
    let mut last = Vec::new();
    given_last_in(check, value, &mut last)?;
    Ok(!last.is_empty())
}

/// Whether the call in work gives a binder last.
pub fn goes_last(check: &Tokens<'_, '_>, position: usize) -> bool {
    check
        .tokens
        .frames
        .last::<CallInWork>()
        .and_then(|call| call.last.get(position))
        .copied()
        .unwrap_or(false)
}

/// Notes a token the call in work gives last, with its type and mark
/// where it is first asked: one held `tracked`, a fact, or one whose type
/// is not known there, as `inside: P` with `P` fixed by a later argument,
/// which the search reads once the other arguments are walked.
pub(crate) fn asked_last(
    check: &mut TokensKept<'_>,
    position: usize,
    type_: Value,
    mark: Option<luminus_rules::terms::Class>,
) {
    check.frames.change_last::<CallInWork, ()>(|call| {
        call.asked.push((position, type_, mark));
        (
            (),
            Box::new(|call| {
                call.asked.pop();
            }),
        )
    });
}

/// Notes the value made for a binder the call in work leaves out and
/// does not give last.
pub(crate) fn made_for_left_out(check: &mut TokensKept<'_>, value: Value) {
    check.frames.change_last::<CallInWork, ()>(|call| {
        call.left_out.push(value);
        (
            (),
            Box::new(|call| {
                call.left_out.pop();
            }),
        )
    });
}

/// Notes a binder the call in work gives last whose type asks a cell
/// empty, `content_at(cells, i) == .Uninitialized` in either order
/// (`language/memory.md`, Forgetting): the search forgets that cell of the
/// token it finds for `cells` (`search_call`). Any other type notes
/// nothing. O(1) beside reading the type.
// tidy(waits stop_waits): a type not known yet asks no cell empty here, as before it is read: the
// search reads the type where it runs
pub(crate) fn asked_empty(check: &mut Tokens<'_, '_>, type_: Value) -> Stopping<()> {
    // A type not known yet notes nothing, as before it is read.
    let cell = match cell_asked_empty(&mut check.asking(), type_) {
        Ok(cell) => cell,
        Err(Stop::Waits(_)) => None,
        Err(stop) => return Err(stop),
    };
    let Some(cell) = cell else {
        return Ok(());
    };
    check.tokens.frames.change_last::<CallInWork, ()>(|call| {
        call.emptied.push(cell);
        (
            (),
            Box::new(|call| {
                call.emptied.pop();
            }),
        )
    });
    Ok(())
}

/// The content and the index of the cell an equation asks empty.
fn cell_asked_empty(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    type_: Value,
) -> Stopping<Option<(Value, Value)>> {
    let Some([_, left, right]) = check.checker.rules.converting().equal_sides(type_)? else {
        return Ok(None);
    };
    for (read, empty) in [(left, right), (right, left)] {
        if !matches!(
            luminus_checker_asking::heads::content_value(
                check,
                luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                empty
            )?,
            Some(None)
        ) {
            continue;
        }
        if let Some(call) = luminus_checker_asking::library::library_call(
            check,
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            read,
            &[Role::ContentAt],
        )? && let [_, cells, index] = call[..]
        {
            return Ok(Some((cells, index)));
        }
    }
    Ok(None)
}

/// Whether a request of a call waits for the end of its statement
/// (`requests`).
#[derive(Clone)]
enum Left {
    /// It is searched where its call stands.
    No,
    /// It waits for the end of its statement.
    ToItsStatementEnd,
    /// It waits for the end of its statement, and its type holds a binder
    /// of a call left out whose default is not given yet: where no token
    /// as it stands answers it there, the defaults are given, and it is
    /// answered with its moves once each binder of them its answer reads
    /// is fixed (`waiting.rs`, `left_to_a_default`). Those binders, the
    /// first one its type holds (`defaults_read`).
    ToADefault(Vec<Unknown>),
}

/// The requests of the call in work, where the search runs: those noted
/// whose type is held `tracked` or is a fact, or is still not known, in
/// which case the request waits, unsearched: a binder is a request only
/// once its type is a token's (`language/tokens.md`, Where the search
/// runs). One whose type turned out to hold no token is left to its
/// driver. Each with whether it waits so.
// tidy(waits stop_waits): a binder whose class waits is a request that waits for it
fn requests(check: &mut Tokens<'_, '_>) -> Stopping<Vec<(usize, Value, Left)>> {
    let Some(call) = check.tokens.frames.last::<CallInWork>() else {
        return Ok(Vec::new());
    };
    let noted = call.asked.clone();
    let made = call.left_out.clone();
    // The unknowns that stand for the binders the call leaves out, as
    // they stand now.
    let mut left_out = Vec::new();
    for value in made {
        left_out.extend(check.checker.rules.converting().unknowns_left(value)?);
    }
    let mut asked = Vec::with_capacity(noted.len());
    for (position, type_, mark) in noted {
        // One whose class waits is a request that waits for it.
        match check
            .checker
            .rules
            .converting()
            .held(mark, type_, luminus_rules::Held::Linear)
            .decided()
        {
            // One that mentions an unknown that is no open argument of the
            // call, or whose head is a binder the call leaves open, waits
            // for the end of its statement.
            Ok(Ok(luminus_rules::Held::Tracked)) => {
                let left = match luminus_checker_asking::token_requests::waits_for_its_statement(
                    &mut check.asking(),
                    type_,
                    &left_out,
                )? {
                    false => Left::No,
                    true => match defaults_read(&mut check.asking(), type_, &left_out)? {
                        binders if binders.is_empty() => Left::ToItsStatementEnd,
                        binders => Left::ToADefault(binders),
                    },
                };
                asked.push((position, type_, left));
            }
            Err(Stop::Waits(_)) => asked.push((position, type_, Left::ToItsStatementEnd)),
            Err(stop @ Stop::Reported) => return Err(stop),
            _ if is_fact(&mut check.asking(), type_)? => asked.push((position, type_, Left::No)),
            _ => {}
        }
    }
    Ok(asked)
}

/// The binders of a call left out whose default is not given yet, their
/// statement in work, that the answer of a request reads, none of
/// `left_out`, the open arguments of its own call: those its type holds,
/// and, where its type holds one, those the type of a token in scope
/// with its head holds, which its answer may take or mend, and those the
/// type of a shell in scope holds, which its mend reads to know the
/// family it gives back (`mend.rs`, `mended_at`). Each once, those of its
/// type first. Where its statement ends, the request is
/// answered with its moves once all of them are fixed (`language/tokens.md`,
/// Where the search runs, A request that waits): a default given and its
/// moves taken up before the next one is given would wait again inside
/// their place. O(the unknowns those types hold times `left_out`, and the
/// tokens in scope).
fn defaults_read(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    type_: Value,
    left_out: &[Unknown],
) -> Stopping<Vec<Unknown>> {
    let mut found = Vec::new();
    defaults_held(check.checker, type_, left_out, &mut found)?;
    if found.is_empty() {
        return Ok(found);
    }
    if let Some(asked) = read(check, type_)? {
        let shell = role_head(&mut check.checker.members, Role::Shell);
        for (_, held) in luminus_checker_asking::unify::live_held(check)? {
            if read(check, held.type_)?.is_some_and(|theirs| {
                theirs.head == asked.head || Some(&theirs.head) == shell.as_ref()
            }) {
                defaults_held(check.checker, held.type_, left_out, &mut found)?;
            }
        }
    }
    Ok(found)
}

/// Adds to `found` the binders of a call left out whose default is not
/// given yet, their statement in work, that `type_` holds, none of
/// `left_out`, each once. O(the unknowns the type holds times `left_out`
/// and `found`).
fn defaults_held(
    check: &mut Checker<'_>,
    type_: Value,
    left_out: &[Unknown],
    found: &mut Vec<Unknown>,
) -> Stopping<()> {
    for unknown in check.rules.converting().unknowns_left(type_)? {
        if left_out.contains(&unknown) || found.contains(&unknown) {
            continue;
        }
        let unknowns = luminus_checker_state::checker::unknowns(check);
        let defaulted = unknowns.get(unknown).is_some_and(|entry| {
            matches!(
                entry.role,
                Purpose::Binder {
                    default: Some(_),
                    ..
                }
            )
        });
        if defaulted && unknowns.unsettled_holds(unknown) {
            found.push(unknown);
        }
    }
    Ok(())
}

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
// tidy(waits stop_waits): a request whose count of candidates waits is not known to be answered by
// one: it is answered in turn with the rest, where its own search waits (`answered`)
pub(crate) fn search_call(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<()> {
    if check.tokens.frames.last::<CallInWork>().is_none() {
        return Ok(());
    }
    let requested = requests(check)?;
    let mut answers: Vec<Option<Answer>> = Vec::with_capacity(requested.len());
    for (_, type_, left) in &requested {
        answers.push(match left {
            Left::No => None,
            Left::ToItsStatementEnd => Some(Answer::AtItsStatementEnd { moves: None }),
            Left::ToADefault(binders) => Some(waiting::left_to_a_default(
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
            let by_one = match answered_by_one(check, node, type_, &taken) {
                Err(Stop::Waits(_)) => false,
                by_one => by_one?,
            };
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
// tidy(waits stop_waits): a request whose source waits is kept, its moves in a place, and answered
// once that is solved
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
        match source_of(check, node, type_) {
            Ok(Some((held, steps))) => sources.push((index, held, steps)),
            Ok(None) => {}
            // Whether a token at its address is its source waits: the
            // request waits, its moves kept in a place, and is answered
            // once that is solved (`deferred`).
            Err(Stop::Waits(on)) => answers[index] = Some(deferred(check, node, type_, None, on)?),
            Err(stop) => return Err(stop),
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
                        moves::Taken::Held(held) => held,
                        // A share is taken where its group stands, and
                        // waits for nothing: what waits is not empty yet.
                        moves::Taken::Waits { held, .. } => {
                            moves::forgotten(check, node, held, true)?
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
        match crate::relation::relation(check, node, &asked_address, &held_address)? {
            crate::relation::Relation::Same => return Ok(Some((held, Vec::new()))),
            crate::relation::Relation::Inside(steps) => above = Some((held, steps)),
            crate::relation::Relation::Equal
            | crate::relation::Relation::Covers
            | crate::relation::Relation::Apart
            | crate::relation::Relation::Overlap
            | crate::relation::Relation::Doubt(_)
            | crate::relation::Relation::Other
            | crate::relation::Relation::Stopped(_) => {}
        }
    }
    Ok(above)
}

/// What the search answers a request of a call, with the moves it takes
/// written in front, no token taken whole by an earlier request of the
/// call among its candidates.
// tidy(waits stop_waits): the keeper of a request of a call: its moves kept in a place, or the
// request where its binder is asked again
fn answered(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    taken: &[Held],
) -> Stopping<Answer> {
    // The keeper of a request of a call that waits: its moves kept in a
    // place, or the request where its binder is asked again.
    Ok(match find_among(check, node, type_, true, taken) {
        Ok(Found::Token(held)) => Answer::Held(held),
        Ok(Found::Fact(value)) => Answer::Fact(value),
        Ok(Found::AtItsStatementEnd) => Answer::AtItsStatementEnd { moves: None },
        Ok(Found::Built) => Answer::Built,
        Ok(Found::Refuted(at)) => Answer::Refuted(at),
        Ok(Found::Deferred { held, on }) => deferred(check, node, type_, Some(held), on)?,
        Err(Stop::Waits(on)) => deferred(check, node, type_, None, on)?,
        Ok(Found::Missing(_)) => return Err(luminus_rules::Wrong::malformed().into()),
        Err(stop) => return Err(stop),
    })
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
    if asked.roles.address.is_some() {
        return Ok(false);
    }
    let (mut live, _) = candidates(check, asked.key())?;
    live.retain(|held| !taken.iter().any(|other| same_token(other, held)));
    Ok(answering(check, node, &asked, live)?.0.len() == 1)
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
    (node, at): (Node, crate::stages::Boundary),
    type_: Value,
    (given, taken): (Option<luminus_rules::Local>, &[Held]),
) -> Stopping<Option<Held>> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        return Ok(None);
    };
    crate::stages::pressed(check, at, |check| {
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

/// The token that answers a request of the type `type_` where the
/// statement in work stands, with the moves it takes written in front of
/// it; none where none answers. A request that waits keeps its moves in a
/// place in front of the statement, written once what it waits on is
/// solved (`waiting.rs`, `deferred`), and the token is the first name of
/// that place, of the type asked: the rest of the statement reads it as
/// it would the token (`language/tokens.md`, A request that waits).
// tidy(waits stop_waits): the keeper of a request of a statement: its moves kept in a place in
// front of the statement
pub fn found(check: &mut Tokens<'_, '_>, node: Node, type_: Value) -> Stopping<Option<Held>> {
    let typed = (type_, Some(type_));
    // The one keeper of a request of a statement that waits: its moves
    // kept in a place in front of the statement.
    let answer = match find(check, node, type_, true) {
        Ok(Found::Token(held)) => return Ok(Some(held)),
        Ok(Found::Deferred { held, on }) => deferred_typed(check, node, typed, Some(held), on)?,
        Err(Stop::Waits(on)) => deferred_typed(check, node, typed, None, on)?,
        // The contradiction answers: a value of the type asked, or of the
        // type of the token whose address only decided equality proved
        // the same. It stands for the token, which no move took, and
        // whoever asked reads it as it reads a token (`language/tokens.md`,
        // Where the hypotheses contradict).
        Ok(Found::Refuted(at)) => {
            let type_ = at.unwrap_or(type_);
            refuted_arguments(&mut check.searching(), node, type_)?;
            return match contradiction_in_front(check, node, type_)? {
                Some(local) => held_local(&mut check.checker.rules, local).map(Some),
                None => Err(no_room(check.checker, node)),
            };
        }
        Ok(Found::Fact(_) | Found::AtItsStatementEnd | Found::Built | Found::Missing(_)) => {
            return Ok(None);
        }
        Err(stop) => return Err(stop),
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
        luminus_checker_search::report::Failing::Said(code, section, message),
    );
    Ok(check.typing().value(&typed)?)
}

/// What the search found, as a step that must have it where it stands
/// reads it: the token, or none; or what it waits on, which for a request
/// a claim keeps waiting is what the request that claimed waits on, the
/// unknown pressing it can fix.
// tidy(waits stop_waits): a request blocked by a claim waits on what the claim's request waits on,
// the unknown pressing can fix
fn now_or_waits(check: &mut Tokens<'_, '_>, found: Stopping<Found>) -> Stopping<Option<Held>> {
    match found {
        Ok(Found::Token(held)) => Ok(Some(held)),
        Ok(Found::Deferred { on, .. }) => Err(luminus_checker_state::checker::waits(on)),
        Err(Stop::Waits(until)) => Err(luminus_checker_state::checker::waits(
            crate::waiting::claim_waits_on(check, until).unwrap_or(until),
        )),
        Ok(
            Found::Fact(_)
            | Found::AtItsStatementEnd
            | Found::Built
            | Found::Missing(_)
            | Found::Refuted(_),
        ) => Ok(None),
        Err(stop) => Err(stop),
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
// tidy(waits stop_waits): a later request presses the claim it reads, and waits for it only where
// that fixes nothing (`language/tokens.md`, A request that waits)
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
            Found::Missing(_) => Err(missing(&mut check.asking(), node, None, None)),
            found @ (Found::Token(_)
            | Found::Fact(_)
            | Found::AtItsStatementEnd
            | Found::Built
            | Found::Refuted(_)
            | Found::Deferred { .. }) => Ok(found),
        };
    }
    // A value in scope of a type no constructor of which can be built, as
    // the `Empty` after a meeting no path of which a value reaches, is a
    // contradiction read in one lookup: the search does nothing there
    // (`language/tokens.md`, Where the hypotheses contradict).
    if luminus_checker_asking::unify::never_built_here(&mut check.asking())?.is_some() {
        return Ok(Found::Refuted(None));
    }
    // A token a request that waits claimed answers this one after that
    // one: this one waits.
    if blocking(check, node, &asked)?.is_some() {
        // It reads what the request before it takes, where it stands: the
        // claims are pressed here, and only one that still holds keeps
        // this request waiting, as the claim tells next.
        let pressed =
            crate::stages::pressed(check, crate::stages::Boundary::claim_read(), |check| {
                claims_wait(check, false)
            });
        match pressed {
            Ok(()) | Err(Stop::Waits(_)) => {}
            Err(stop) => return Err(stop),
        }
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
                went,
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

/// The contradiction that answered a request, left in scope: a statement
/// of `Empty` it decides, bound in front of the statement in work. So the
/// statement and all that follows it in its sequence, at any depth (a
/// block, a branch, a body, the end of each), hold a value of a type no
/// constructor of which can be built, which every later request and every
/// end reads in one lookup (`unify::never_built_here`) and the rules'
/// count reads as a path that has ended (`language/tokens.md`, Where the
/// hypotheses contradict). Nothing is bound where no front takes a
/// statement, or where the contradiction is not decided yet: each later
/// asker then proves it again. O(one decided goal).
fn refuted_in_front(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<()> {
    let Some(empty) =
        luminus_checker_asking::library::offered_applied(&mut check.asking(), Role::Empty, &[])?
    else {
        return Ok(());
    };
    contradiction_in_front(check, node, empty)?;
    Ok(())
}

/// A value of `type_` the contradiction in scope decides, bound in front
/// of the statement in work: the local, none where no front takes a
/// statement or the contradiction is not decided there. O(one decided
/// goal).
// tidy(decides write_in_front): the contradiction that answered a request, bound in front: a
// statement of `Empty` so that what follows reads it in one lookup, and the token a start cuts, of
// the type asked
fn contradiction_in_front(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
) -> Stopping<Option<Local>> {
    use luminus_checker_state::checker::Tried;
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Ok(None);
    };
    let mut kept = None;
    luminus_checker_state::checker::attempt(check, |check| {
        let mut decided = false;
        let bound = crate::in_front::write_in_front(check, statement, (), |check, ()| {
            let began = check.checker.rules.counting().began();
            let asked = check.typing().as_type(type_)?;
            let (hole, value) = luminus_checker_asking::unify::unknown_at(
                check.checker(),
                asked,
                at_node(node),
                Purpose::Hole,
            )?;
            decided = luminus_checker_search::driver::contradicted(
                &mut check.searching(),
                hole,
                asked.type_(),
                at_node(node),
            )?;
            crate::in_front::bound_local(check, node, began, value)
        })?;
        kept = bound.filter(|_| decided);
        Ok(match kept {
            Some(_) => Tried::Kept(()),
            None => Tried::GivenUp(()),
        })
    })?;
    Ok(kept)
}

/// Whether the hypotheses in scope contradict: decided arithmetic or
/// decided equality proves `Empty` where the search stands. There no
/// value reaches, and the search does nothing (`language/tokens.md`,
/// Where the hypotheses contradict). Asked only where it would change
/// what is done: no token answers, one is in doubt, an address is proved
/// the same by no more than decided equality (`address.rs`), or a token
/// is at stake at the end of a meeting (`luminus_checker`, `meetings.rs`, `reached`).
/// A budget passed deciding it is LUS9002, and no answer: a larger one may
/// prove the contradiction (`language/errors.md`, Limits).
pub fn contradicts(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<bool> {
    let proved = luminus_rules::Typing::aside(check, |check| {
        let Some(empty) = luminus_checker_asking::library::offered_applied(
            &mut check.asking(),
            Role::Empty,
            &[],
        )?
        else {
            return Ok::<_, Stop>(None);
        };
        // A contradiction not known yet waits: where it is asked, whether
        // one holds changes what is done.
        prove(check, node, empty).map(Some)
    })?;
    match proved {
        Some(Proved::Yes(_)) => Ok(true),
        Some(Proved::Stopped(spent)) => Err(crate::errors::budget(check.checker, node, spent)),
        Some(Proved::No(_)) | None => Ok(false),
    }
}

/// `contradicts` where paths meet, read there (`language/syntax.md`,
/// Where paths meet): a path is reached by no value only where its
/// hypotheses are proved to contradict (`language/tokens.md`, Where the
/// hypotheses contradict), so one whose decision waits on an unknown is
/// reached, and asked what every path is asked. The one reader of a
/// contradiction that does not wait.
// tidy(waits stop_waits): where paths meet a path is reached by no value only where its hypotheses
// are proved to contradict (`language/tokens.md`, Where the hypotheses contradict)
pub fn contradicts_where_paths_meet(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<bool> {
    match contradicts(check, node) {
        Err(Stop::Waits(_)) => Ok(false),
        answer => answer,
    }
}

/// Each argument a request answered by the contradiction leaves open,
/// wholly or in part, which the token taken would have fixed, decided by
/// the contradiction too: a value of every type, as the request is
/// (`language/tokens.md`, Where the hypotheses contradict). An argument
/// open in part, as the content `.Initialized(cells)` of a read at an
/// index, is a pattern whose unknowns the token would have fixed
/// (`luminus_checker_asking`, `token_requests.rs`, `matching`): each is
/// decided at its own type. So what a token fixes is fixed where none is
/// taken, and nothing after reads it open. An unknown whose type waits on
/// another a reading reads (`Check::unknown_read`) is left to what fixes
/// that one. O(the nodes of the arguments
/// of the request), and one decided goal for each unknown they hold.
// tidy(decides shape): an argument of a request that is an unknown, refuted by the contradiction
pub(crate) fn refuted_arguments(
    check: &mut luminus_checker_search::view::Searching<'_, '_>,
    node: Node,
    type_: Value,
) -> Stopping<()> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        return Ok(());
    };
    for (position, &argument) in asked.arguments.iter().enumerate() {
        let weak = check.checker.rules.converting().weak_head(argument)?;
        let whole = check
            .typing()
            .shape(weak)?
            .0
            .unknown()
            .map(|(unknown, _)| unknown);
        for unknown in check.checker.rules.converting().unknowns_left(argument)? {
            let goal = match whole == Some(unknown) {
                true => asked.types[position],
                false => match check.checker.rules.converting().entry_type(unknown) {
                    Some(goal) => goal,
                    None => continue,
                },
            };
            if check
                .checker
                .rules
                .converting()
                .unknown_read(goal, &[])?
                .is_some()
            {
                continue;
            }
            luminus_checker_search::driver::contradicted(
                &mut check.searching(),
                unknown,
                goal,
                at_node(node),
            )?;
        }
    }
    Ok(())
}

/// Cuts an access in scope whose content holds, in a field at any depth,
/// a token of the former `head`: whether one was cut.
pub(crate) fn opened_content(
    check: &mut Tokens<'_, '_>,
    node: Node,
    head: &Head,
) -> Stopping<bool> {
    let Some(access) = role_head(&mut check.checker.members, Role::Access) else {
        return Ok(false);
    };
    let (live, _) = candidates(check, (&access, None))?;
    for held in live {
        let Some([of, _, content, part]) = check.typing().access_parts(held.type_)? else {
            continue;
        };
        // Only a cell whose record has a field that reaches the token is
        // cut, so only its content is read, here (`heads::content_value`).
        if !reaches(check, of, head, &mut Vec::new())?
            || !matches!(
                luminus_checker_asking::heads::content_value(
                    &mut check.asking(),
                    luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                    content
                )?,
                Some(Some(_))
            )
        {
            continue;
        }
        let whole = luminus_checker_asking::heads::is_whole(&mut check.asking(), held.type_, part)?;
        let Some(pieces) = luminus_checker_asking::heads::cut_pieces(
            &mut check.asking(),
            of,
            content,
            None,
            whole,
        )?
        .refused_as_none()?
        else {
            continue;
        };
        let mut holds = false;
        // A token of the former in a field, at any depth of the fields
        // the search reaches (`reaches`): what comes out of the cut is a
        // candidate by its path, or an access to the cell of a field,
        // cut in turn (`find_among`, one cut at a time).
        for piece in pieces {
            let type_ = match piece {
                luminus_rules::Piece::Token { type_, .. } => Some(type_),
                luminus_rules::Piece::Cell {
                    value: Some(value), ..
                } => check.typing().type_of_value(value)?,
                luminus_rules::Piece::Cell { value: None, .. } => None,
            };
            if let Some(type_) = type_
                && reaches(check, type_, head, &mut Vec::new())?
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
pub(crate) fn opened_alone(check: &mut Tokens<'_, '_>, node: Node, head: &Head) -> Stopping<bool> {
    for (_, local) in luminus_checker_asking::unify::live_tokens(&mut check.asking())?
        .into_iter()
        .rev()
    {
        let weak = check.checker.rules.local_type(local);
        let weak = check.checker.rules.converting().weak_head(weak)?;
        if luminus_checker_report::printer::field_signs(check.checker, weak)?.is_some()
            || luminus_checker_asking::unify::private_constructor(&mut check.asking(), weak)?
        {
            continue;
        }
        let Some(constructor) = crate::in_front::alone(check, weak)? else {
            continue;
        };
        let Some(mut telescope) = check.typing().fields_at(weak, constructor)? else {
            continue;
        };
        let mut holds = false;
        while !holds && telescope.given() < telescope.count() {
            let field = check.checker.rules.converting().parameter(&telescope)?;
            holds = reaches(check, field, head, &mut Vec::new())?;
            check.checker.rules.converting().bind(&mut telescope)?;
        }
        if holds && crate::in_front::taken_apart(check, node, local, constructor)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a local in scope is a value whose type leaves one
/// constructor, not visible here, a field of which reaches a token of the
/// former `head`: a value that holds tokens, which only its module opens.
/// Asked only where a request failed. O(the scope and the fields of the
/// formers met).
fn held_where_hidden(check: &mut Tokens<'_, '_>, head: &Head) -> Stopping<bool> {
    let locals: Vec<Local> = check
        .checker
        .scope
        .entries()
        .iter()
        .map(|entry| entry.local)
        .collect();
    for local in locals {
        let weak = check.checker.rules.local_type(local);
        let weak = check.checker.rules.converting().weak_head(weak)?;
        if !luminus_checker_asking::unify::private_constructor(&mut check.asking(), weak)? {
            continue;
        }
        let Some(constructor) = crate::in_front::alone(check, weak)? else {
            continue;
        };
        let Some(mut telescope) = check.typing().fields_at(weak, constructor)? else {
            continue;
        };
        while telescope.given() < telescope.count() {
            let field = check.checker.rules.converting().parameter(&telescope)?;
            if reaches(check, field, head, &mut Vec::new())? {
                return Ok(true);
            }
            check.checker.rules.converting().bind(&mut telescope)?;
        }
    }
    Ok(false)
}

/// Whether a value of a type holds a token of the former `head` at any
/// depth of fields the search reaches (`language/tokens.md`, Opening):
/// it is one, or it is a record or tuple, or a `tracked` value whose type
/// leaves one constructor visible here, a field of which reaches one. One
/// walk down the fields, each former met once on the way (`seen`), so a
/// token is opened at any depth one level at a time. O(the fields of the
/// formers met).
fn reaches(
    check: &mut Tokens<'_, '_>,
    type_: Value,
    head: &Head,
    seen: &mut Vec<Head>,
) -> Stopping<bool> {
    let Some(former) = token_head(&mut check.asking(), type_)? else {
        return Ok(false);
    };
    if &former == head {
        return Ok(true);
    }
    if seen.contains(&former) {
        return Ok(false);
    }
    seen.push(former);
    let weak = check.checker.rules.converting().weak_head(type_)?;
    if luminus_checker_asking::unify::private_constructor(&mut check.asking(), weak)? {
        return Ok(false);
    }
    let telescope = match luminus_checker_report::printer::field_signs(check.checker, weak)? {
        Some((fields, _)) => fields.telescope,
        None => match crate::in_front::alone(check, weak)? {
            Some(constructor) => check.typing().fields_at(weak, constructor)?,
            None => None,
        },
    };
    let Some(mut telescope) = telescope else {
        return Ok(false);
    };
    while telescope.given() < telescope.count() {
        let field = check.checker.rules.converting().parameter(&telescope)?;
        if check.nested(|check| reaches(check, field, head, seen))? {
            return Ok(true);
        }
        check.checker.rules.converting().bind(&mut telescope)?;
    }
    Ok(false)
}

/// Whether a value of a type is built where no token answers: a tuple
/// type, or a `type` that its indices leave one constructor of that can
/// be built (`Check::alone`), which the module may write.
pub(crate) fn buildable(check: &mut Tokens<'_, '_>, type_: Value) -> Stopping<bool> {
    if luminus_checker_asking::shapes::kind(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        type_,
    )? == luminus_checker_asking::shapes::Kind::TupleType
    {
        return Ok(true);
    }
    if luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        type_,
    )?
    .is_none()
    {
        return Ok(false);
    }
    let weak = check.checker.rules.converting().weak_head(type_)?;
    Ok(crate::in_front::alone(check, weak)?.is_some()
        && !luminus_checker_asking::unify::private_constructor(&mut check.asking(), weak)?)
}
