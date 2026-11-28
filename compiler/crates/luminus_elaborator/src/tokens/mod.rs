//! The search for tokens (`language/tokens.md`, The search for tokens).
//!
//! **Where it runs.** A call whose binders it leaves out are a token of
//! one value or a fact (`facts.rs`), and the binders its type reads,
//! gives them last
//! (`luminus_kernel`, `Asking::answer_last`, `Check::given_last`): the rule
//! walks the other arguments first, then answers that they are walked
//! (`CallStep::OthersWalked`), where the search runs and writes its moves
//! in front, and then asks each binder given last again. So what a call bound in front gave
//! back is in scope, the token found is a variable written where its
//! binder stood, and the binders its request leaves open are made after
//! the moves, so a move that gives a new value, as `thaw` its part, is in
//! their scope. A request whose address holds an unknown that no binder
//! of the call stands for waits as an unknown for the end of its
//! statement (`unify.rs`, `token`), where only a token as it stands
//! answers it. A request whose part the deciders
//! cannot compare yet waits with its token, its moves reserved in front
//! and written once what it waited on is solved (`waiting.rs`).
//!
//! **A request** is the type of the binder: a head and its arguments
//! (`Head`, `request.rs`, `headed`). The head is what the type reduces to:
//! a declared former, or a value that does not reduce, a type variable
//! `P` or a spine such as `A.Owned` of a key record `A`, the arguments
//! being those of its last call. The search reads three of them by their
//! type in the type of the head, a former's declaration or the type of
//! the spine, with no list of names: the first of type `Pointer(_)` is
//! the address, one of type `Part` the part, one of type `Content(_)` the
//! content. So `Access`, `Allocation`, `Frozen`, `Seen` and `A.Owned` are
//! chosen by their address, and `Stake` by all its arguments. A binder
//! whose type is not known where the call is read, as `inside: P` with
//! `P` fixed by a later argument, is given last too, and searched for
//! where the other arguments ended if its type is then a token's
//! (`requests`).
//!
//! **Candidates** are the tokens of the scope whose type has that head,
//! each a local or a field at any depth of one held `tracked`
//! (`Check::held_local`, so a field of a value held `tracked` of a
//! `ghost type` is one; `unify.rs`, `Hypotheses`), that no use on the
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
//! is, one neither the same nor apart is LUS4008, and none at all LUS4018.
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
//! entries of the candidate's taken `t` off (`log_entries.rs`): the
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
//! access of some part, and after the statement `freeze` takes back what
//! the call gave back (`refrozen`). A token with a part, with an address
//! or none, is taken by part of the pieces that answer it (`taken`).
//!
//! **Where the address is read.** An address is read as a root and steps
//! (`addresses.rs`). The candidates at the roots of the class of the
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
//! (`moves.rs`), given each token it moves by its name, so the kernel
//! counts and types it as any call.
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

use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::expression::Operand;
use crate::roles::Role;
use crate::unknowns::Purpose;

mod address;
mod cases;
mod divided;
mod facts;
mod frozen;
pub(crate) mod index;
mod mend;
mod moves;
mod reinterpreted;
mod report;
mod request;
mod sliced;
mod viewed;
mod waiting;

use address::*;
use cases::*;
use facts::*;
use frozen::*;
use mend::*;
use moves::*;
use report::*;
use request::*;
use viewed::*;
use waiting::*;

pub(crate) use address::{
    access_address, access_holding, access_part_at, at_address, held_at, stated_constructor,
    token_of_field,
};
pub(crate) use cases::{ReadBegan, Rejoin, rejoined, rejoined_in_front};
pub(crate) use facts::{fact, is_fact};
pub(crate) use frozen::{refrozen, refrozen_in_front};
pub(crate) use moves::{held_local, memory_value, token_walked, value_operand, written};
pub(crate) use report::no_room;
pub(crate) use request::{Bound, Matched, is_open, matching};
pub(crate) use request::{Proved, address_of, prove, same_part, token_head};
pub(crate) use waiting::{Moves, moves_written, pressed};

/// What a request is answered by, and the tokens of the scope are kept
/// by: the head their type reduces to (`language/tokens.md`, The search).
/// A declared former, or the former of a `type`, is its member. Any other
/// head is a value that does not reduce, a variable `P` or a spine of
/// projections and calls such as `A.Owned`, kept by the local or the
/// member with no body it starts from and the fields projected on the
/// way. Two spines of one key are one head where their values convert,
/// which the search asks of each candidate (`request.rs`, `same_head`):
/// a call inside a spine, `F(x).Owned`, is no part of its key.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Head {
    /// The former's key: the address of its block, zero for the block in
    /// work, and its member, as the table of instances keys it.
    Former(crate::names::Key),
    Spine {
        root: Rooted,
        fields: Vec<u32>,
    },
}

/// What a spine that does not reduce starts from.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Rooted {
    Local(Local),
    Member(crate::names::Key),
}

/// The key of a member of a block: the address of the block, zero for the
/// block in work, and the member.
fn member_key(
    block: Option<&std::sync::Arc<luminus_terms::Block>>,
    member: luminus_terms::Member,
) -> crate::names::Key {
    (crate::constructors::address(block).unwrap_or(0), member)
}

impl Head {
    /// The head of a declared former, a member of a block.
    pub(crate) fn former(
        block: Option<&std::sync::Arc<luminus_terms::Block>>,
        member: luminus_terms::Member,
    ) -> Self {
        Self::Former(member_key(block, member))
    }
}

impl Rooted {
    /// A spine that starts from a member of a block.
    pub(crate) fn member(
        block: Option<&std::sync::Arc<luminus_terms::Block>>,
        member: luminus_terms::Member,
    ) -> Self {
        Self::Member(member_key(block, member))
    }
}

/// The head of the former that plays a role of the library.
pub(crate) fn role_head(check: &mut Elaborator<'_>, role: Role) -> Option<Head> {
    let (block, member) = check.elaboration.role(role)?;
    Some(Head::former(Some(block), member))
}

/// The arguments of a token type the search reads by their type.
#[derive(Clone, Copy, Default)]
pub(super) struct Roles {
    pub(super) address: Option<usize>,
    pub(super) part: Option<usize>,
    pub(super) content: Option<usize>,
}

/// How a request is asked: whether moves may be written in front of its
/// statement, the local a meeting is given and does not search for, the
/// tokens the requests of its call answered before it took, which none
/// answers again, and whether it is a meeting's, where what each path
/// leaves is compared by `meetings.rs` and the content asked chooses
/// nothing.
#[derive(Clone, Copy)]
pub(super) struct Asking<'t> {
    pub(super) moves: bool,
    pub(super) given: Option<Local>,
    pub(super) taken: &'t [Held],
    pub(super) meeting: bool,
}

impl Asking<'_> {
    /// Whether a token in hand is a candidate of the request.
    pub(super) fn candidate(&self, held: &Held) -> bool {
        Some(held.local) != self.given && !self.taken.iter().any(|other| same_token(other, held))
    }
}

/// A token type read by its former.
pub(super) struct Asked {
    pub(super) head: Head,
    /// The value of a head that is no former, which a candidate's
    /// converts with (`same_head`).
    pub(super) function: Option<Value>,
    pub(super) arguments: Vec<Value>,
    pub(super) roles: Roles,
    /// The type of each argument, as the former's binder reads it under
    /// the arguments before it: the type a comparison of it is decided at.
    pub(super) types: Vec<Value>,
}

impl Asked {
    /// What its candidates are read by: its head, and the value of a head
    /// that is no former.
    pub(super) fn key(&self) -> (&Head, Option<Value>) {
        (&self.head, self.function)
    }
}

/// A token in hand: the local and the fields read of it to reach it, and
/// its type.
#[derive(Clone)]
pub(crate) struct Held {
    pub(crate) local: Local,
    pub(crate) path: Vec<u32>,
    pub(crate) type_: Value,
}

/// A token a use on the path spent, with where.
pub(super) type Spent = (Held, Option<crate::names::Place>);

/// A call whose arguments are walked (`call.rs`, `driven`): which of its
/// binders are given last, the variables that stand for those given so
/// far, the tokens asked among them with their types and marks where
/// they were first asked, and what the search found for them, once it
/// ran, before any binder given last is asked again.
pub(crate) struct CallInWork {
    pub(super) last: Vec<bool>,
    /// The variable that stands for each binder given last, by its
    /// position, until the rule asks it again.
    pub(super) standing: Vec<(usize, Value)>,
    /// The values the search found for binders given last that it does
    /// not fix by the token it writes: the entries of a log
    /// (`log_entries.rs`), by the variable that stands for the binder.
    pub(super) entries: Vec<(Value, Value)>,
    pub(super) asked: Vec<(usize, Value, Option<luminus_terms::Class>)>,
    /// The cells its binders given last ask empty: the content and the
    /// index of each `content_at(cells, i) == .Uninitialized`.
    pub(super) emptied: Vec<(Value, Value)>,
    pub(super) found: Option<Vec<(usize, Answer)>>,
}

impl CallInWork {
    /// A call that gives last the binders `last` says.
    pub(crate) fn new(last: Vec<bool>) -> Self {
        Self {
            last,
            standing: Vec::new(),
            entries: Vec::new(),
            asked: Vec::new(),
            emptied: Vec::new(),
            found: None,
        }
    }
}

/// What the search found for a binder given last.
#[derive(Clone)]
pub(super) enum Answer {
    Held(Held),
    /// None, in a scope that contradicts: the contradiction answers, at
    /// the type of a token whose address only decided equality proved the
    /// same where there is one (`Found::Refuted`).
    Refuted(Option<Value>),
    /// A fact, copied: no use is counted of it.
    Fact(Value),
    Waits,
    Built,
    /// The request waits, its moves reserved in front: the names of the
    /// two fields of the statement reserved, the token and the tokens the
    /// moves leave (`waiting.rs`).
    Moved(Local, Local),
}

/// Which binders of a call a driver gives last, knowing which it leaves
/// out: the tokens of one value among them, the facts, and the binders
/// their types read (`luminus_kernel`, `Check::given_last`). None where
/// none is left out.
pub(crate) fn given_last(
    check: &mut Elaborator<'_>,
    telescope: &luminus_kernel::Telescope,
    left_out: &[bool],
) -> Elab<Vec<bool>> {
    if !left_out.contains(&true) {
        return Ok(Vec::new());
    }
    let asking = check.given_last(telescope, left_out)?;
    let searched: Vec<usize> = asking
        .asked()
        .into_iter()
        .filter(|&(_, type_)| matches!(is_fact(check, type_), Ok(true)))
        .map(|(position, _)| position)
        .collect();
    Ok(asking.answer(check, &searched)?.unwrap_or_default())
}

/// The variable that stands for a binder the call in work gives last,
/// until the rule asks it again.
pub(crate) fn stands_for(check: &mut Elaborator<'_>, position: usize, variable: Value) {
    if let Some(call) = check.elaboration.context.last_mut::<CallInWork>() {
        call.standing.push((position, variable));
    }
}

/// Notes the value the search found for what a variable that stands for
/// a binder given last stands in: the entries of a log, which the binder
/// is given where it is asked again (`answered_last`). Nothing where the
/// value stands for no binder given last.
pub(super) fn found_for_last(
    check: &mut Elaborator<'_>,
    variable: Value,
    value: Value,
) -> Elab<()> {
    let variable = check.force(variable)?;
    if let Some(call) = check.elaboration.context.last_mut::<CallInWork>()
        && call
            .standing
            .iter()
            .any(|(_, standing)| *standing == variable)
    {
        call.entries.push((variable, value));
    }
    Ok(())
}

/// Whether a value is a variable that stands for a binder given last of
/// a call in work, while its other arguments are walked: what the search
/// reads there is open. O(the calls in work and what they give last).
pub(crate) fn stands_for_last(check: &Elaborator<'_>, value: Value) -> bool {
    check
        .elaboration
        .context
        .iter::<CallInWork>()
        .any(|(_, call)| call.standing.iter().any(|(_, standing)| *standing == value))
}

/// Whether a value names, anywhere in it, a variable that stands for a
/// binder given last of a call in work: what is bound after the
/// statement of the call begins, which nothing written in front of that
/// statement may name. O(the calls in work and what they give last,
/// each a walk of the value).
pub(crate) fn names_given_last(check: &mut Elaborator<'_>, value: Value) -> Elab<bool> {
    let standing: Vec<Value> = check
        .elaboration
        .context
        .iter::<CallInWork>()
        .flat_map(|(_, call)| call.standing.iter().map(|&(_, variable)| variable))
        .collect();
    for variable in standing {
        if let Value::Local(local) = variable
            && check.names_local(value, local)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the call in work gives a binder last.
pub(crate) fn goes_last(check: &Elaborator<'_>, position: usize) -> bool {
    check
        .elaboration
        .context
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
    check: &mut Elaborator<'_>,
    position: usize,
    type_: Value,
    mark: Option<luminus_terms::Class>,
) {
    if let Some(call) = check.elaboration.context.last_mut::<CallInWork>() {
        call.asked.push((position, type_, mark));
    }
}

/// Notes a binder the call in work gives last whose type asks a cell
/// empty, `content_at(cells, i) == .Uninitialized` in either order
/// (`language/memory.md`, Forgetting): the search forgets that cell of the
/// token it finds for `cells` (`search_call`). Any other type notes
/// nothing. O(1) beside reading the type.
pub(crate) fn asked_empty(check: &mut Elaborator<'_>, type_: Value) -> Elab<()> {
    let Some(cell) = cell_asked_empty(check, type_)? else {
        return Ok(());
    };
    if let Some(call) = check.elaboration.context.last_mut::<CallInWork>() {
        call.emptied.push(cell);
    }
    Ok(())
}

/// The content and the index of the cell an equation asks empty.
fn cell_asked_empty(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<(Value, Value)>> {
    let Some([_, left, right]) = check.equal_sides(type_)? else {
        return Ok(None);
    };
    for (read, empty) in [(left, right), (right, left)] {
        if !matches!(
            crate::heads::content_value(check, crate::shapes::Stands::WhereTheStepStands, empty)?,
            Some(None)
        ) {
            continue;
        }
        if let Some(call) = crate::roles::library_call(
            check,
            crate::shapes::Stands::WhereTheStepStands,
            read,
            &[Role::ContentAt],
        )? && let [_, cells, index] = call[..]
        {
            return Ok(Some((cells, index)));
        }
    }
    Ok(None)
}

/// The requests of the call in work, where the search runs: those noted
/// whose type is held `tracked` or is a fact, or is still not known, in
/// which case the request waits. One whose type turned out to hold no
/// token is left to its driver.
fn requests(check: &mut Elaborator<'_>) -> Elab<Vec<(usize, Value)>> {
    let Some(call) = check.elaboration.context.last::<CallInWork>() else {
        return Ok(Vec::new());
    };
    let noted = call.asked.clone();
    let mut asked = Vec::with_capacity(noted.len());
    for (position, type_, mark) in noted {
        let token = matches!(
            check.held(mark, type_, luminus_kernel::Held::Linear),
            Ok(luminus_kernel::Held::Tracked) | Err(luminus_kernel::Refusal::Stuck(_))
        );
        if token || is_fact(check, type_)? {
            asked.push((position, type_));
        }
    }
    Ok(asked)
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
pub(crate) fn search_call(check: &mut Elaborator<'_>, node: Node) -> Elab<()> {
    if check.elaboration.context.last::<CallInWork>().is_none() {
        return Ok(());
    }
    let asked = requests(check)?;
    let mut answers: Vec<Option<Answer>> = vec![None; asked.len()];
    let mut taken: Vec<Held> = Vec::new();
    // The requests one candidate answers, one at a time.
    while let Some(next) = {
        let mut next = None;
        for (index, &(_, type_)) in asked.iter().enumerate() {
            if answers[index].is_none() && answered_by_one(check, node, type_, &taken)? {
                next = Some(index);
                break;
            }
        }
        next
    } {
        let answer = answered(check, node, asked[next].1, &taken)?;
        if let Answer::Held(held) = &answer
            && taken_whole(check, held)?
        {
            taken.push(held.clone());
        }
        answers[next] = Some(answer);
    }
    // A request at an address that fixes its part takes it first; then
    // those that leave it open share the token that covers their
    // addresses.
    for index in 0..asked.len() {
        if answers[index].is_none() && part_fixed_at_address(check, asked[index].1)? {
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
        if is_fact(check, type_)? && fixed_by_another(check, type_, &others)? {
            answers[index] = Some(Answer::Waits);
            continue;
        }
        let answer = answered(check, node, type_, &taken)?;
        if let Answer::Held(held) = &answer
            && taken_whole(check, held)?
        {
            taken.push(held.clone());
        }
        answers[index] = Some(answer);
    }
    let mut found: Vec<(usize, Answer)> = asked
        .iter()
        .zip(answers)
        .map(|(&(position, _), answer)| (position, answer.unwrap_or(Answer::Waits)))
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
    if let Some(call) = check.elaboration.context.last_mut::<CallInWork>() {
        call.found = Some(found);
    }
    Ok(())
}

/// A cell a binder of the call asks empty, of a content a token found
/// holds, is forgotten first where it is not proved empty
/// (`language/memory.md`, Forgetting): the token is cut at the cell, the
/// cell forgotten (`moves.rs`, `forgotten`) and the pieces mended to the
/// content with `.Uninitialized` there, as `forget_at` of `memory.lus`
/// does. O(the cells asked empty times the requests), beside the moves.
fn emptied_first(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &[(usize, Value)],
    found: &mut [(usize, Answer)],
) -> Elab<()> {
    let emptied = match check.elaboration.context.last::<CallInWork>() {
        Some(call) => call.emptied.clone(),
        None => return Ok(()),
    };
    for (cells, index) in emptied {
        for (at, &(_, type_)) in asked.iter().enumerate() {
            let Answer::Held(held) = found[at].1.clone() else {
                continue;
            };
            let Some(request) = read(check, type_)? else {
                continue;
            };
            let Some(position) = request.roles.content else {
                continue;
            };
            // The request whose content is the cells the equation reads.
            let Some(Some(theirs)) = crate::heads::content_value(
                check,
                crate::shapes::Stands::WhereTheStepStands,
                request.arguments[position],
            )?
            else {
                continue;
            };
            if !check.converts_as_it_stands(theirs, cells)? {
                continue;
            }
            if let Some(emptied) = sliced::forgotten_at(check, node, held, index)? {
                found[at].1 = Answer::Held(emptied);
            }
        }
    }
    Ok(())
}

/// Whether a request is at an address and fixes its part.
fn part_fixed_at_address(check: &mut Elaborator<'_>, type_: Value) -> Elab<bool> {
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
fn shared(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &[(usize, Value)],
    answers: &mut [Option<Answer>],
) -> Elab<()> {
    let mut sources: Vec<(usize, Held, Vec<crate::addresses::Step>)> = Vec::new();
    for (index, &(_, type_)) in asked.iter().enumerate() {
        if answers[index].is_none()
            && let Some((held, steps)) = source_of(check, node, type_)?
        {
            sources.push((index, held, steps));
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
            let Some(request) = read(check, asked[index].1)? else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            let share = match (request.roles.address, request.roles.content) {
                (Some(_), Some(content)) => {
                    content_taken(check, node, &request, share, content, (true, false))?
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
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
) -> Elab<Option<(Held, Vec<crate::addresses::Step>)>> {
    let Some(asked) = read(check, type_)? else {
        return Ok(None);
    };
    let (Some(at), Some(part)) = (asked.roles.address, asked.roles.part) else {
        return Ok(None);
    };
    let address = asked.arguments[at];
    if is_open(check, address)? || !is_open(check, asked.arguments[part])? {
        return Ok(None);
    }
    let asked_address = crate::addresses::read(check, address)?;
    let (live, _) = at_class(check, asked.key(), address)?;
    let mut above = None;
    for held in live {
        let theirs = argument_of(check, held.type_, at)?;
        let held_address = crate::addresses::read(check, theirs)?;
        match crate::addresses::relation(check, node, &asked_address, &held_address)? {
            crate::addresses::Relation::Same => return Ok(Some((held, Vec::new()))),
            crate::addresses::Relation::Inside(steps) => above = Some((held, steps)),
            _ => {}
        }
    }
    Ok(above)
}

/// What the search answers a request of a call, with the moves it takes
/// written in front, no token taken whole by an earlier request of the
/// call among its candidates.
fn answered(check: &mut Elaborator<'_>, node: Node, type_: Value, taken: &[Held]) -> Elab<Answer> {
    Ok(match find_among(check, node, type_, true, taken)? {
        Found::Token(held) => Answer::Held(held),
        Found::Fact(value) => Answer::Fact(value),
        Found::Waits => Answer::Waits,
        Found::Built => Answer::Built,
        Found::Refuted(at) => Answer::Refuted(at),
        Found::Deferred { held, on } => deferred(check, node, type_, Some(held), on)?,
        Found::Blocked(on) => deferred(check, node, type_, None, on)?,
        Found::Missing(_) => return Err(luminus_kernel::Wrong::Malformed.into()),
    })
}

/// Whether exactly one candidate answers a request as things stand, with
/// no move: a fact, or a token of a former with no address, that one
/// candidate answers, those taken whole aside. A former with an address
/// is chosen by its address, which `answered` reads in order.
fn answered_by_one(
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
    taken: &[Held],
) -> Elab<bool> {
    let Some(asked) = read(check, type_)? else {
        return Ok(false);
    };
    if is_fact(check, type_)? {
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
fn taken_whole(check: &mut Elaborator<'_>, held: &Held) -> Elab<bool> {
    Ok(read(check, held.type_)?.is_some_and(|asked| asked.roles.part.is_none()))
}

/// Whether two tokens in hand are one.
pub(super) fn same_token(one: &Held, other: &Held) -> bool {
    one.local == other.local && one.path == other.path
}

/// Whether an argument a request leaves open, a binder of its call given
/// last, is read by another request of the call, whose token fixes it.
fn fixed_by_another(check: &mut Elaborator<'_>, type_: Value, others: &[Value]) -> Elab<bool> {
    let Some(asked) = read(check, type_)? else {
        return Ok(false);
    };
    let mut open = Vec::new();
    for &argument in &asked.arguments {
        given_last_in(check, argument, &mut open)?;
    }
    for local in open {
        for &other in others {
            if check.names_local(other, local)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The binders of the calls in work given last that stand in a value,
/// through every application: a former, a constructor, and a call that
/// does not reduce, as `append(d, done)` with `d` given last, which
/// `is_open` reads too. O(the nodes of the value down to them).
pub(super) fn given_last_in(
    check: &mut Elaborator<'_>,
    value: Value,
    found: &mut Vec<Local>,
) -> Elab<()> {
    let forced = check.force(value)?;
    if stands_for_last(check, forced) {
        if let Value::Local(local) = forced {
            found.push(local);
        }
        return Ok(());
    }
    let Some((_, arguments)) = check.application(forced)? else {
        return Ok(());
    };
    for argument in arguments {
        check.nested(|check| given_last_in(check, argument, found))?;
    }
    Ok(())
}

/// A token split into two halves of its part, through its former's
/// instance of `Fractional` (`moves.rs`, `split`).
pub(super) fn halved(check: &mut Elaborator<'_>, node: Node, held: Held) -> Elab<(Held, Held)> {
    let Some(asked) = read(check, held.type_)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Some(part) = asked.roles.part else {
        return Err(several(check, node, std::iter::once(&held)));
    };
    let has = asked.arguments[part];
    let Some(half) = memory_value(check, Role::PartHalf, &[has])? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    split(check, node, &held, (half, half))
}

/// The token for a binder of the call in work given last, asked again:
/// the token the search found, or an unknown where it waits. None where
/// the binder is no token the call asked, which its driver then answers.
pub(crate) fn answered_last(
    check: &mut Elaborator<'_>,
    node: Node,
    parameter: Parameter,
    name: Option<String>,
) -> Elab<Option<Typed>> {
    // A value the search found for it, as the entries of a log.
    let entry = check
        .elaboration
        .context
        .last::<CallInWork>()
        .and_then(|call| {
            let (_, variable) = call
                .standing
                .iter()
                .find(|(position, _)| *position == parameter.position)?;
            let (_, value) = call
                .entries
                .iter()
                .find(|(standing, _)| standing == variable)?;
            Some(*value)
        });
    if let Some(value) = entry {
        return Ok(Some(check.written_typed(value)?));
    }
    let answer = check
        .elaboration
        .context
        .last::<CallInWork>()
        .and_then(|call| {
            call.found
                .as_ref()?
                .iter()
                .find(|(position, _)| *position == parameter.position)
                .cloned()
        });
    match answer {
        None => Ok(None),
        Some((_, Answer::Held(held))) => written(check, &held).map(Some),
        Some((_, Answer::Fact(value))) => Ok(Some(check.written_typed(value)?)),
        // A hole the contradiction decides where the call stands, so a
        // step after it reads a token and no unknown; where what its type
        // leaves open is not fixed yet, at the end of the statement or of
        // the definition.
        Some((_, Answer::Refuted(at))) => {
            let type_ = at.unwrap_or(parameter.expected.type_());
            refuted_arguments(check, node, type_)?;
            let asked = check.as_type(type_)?;
            let (hole, typed) = crate::expression::unknown_at(
                check,
                asked,
                at_node(node),
                Purpose::Hole { owed: None },
            )?;
            if !check.holds_unknown(type_)? {
                crate::deciders::contradicted(check, hole, type_, at_node(node))?;
            }
            crate::expression::checked(check, node, typed, parameter.expected).map(Some)
        }
        Some((_, Answer::Built)) => {
            crate::statements::block_value(check, node, None, Some(parameter.expected)).map(Some)
        }
        Some((_, Answer::Moved(token, _))) => {
            moved_token(check, node, token, parameter.expected).map(Some)
        }
        Some((_, Answer::Waits)) => {
            let later = index::later(check);
            let stands = later;
            let type_ = parameter.expected.type_();
            let (request, typed) = crate::expression::unknown_at(
                check,
                parameter.expected,
                at_node(node),
                Purpose::Token {
                    name,
                    later,
                    default: match parameter.default {
                        luminus_kernel::DefaultShape::Given(default) => Some(default),
                        luminus_kernel::DefaultShape::Written
                        | luminus_kernel::DefaultShape::Found => None,
                    },
                    mark: parameter.mark,
                },
            )?;
            // A token whose type is not known yet claims what it may come
            // to; a fact is copied, and claims nothing.
            if !is_fact(check, type_)? {
                claimed_by_type(check, type_, request, &stands)?;
            }
            Ok(Some(typed))
        }
    }
}

/// What the search gives a request.
pub(super) enum Found {
    /// The token, after the moves written in front.
    Token(Held),
    /// The fact (`facts.rs`).
    Fact(Value),
    /// What the request reads is not known yet: it waits.
    Waits,
    /// No token answers, and its type is a tuple type or has one
    /// constructor the module may write: it is built, each `tracked`
    /// field a request (`language/tokens.md`, Building).
    Built,
    /// No token answers: where one went, where a use on the path took it.
    Missing(Option<crate::names::Place>),
    /// No token answers, and the hypotheses in scope contradict: the
    /// contradiction is a value of every type (`language/syntax.md`, A
    /// branch that contradicts). Where a token's address was proved the
    /// same by no more than decided equality, it is written at that
    /// token's type, which fixes what the request leaves open as a token
    /// found does, and no token is taken.
    Refuted(Option<Value>),
    /// The token that answers, whose part the deciders cannot compare
    /// with the part asked until that unknown is solved: nothing is
    /// written, and the request waits (`waiting.rs`).
    Deferred { held: Held, on: Unknown },
    /// A token a request that waits claimed would answer: this request
    /// waits for that one's moves, filled where that unknown is solved
    /// (`waiting.rs`).
    Blocked(Unknown),
}

/// What answers a request that waited, at the end of its statement.
pub(crate) enum Settled {
    /// A token: the local and the fields read of it.
    Token(Local, Vec<u32>),
    /// A fact, which no use counts.
    Fact(Value),
    /// What answers it is not known until that unknown is solved.
    Waits(Unknown),
    /// The contradiction in scope, a value of every type, with the
    /// arguments the request left open decided by it too.
    Refuted,
}

/// Answers a request that waited, at the end of its statement, where it
/// stands, with no move: what answers it, or none where it still waits.
pub(crate) fn settled(
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
) -> Elab<Option<Settled>> {
    match find(check, node, type_, false)? {
        Found::Token(held) => Ok(Some(Settled::Token(held.local, held.path))),
        Found::Fact(value) => Ok(Some(Settled::Fact(value))),
        Found::Deferred { on, .. } | Found::Blocked(on) => Ok(Some(Settled::Waits(on))),
        Found::Refuted(_) => {
            refuted_arguments(check, node, type_)?;
            Ok(Some(Settled::Refuted))
        }
        Found::Waits | Found::Built | Found::Missing(_) => Ok(None),
    }
}

/// The token that answers a request where paths meet, with the moves it
/// takes written in front: none where no token answers, and nothing is
/// built (`meetings.rs`).
pub(crate) fn answer(
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
    given: Option<luminus_kernel::Local>,
) -> Elab<Option<Held>> {
    let Some(asked) = read(check, type_)? else {
        return Ok(None);
    };
    let found = match asked.roles.address {
        Some(at) => by_address(
            check,
            node,
            (type_, &asked),
            at,
            Asking {
                moves: true,
                given,
                taken: &[],
                meeting: true,
            },
        )?,
        None => {
            let (mut live, spent) = candidates(check, asked.key())?;
            live.retain(|held| Some(held.local) != given);
            by_arguments(check, node, &asked, live, &spent, true)?
        }
    };
    Ok(match found {
        Found::Token(held) => Some(held),
        // Where paths meet no statement stands to reserve moves in: the
        // search stops with what it waited on.
        Found::Deferred { on, .. } | Found::Blocked(on) => {
            return Err(crate::unify::waits_not_yet(check, on, at_node(node)));
        }
        Found::Fact(_) | Found::Waits | Found::Built | Found::Missing(_) | Found::Refuted(_) => {
            None
        }
    })
}

/// The token that answers a request of the type `type_` now, with the
/// moves it takes written in front of the statement in work; none where
/// none answers.
pub(crate) fn found(check: &mut Elaborator<'_>, node: Node, type_: Value) -> Elab<Option<Held>> {
    Ok(match find(check, node, type_, true)? {
        Found::Token(held) => Some(held),
        Found::Deferred { on, .. } | Found::Blocked(on) => {
            return Err(crate::unify::waits_not_yet(check, on, at_node(node)));
        }
        Found::Fact(_) | Found::Waits | Found::Built | Found::Missing(_) | Found::Refuted(_) => {
            None
        }
    })
}

/// The search: the token that answers a request, with the moves it takes
/// written in front where `moves` allows them.
pub(super) fn find(
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
    moves: bool,
) -> Elab<Found> {
    find_among(check, node, type_, moves, &[])
}

/// The search, with the tokens `taken` aside.
pub(super) fn find_among(
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
    moves: bool,
    taken: &[Held],
) -> Elab<Found> {
    let Some(asked) = read(check, type_)? else {
        if moves && buildable(check, type_)? {
            return Ok(Found::Built);
        }
        return Ok(Found::Waits);
    };
    if is_fact(check, type_)? {
        return match fact_found(check, node, &asked, moves)? {
            Found::Missing(_) => Err(missing(check, node, None, None)),
            found => Ok(found),
        };
    }
    // A value in scope of a type no constructor of which can be built, as
    // the `Empty` after a meeting no path of which a value reaches, is a
    // contradiction read in one lookup: the search does nothing there
    // (`language/tokens.md`, Where the hypotheses contradict).
    if crate::unify::never_built_here(check)?.is_some() {
        return Ok(Found::Refuted(None));
    }
    // A token a request that waits claimed answers this one after that
    // one: this one waits.
    if blocking(check, node, &asked)?.is_some() {
        // It reads what the request before it takes, where it stands: the
        // claim is pressed here, as where paths meet, and only one that
        // still holds keeps this request waiting.
        press(check, false)?;
    }
    if let Some((on, _)) = blocking(check, node, &asked)? {
        return Ok(Found::Blocked(on));
    }
    let answer = |check: &mut Elaborator<'_>| match asked.roles.address {
        Some(at) => by_address(
            check,
            node,
            (type_, &asked),
            at,
            Asking {
                moves,
                given: None,
                taken,
                meeting: false,
            },
        ),
        None => {
            let (mut live, spent) = candidates(check, asked.key())?;
            live.retain(|held| !taken.iter().any(|other| same_token(other, held)));
            by_arguments(check, node, &asked, live, &spent, moves)
        }
    };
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
        Found::Missing(went) => {
            let (live, _) = candidates(check, asked.key())?;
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
            return Err(missing(
                check,
                node,
                Some((request, read, asked.head)),
                went,
            ));
        }
        found => found,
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
/// end reads in one lookup (`unify::never_built_here`) and the kernel's
/// count reads as a path that has ended (`language/tokens.md`, Where the
/// hypotheses contradict). Nothing is bound where no front takes a
/// statement, or where the contradiction is not decided yet: each later
/// asker then proves it again. O(one decided goal).
fn refuted_in_front(check: &mut Elaborator<'_>, node: Node) -> Elab<()> {
    use crate::elaboration::Tried;
    let Some(statement) = crate::front::statement_began(check) else {
        return Ok(());
    };
    let Some(empty) = crate::expression::role_mention(check, Role::Empty)? else {
        return Ok(());
    };
    crate::elaboration::attempt(check, |check| {
        let mut decided = false;
        let bound = crate::front::write_in_front(check, statement, (), |check, ()| {
            let began = check.began();
            let asked = check.as_expected(&empty)?;
            let (hole, proof) = crate::expression::unknown_at(
                check,
                asked,
                at_node(node),
                Purpose::Hole { owed: None },
            )?;
            decided = crate::deciders::contradicted(check, hole, asked.type_(), at_node(node))?;
            crate::front::bound_local(check, node, &began, proof)
        })?;
        Ok(match decided && bound.is_some() {
            true => Tried::Kept(()),
            false => Tried::GivenUp(()),
        })
    })?;
    Ok(())
}

/// Whether the hypotheses in scope contradict: decided arithmetic or
/// decided equality proves `Empty` where the search stands. There no
/// value reaches, and the search does nothing (`language/tokens.md`,
/// Where the hypotheses contradict). Asked only where it would change
/// what is done: no token answers, one is in doubt, an address is proved
/// the same by no more than decided equality (`address.rs`), or a token
/// is at stake at the end of a meeting (`meetings.rs`, `reached`).
pub(crate) fn contradicts(check: &mut Elaborator<'_>, node: Node) -> Elab<bool> {
    check.aside(|check| {
        let Some(empty) = crate::contents::library_value(check, Role::Empty, &[])? else {
            return Ok::<_, Stop>(false);
        };
        Ok(matches!(prove(check, node, empty)?, Proved::Yes(_)))
    })
}

/// Each argument a request answered by the contradiction leaves open,
/// which the token taken would have fixed, decided by the contradiction
/// too: a value of every type, as the request is (`language/tokens.md`,
/// Where the hypotheses contradict). So what a token fixes is fixed where
/// none is taken, and nothing after reads it open. An argument whose type
/// waits on another is left to what fixes that one. O(the arguments of
/// the request), each one decided goal.
fn refuted_arguments(check: &mut Elaborator<'_>, node: Node, type_: Value) -> Elab<()> {
    let Some(asked) = read(check, type_)? else {
        return Ok(());
    };
    for (position, &argument) in asked.arguments.iter().enumerate() {
        let weak = check.weak_head(argument)?;
        let (luminus_kernel::Shape::Unknown { unknown, .. }, _) = check.shape(weak)? else {
            continue;
        };
        let goal = asked.types[position];
        if check.holds_unknown(goal)? {
            continue;
        }
        crate::deciders::contradicted(check, unknown, goal, at_node(node))?;
    }
    Ok(())
}

/// Cuts an access in scope whose content holds, in a field at any depth,
/// a token of the former `head`: whether one was cut.
pub(super) fn opened_content(check: &mut Elaborator<'_>, node: Node, head: &Head) -> Elab<bool> {
    let Some(access) = role_head(check, Role::Access) else {
        return Ok(false);
    };
    let (live, _) = candidates(check, (&access, None))?;
    for held in live {
        let Some([of, _, content, part]) = check.access_parts(held.type_)? else {
            continue;
        };
        // Only a cell whose record has a field that reaches the token is
        // cut, so only its content is read, here (`heads::content_value`).
        if !reaches(check, of, head, &mut Vec::new())?
            || !matches!(
                crate::heads::content_value(
                    check,
                    crate::shapes::Stands::WhereTheStepStands,
                    content
                )?,
                Some(Some(_))
            )
        {
            continue;
        }
        let whole = crate::heads::is_whole(check, held.type_, part)?;
        let Ok(pieces) = crate::heads::cut_pieces(check, of, content, None, whole)? else {
            continue;
        };
        let mut holds = false;
        // A token of the former in a field, at any depth of the fields
        // the search reaches (`reaches`): what comes out of the cut is a
        // candidate by its path, or an access to the cell of a field,
        // cut in turn (`find_among`, one cut at a time).
        for piece in pieces {
            let type_ = match piece {
                luminus_kernel::Piece::Token { type_, .. } => Some(type_),
                luminus_kernel::Piece::Cell {
                    value: Some(value), ..
                } => check.type_of_value(value)?,
                luminus_kernel::Piece::Cell { value: None, .. } => None,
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
pub(super) fn opened_alone(check: &mut Elaborator<'_>, node: Node, head: &Head) -> Elab<bool> {
    for (_, local) in crate::unify::live_tokens(check)?.into_iter().rev() {
        let weak = check.local_type(local);
        let weak = check.weak_head(weak)?;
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
            holds = reaches(check, field, head, &mut Vec::new())?;
            check.bind(&mut telescope)?;
        }
        if holds && crate::front::taken_apart(check, node, local, constructor)? {
            return Ok(true);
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
    check: &mut Elaborator<'_>,
    type_: Value,
    head: &Head,
    seen: &mut Vec<Head>,
) -> Elab<bool> {
    let Some(former) = token_head(check, type_)? else {
        return Ok(false);
    };
    if &former == head {
        return Ok(true);
    }
    if seen.contains(&former) {
        return Ok(false);
    }
    seen.push(former);
    let weak = check.weak_head(type_)?;
    if crate::unify::private_constructor(check, weak)? {
        return Ok(false);
    }
    let telescope = match crate::expression::field_signs(check, weak)? {
        Some((fields, _)) => fields.telescope,
        None => match crate::statements::alone(check, weak)? {
            Some(constructor) => check.fields_at(weak, constructor)?,
            None => None,
        },
    };
    let Some(mut telescope) = telescope else {
        return Ok(false);
    };
    while telescope.given() < telescope.count() {
        let field = check.parameter(&telescope)?;
        if check.nested(|check| reaches(check, field, head, seen))? {
            return Ok(true);
        }
        check.bind(&mut telescope)?;
    }
    Ok(false)
}

/// Whether a value of a type is built where no token answers: a tuple
/// type, or a `type` that its indices leave one constructor of that can
/// be built (`Check::alone`), which the module may write.
pub(crate) fn buildable(check: &mut Elaborator<'_>, type_: Value) -> Elab<bool> {
    if crate::shapes::kind(check, crate::shapes::Stands::WhereTheStepStands, type_)?
        == crate::shapes::Kind::TupleType
    {
        return Ok(true);
    }
    if crate::shapes::called(check, crate::shapes::Stands::WhereTheStepStands, type_)?.is_none() {
        return Ok(false);
    }
    let weak = check.weak_head(type_)?;
    Ok(crate::statements::alone(check, weak)?.is_some()
        && !crate::unify::private_constructor(check, weak)?)
}
