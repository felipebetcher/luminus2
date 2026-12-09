//! The calls the search writes: what a call gives last and the requests
//! of its binders (`CallInWork`), and the drivers of the rules of a call,
//! a part and a tuple, the fuel and the casts of proofs.
//!
//! Time: for a call, O(the requests squared) counts of candidates.

use crate::search::same_token;
use crate::view::Tokens;
use crate::view::TokensKept;
use luminus_checker_asking::token_requests::{Head, given_last_in};
use luminus_checker_asking::token_requests::{Held, read};
use luminus_checker_asking::unify::is_fact;
use luminus_checker_asking::view::AskingKept;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Refused;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::members::Members;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_state::waited::{AnswerOrWait, Reader, Waited};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::Unknown;
use luminus_rules::{Local, Value};

pub mod called;
pub mod checked;
pub mod fuel;
pub mod proof_casts;

/// The head of the former that plays a role of the library.
/// A role offered: none where the run plays none, and no token is of it.
pub(crate) fn role_head(check: &mut Members<'_>, role: Role) -> Option<Head> {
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
    /// The unknown made for each binder left out that the result names,
    /// by position, where the place of the call met its result ahead of
    /// the binder's turn (`checked.rs`, `result_met`).
    pub(crate) ahead: Vec<(usize, luminus_rules::MadeAhead)>,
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
            ahead: Vec::new(),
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

/// Notes the unknowns made for binders left out ahead of their turn
/// (`checked.rs`, `result_met`).
pub(crate) fn made_ahead(check: &mut TokensKept<'_>, made: Vec<(usize, luminus_rules::MadeAhead)>) {
    check.frames.change_last::<CallInWork, ()>(|call| {
        let before = std::mem::replace(&mut call.ahead, made);
        ((), Box::new(|call| call.ahead = before))
    });
}

/// Gives in its turn each binder at `positions` that the call would give
/// last: the place of the call met its result, which reaches it
/// (`checked.rs`, `result_met`), so the search reads what the type
/// expected fixed of it and not a variable that stands for it.
pub(crate) fn given_in_turn(check: &mut TokensKept<'_>, positions: Vec<usize>) {
    check.frames.change_last::<CallInWork, ()>(|call| {
        let before: Vec<(usize, bool)> = positions
            .iter()
            .filter_map(|&at| Some((at, std::mem::replace(call.last.get_mut(at)?, false))))
            .collect();
        (
            (),
            Box::new(move |call| {
                for (at, last) in before {
                    call.last[at] = last;
                }
            }),
        )
    });
}

/// The unknown made for the binder at `position` ahead of its turn, if
/// one was.
pub(crate) fn ahead_of(
    check: &TokensKept<'_>,
    position: usize,
) -> Option<luminus_rules::MadeAhead> {
    let call = check.frames.last::<CallInWork>()?;
    call.ahead
        .iter()
        .find(|(at, _)| *at == position)
        .map(|&(_, made)| made)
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
pub(crate) fn asked_empty(check: &mut Tokens<'_, '_>, type_: Value) -> Stopping<()> {
    // A type not known yet notes nothing, as before it is read.
    let asked = cell_asked_empty(&mut check.asking(), type_);
    let cell = Waited::read_again_by(asked, check.checker, Reader::Search)?;
    let Some(Some(cell)) = cell else {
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
pub(crate) enum Left {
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
pub(crate) fn requests(check: &mut Tokens<'_, '_>) -> Stopping<Vec<(usize, Value, Left)>> {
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
            .keeping()
        {
            // One that mentions an unknown that is no open argument of the
            // call, or whose head is a binder the call leaves open, waits
            // for the end of its statement.
            Ok(AnswerOrWait::Answer(luminus_rules::Held::Tracked)) => {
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
            Ok(AnswerOrWait::Waits(_)) => {
                asked.push((position, type_, Left::ToItsStatementEnd));
            }
            Ok(AnswerOrWait::Answer(_)) | Err(Refused { .. })
                if is_fact(&mut check.asking(), type_)? =>
            {
                asked.push((position, type_, Left::No));
            }
            Ok(AnswerOrWait::Answer(_)) | Err(Refused { .. }) => {}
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
