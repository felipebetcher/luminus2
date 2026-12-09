//! A step that waits, and the place kept for it; a request the deciders
//! cannot answer yet among them (`language/tokens.md`, A request that
//! waits).
//!
//! **The place of a step that waits.** A step that waits on an unknown
//! is taken up later, after terms were written around where it stood,
//! and what it writes in front of its statement, a move, a call bound in
//! front, a constant, must still stand there, in the order of the source.
//! So where code runs and a statement stands, the step is kept with a
//! place (`reserve_place`): a statement reserved in front of the
//! statement in work (`in_front::reserved_local`, `Check::reserve`), of
//! the tuple type of the step's type and an unknown type, opened at once
//! into two names. The first is the step's term where it stood; the
//! second holds what the block of the place will leave. Taken up, the
//! step is walked in a block that is the value of that statement
//! (`place_written`): what it writes in front is a statement of the
//! block, its term is bound there and is the first field, and the tokens
//! the block leaves are the second. A step that ends its path, a call of
//! a loop or an end of a branch whose ends meet, needs no statement: what
//! it writes stands in front of it, in a block whose value it is
//! (`luminus_checker`, `taken_up.rs`, `in_its_place`). A step that stood
//! where nothing runs has no place, and writes nothing in front.
//!
//! **Where it waits.** A request whose token is chosen, but whose part
//! the deciders cannot compare with the part asked, the same or below,
//! because a hypothesis they read waits on an unknown (`moves.rs`,
//! `part_compared`), is deferred: nothing is written, since which move
//! answers it, the cast or the split, is what the comparison decides.
//!
//! **What it reserves.** Its moves are a step kept with a place, as
//! above, whose term is the token asked (`TokensStep::Moves`,
//! `keep_moves`): the binder of the call is the first name, so the call
//! is written whole now, and nothing after it waits on its token. The
//! step is taken up at its mark when the unknown the comparison waited
//! on is solved, and its moves are the statements of the block, written
//! from where the search stopped. So the moves stand in the term where
//! the request stood, and the replay counts them there, before every
//! statement that came after it, whenever they were written.
//!
//! **What a later request sees.** The deferred request claims its token
//! (`Claim`, which this crate keeps, in the order claimed, and an attempt
//! given up drops): no candidate list holds a claimed token
//! (`request.rs`, `sorted`). A request left to the end of its statement
//! whose type is not known yet, as `state: A.State(instance)` before the
//! default of `A`, claims what its type may come to (`claimed_by_type`).
//! A later request that a claim could answer, at an address not proved
//! apart, reads what that one takes where it stands, so it presses the
//! claim (`claims_wait`, `stages.rs`, `pressed`): the comparisons it waits on are asked at last, as the
//! end of the definition asks them, and the defaults it waits on given, as
//! where its statement ends. Only where the claim still holds does the
//! later request wait on it, reserving its moves the same way and claiming
//! the same token after it. So requests at one token are answered in the
//! order of the source whatever order their waits are woken in. A claim
//! counts where its mark stands on the path to where the search stands, as
//! a use does (`index.rs`, `on_the_path`), so one in another branch of a
//! `match` binds nothing; it ends when the request is answered. Its
//! moves are taken up once what its answer reads is fixed, so they are
//! answered there and wait on nothing again (`language/tokens.md`, Where
//! the search runs).
//!
//! **A request left to the defaults of its statement** (`left_to_a_default`)
//! waits on every binder left out whose default is not given yet that its
//! answer reads: those its type holds, and those the tokens of its head in
//! scope hold, which its mend may take (`lib.rs`, `defaults_read`). It is
//! kept on the first, its claim presses each in turn, and where one is
//! solved its moves are taken up only once none is left open
//! (`TokensStep::waits_still`; `luminus_checker`, `steps.rs`,
//! `drain_since`). The defaults are given one at a time, each followed by
//! what it woke, as Lean resumes its postponed problems after each default
//! instance; so moves taken up after the first would read the next open
//! and wait again inside their place, whose statement is then settled
//! before its value is known.
//!
//! **Where paths meet** what a path leaves is read where it stands (an end
//! of a `match`, `luminus_checker`, `meetings.rs`, `met`; a call of a loop, `luminus_checker`, `loop_heads.rs`,
//! `path`), and the rest of the block is read under it, while the second
//! name of a reservation has no type until its moves are written. So the
//! claims of moves reserved on the path are pressed there first
//! (`pressed`); one that still holds is LUS2002 for what it waits on,
//! where that was left out, the error the end of the definition would
//! give. The comparison of what the paths leave then has no case of its
//! own.
//!
//! **Where it comes from.** Lean 4 keeps an instance problem that fails
//! as a synthetic metavariable and retries it only once a metavariable
//! its goal read is assigned (`Stopping/SyntheticMVars.lean`,
//! `isStuckTCUnchanged`), and Agda keeps `FindInstance` as a constraint
//! with a blocker woken by the assignment (`Constraints.hs`,
//! `wakeupConstraints`): here the step hangs on the list of the unknown
//! (`luminus_checker_state`, `unknowns.rs`). Their pending problem writes nothing until it is
//! solved; a request's moves are statements that must stand before the
//! later ones, so it reserves them. VeriFast takes a chunk whole where the
//! fraction asked is equal, splits it where `0 < t < coef`, and fails
//! otherwise, asked of the prover at once (`assertions.ml`, `match_coef`),
//! as Viper's Silicon asserts the shortfall of `PermMinus` at once
//! (`ChunkSupporter.scala`): their prover holds every fact when it is
//! asked, where a fact here may read an unknown of the checker not solved
//! yet. A part is positive, so the rest of a split is no zero part, and
//! the choice of the move waits with the comparison.
//!
//! A point that must have the answer presses it: Lean runs the default
//! instances and reports what is still stuck where it synthesizes with
//! `postpone := .no` (`synthesizeSyntheticMVars`), and GHC defaults its
//! wanted constraints at the end of a binding group. Here a later request
//! that reads what the waiting one takes, and a reading of what a path
//! leaves, press it by the last step of unification and the defaults,
//! which a binding by a pattern already presses (`stages.rs`,
//! `pattern_asks`). None of those postpones what takes a linear resource:
//! a resource-managing search threads what is left as an input and an
//! output of each goal (Hodas, Cervesato and Pfenning, the IO system of
//! Lolli), as the index does for a path, and a postponed request keeps
//! the threading whole only by holding its output place, the statement
//! reserved, and its input, the claim, from the start.
//!
//! **Where its moves stand.** A move is bound in front of the statement
//! in work wherever a sequence stands to take it and no type is around,
//! where nothing runs too, as in an argument held `ghost`
//! (`address.rs`, `cast_in_front`): the moves of a request that waits
//! have a place there (`reservable_for_moves`). In a type, or with no
//! sequence in front, a request that chose its token is kept where its
//! binder is asked again, with no place (`deferred_here`), and answered
//! there as it stands once what it waits on is solved; one a claim keeps
//! waiting waits as a request whose type is not known does, for the end
//! of its statement, where the stage of the token answers it as it stands
//! once the claim's moves are written.
//!
//! **A request never answered.** The unknown it waited on is never
//! solved, and the end of the definition says "cannot infer" (LUS2002)
//! for the oldest unknown left, where it was made: what to write. Where
//! the unknown is solved and the part asked is then short, LUS4019 stands
//! at the call, where the step is taken up.
//!
//! Time: a place is the tuple type of two types, one statement reserved
//! and opened into two names, and where it is written one statement more
//! and the tuple of the tokens it leaves, O(the scope its block binds); a
//! deferral is a place and one claim; a request asks the claims open, O(the
//! requests waiting), each a comparison of two addresses; a press asks
//! the comparisons that wait on what the claims wait on, each once; the moves
//! taken up cost what they would have cost at once, and the tuple of the
//! tokens left, O(the tokens of the scope). Space: a claim and a step for
//! each request waiting.

use crate::call::Answer;
use crate::in_front::Reservation;
use crate::moves::{Taken, content_taken, held_local, part_taken, token_walked};
use crate::search::answered;
use crate::search::errors::budget;
use crate::search::request::{Same, same_argument};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::token_requests::is_open;
use luminus_checker_asking::token_requests::{Asked, Held, read};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::Answered as _;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::checker::node as at_node;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::unknowns::{PlaceOfMoves, Waiting, Waits};
use luminus_checker_state::waited::{ForGood, Waited};
use luminus_names::names::At;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::terms::{Read as _, Unknown};
use luminus_rules::{Expected, Typed};
use luminus_rules::{Fresh, Local, Value};

/// A request whose moves wait, as `TokensStep::Moves` keeps it: its call, its
/// type, the tuple type of the statement reserved for its moves, and the
/// token it takes of where the search chose one.
pub struct Moves {
    node: Node,
    type_: Value,
    /// The unknown the place kept for the moves is, and its first name,
    /// the token, once it is.
    place: Option<(Unknown, Local)>,
    from: Option<Held>,
    /// The binders of defaults its answer reads beside the one it is kept
    /// on, where it was left to them (`left_to_a_default`): it is taken
    /// up once each is fixed (`TokensStep::waits_still`).
    then: Vec<Unknown>,
}

/// A request deferred, or blocked by a claim, at a call: the statement
/// reserved in front for its moves, its step kept on `on`, and its token
/// claimed. Where no statement stands to reserve moves in, as where
/// nothing runs, one that chose its token is kept where its binder is
/// asked again (`deferred_here`), and one a claim keeps waiting waits for
/// the end of its statement (`Answer::AtItsStatementEnd`).
pub(crate) fn deferred(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    from: Option<Held>,
    on: Unknown,
) -> Stopping<Answer> {
    deferred_typed(check, node, (type_, None), from, on)
}

/// As `deferred`, the first field of the place of its moves, the token,
/// of the type `first` where it is given: the request as asked, where no
/// binder of a call is asked again to give its type.
// tidy(waits carried): keeps: the maker of a deferred answer, kept on its unknown
pub(crate) fn deferred_typed(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (type_, first): (Value, Option<Value>),
    from: Option<Held>,
    on: Unknown,
) -> Stopping<Answer> {
    let held = from.clone();
    Ok(
        match kept_and_claimed(check, node, (type_, first), from, (on, Vec::new()), false)? {
            Some(kept) => Answer::Moved(kept.names[0]),
            None => match held {
                Some(held) => Answer::Deferred { held, on },
                None => Answer::AtItsStatementEnd { moves: None },
            },
        },
    )
}

/// The moves of a request kept in a place reserved in front of the
/// statement in work until `on` is solved (`keep_moves`), and what it
/// claims: the token it chose; or, blocked, the token the claim before it
/// holds, after it; or, where that claim holds none or no claim blocks
/// it, what its own type may come to. None where no statement stands to
/// reserve moves in, as where nothing runs.
fn kept_and_claimed(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (type_, first): (Value, Option<Value>),
    from: Option<Held>,
    (on, then): (Unknown, Vec<Unknown>),
    left: bool,
) -> Stopping<Option<MovesKept>> {
    let at = at_node(node);
    let Some(statement) = reservable_for_moves(check) else {
        return Ok(None);
    };
    let token = match &from {
        Some(held) => Some(held.clone()),
        None => match read(&mut check.asking(), type_)? {
            Some(asked) => blocking(check, node, &asked)?.and_then(|(_, held)| held),
            None => return Err(luminus_rules::Wrong::malformed().into()),
        },
    };
    let claimed_type = token.as_ref().map_or(type_, |held| held.type_);
    let made = luminus_checker_state::checker::unknowns(check.checker).made();
    let moves = Moves {
        node,
        type_,
        place: None,
        from,
        then: then.clone(),
    };
    let kept = keep_moves(check, (statement, first), moves, on, at)?;
    check.tokens.claim(Claim {
        token,
        type_: Some(claimed_type),
        at: kept.mark,
        until: kept.until,
        on,
        then,
        reserved: true,
        left_from: left.then_some(made),
    });
    Ok(Some(kept))
}

/// A request left to the end of its statement whose type holds a binder
/// of a call left out whose default is not given yet, the first of
/// `binders`, the defaults its answer reads (`lib.rs`, `defaults_read`;
/// `language/tokens.md`, Where the search runs). Where its statement
/// ends, a token as it stands that alone answers it fixes the binder;
/// where none or several do, the defaults are given, and the request is
/// answered once they are fixed, as where it stands, with its moves. So
/// its moves are kept from here, in a place in front of the statement in
/// work, until every one of those binders is solved, and the request
/// claims what its type may come to, as one deferred does (`deferred`):
/// a later request that reads the claim presses each in turn (`claim_waits_on`).
/// Where its statement ends it is the token the place gives, and is
/// answered as it stands where its moves stand (`search/stage.rs`, `token`),
/// whatever fixed the binder. Where no statement stands to hold moves it
/// is left as any other, answered as it stands. O(1) beside the types
/// written.
pub(crate) fn left_to_a_default(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    binders: Vec<Unknown>,
) -> Stopping<Answer> {
    let Some((&binder, then)) = binders.split_first() else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let kept = kept_and_claimed(
        check,
        node,
        (type_, None),
        None,
        (binder, then.to_vec()),
        true,
    )?;
    Ok(Answer::AtItsStatementEnd {
        moves: kept.map(|kept| PlaceOfMoves {
            token: kept.names[0],
            stands_at: kept.mark,
        }),
    })
}

/// A request that chose its token and waits where nothing runs, where no
/// statement stands in front to hold its moves: its step is kept with no
/// place, an unknown standing for the token at its binder, and its token
/// claimed, as a request whose moves have a place is. Taken up once `on`
/// is solved, it is answered as it stands (`language/tokens.md`, A
/// request that waits): its moves are then values where it stands, which
/// a look does not take (LUS4021). O(1) beside the types written.
pub(crate) fn deferred_here(
    check: &mut Tokens<'_, '_>,
    node: Node,
    expected: Expected,
    held: Held,
    on: Unknown,
) -> Stopping<Typed> {
    let at = at_node(node);
    let moves = Moves {
        node,
        type_: expected.type_(),
        place: None,
        from: Some(held.clone()),
        then: Vec::new(),
    };
    let (typed, postponed) = postponed(
        check,
        (TokensStep::Moves(Box::new(moves)), None),
        Some(expected),
        at,
    )?;
    let (until, mark) = (postponed.placeholder, postponed.later.stands_at());
    keep(check, postponed, on, at);
    check.tokens.claim(Claim {
        token: Some(held.clone()),
        type_: Some(held.type_),
        at: mark,
        until,
        on,
        then: Vec::new(),
        reserved: false,
        left_from: None,
    });
    Ok(typed)
}

/// The token for the binder of a request whose moves wait: the name of
/// the first field of the statement reserved for them, at the type of
/// the binder.
pub(crate) fn moved_token(
    check: &mut Tokens<'_, '_>,
    node: Node,
    token: Local,
    expected: Expected,
) -> Stopping<Typed> {
    check
        .tokens
        .logs
        .asked_at_binder
        .insert(token, expected.type_());
    let token = check.typing().variable(Fresh::NEW, token)?;
    crate::call::checked::checked(check, node, token, expected)
}

/// The moves of a request taken up once what it waited on is solved:
/// the token asked, its moves written in front of it in their place
/// (`place_written`, which hands out the tokens they leave), or, with no
/// place, where it stands. Answered as where it stands, it may be
/// answered as there by a fact or by the contradiction in scope, which
/// take no token (`called.rs`, `answered_last`). They are taken up once
/// what they read is fixed, so an answer that waits again is malformed.
// tidy(waits carried): answers now: moves taken up read only what is fixed
fn moves_answered(check: &mut Tokens<'_, '_>, moves: Moves) -> Stopping<Typed> {
    let Moves {
        node,
        type_,
        place,
        from,
        then: _,
    } = moves;
    // The request at the type of its binder, as the call asked it again
    // after the search: what the binders given last left open is open in
    // it (`moved_token`). Where the call has not asked it yet, the type
    // of the request the call made where a default fixed what it read,
    // or its type at the search, whose binders given last still stand
    // for themselves. A request with no place was kept at its binder, at
    // that type.
    let type_ = match place {
        Some((until, token)) => match check.tokens.logs.asked_at_binder.get(&token) {
            Some(&asked) => asked,
            None => asked_again(check, until).unwrap_or(type_),
        },
        None => type_,
    };
    let answer = match from {
        Some(held) => match taken_from(check, node, type_, held)? {
            Taken::Held(held) => Answer::Held(held),
            Taken::Waits { .. } => return Err(luminus_rules::Wrong::malformed().into()),
        },
        None => answered(check, node, type_, &[])?,
    };
    let token = match answer {
        Answer::Held(held) => held,
        // A fact is copied: the value found, and no use is counted.
        Answer::Fact(value) => {
            return luminus_rules::Typing::part_apart(check, |check| {
                Ok(check.checker.rules.writing().written_typed(value)?)
            });
        }
        // The contradiction answers, as where the call stood.
        Answer::Refuted(at) => {
            let expected = check.typing().as_type(at.unwrap_or(type_))?;
            return crate::call::called::contradiction_answers(
                &mut check.searching(),
                node,
                expected,
            );
        }
        Answer::AtItsStatementEnd { .. }
        | Answer::Built
        | Answer::Moved(_)
        | Answer::Deferred { .. } => {
            return Err(luminus_rules::Wrong::malformed().into());
        }
    };
    token_walked(check, &token)
}

/// A step taken up in the place kept for it (`reserve_place`): a block in
/// front of the statement it stood in, whose statements are what the
/// step writes in front, and whose value is the step's term and the
/// tuple of the tokens the block leaves, those a place kept inside it
/// will leave among them. So what the step writes in front stands where
/// its statement stood, in the order of the source, whenever it is
/// written. The term is bound in the block and named, unless it is a
/// name already or, where `apart` says so, the token a request's moves
/// give, which stands wherever the tuple takes it. The value of the
/// step's term goes in `term_given` where the term, apart from what was
/// written in front of it, is a term: where the block gives a new value
/// by a call that is no term in front of it, what of that value stands
/// in scope is known of the name (`Check::settle_reserved`). Time: the
/// tuple of the tokens left, O(the scope the block binds).
pub fn place_written<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    (expected, node, text, apart): (Expected, Option<Node>, &str, bool),
    term_given: &mut Option<Value>,
    walk: impl FnOnce(&mut L) -> Stopping<Typed>,
) -> Stopping<Typed> {
    crate::in_front::body(check, (expected, None), |check| {
        let depth = check.checker().scope.entries().len();
        // The step is walked where it stood, and bound in the block, as
        // a part bound in front of its statement: its name is the first
        // field, and the rest is what the block leaves beside it. A term
        // that is a name already, as a token its moves gave, is that
        // field as it is, apart where the tuple takes it.
        let began = check.checker().rules.counting().began();
        let term = walk(check)?;
        let check = &mut check.tokens();
        // What the step wrote in front is held by the block's sequence:
        // what was typed since `began` is the term's own.
        if check.checker.rules.count_kept().front_needed(&began) == luminus_rules::Verdict::Term {
            *term_given = Some(check.typing().value(&term)?);
        }
        let named = if apart {
            check.checker.rules.counting().began_unused(began)?;
            First::Named(term)
        } else {
            let stands = node.map(at_node);
            let local = crate::in_front::bound_as(check, (text, stands), began, term)?
                .ok_or(luminus_rules::Wrong::malformed())?;
            First::Bound(local)
        };
        let mut first = Some(named);
        crate::call::checked::tupled(check, expected, 2, |check, parameter| {
            let rest = first.is_none();
            let part = match first.take() {
                Some(First::Named(term)) => term,
                Some(First::Bound(local)) => check.typing().variable(Fresh::NEW, local)?,
                // What the block leaves, read once its first field took
                // the step's term: a token that term is, or holds, is
                // spent by then, whatever name the term goes by.
                None => {
                    let left = left_in_place(check, depth)?;
                    let parts = parts_named(check, depth, &left)?;
                    let rest = rest_type_of(check, &parts, &left)?;
                    let mut tokens = left.iter();
                    let mut named = parts.iter();
                    crate::call::checked::tupled(
                        check,
                        rest,
                        parts.len() + left.len(),
                        |check, field| {
                            let part = match named.next() {
                                Some(&local) => check.typing().variable(Fresh::NEW, local)?,
                                None => {
                                    let held =
                                        tokens.next().ok_or(luminus_rules::Wrong::malformed())?;
                                    token_walked(check, held)?
                                }
                            };
                            fitted(check, node, part, field.expected)
                        },
                    )?
                }
            };
            // What the block leaves fixes the type of the second name, and
            // a request that waits for the step reads it: what that wakes
            // is taken up once the step's place is written, not inside it.
            if rest {
                return fitted(check, None, part, parameter.expected);
            }
            fitted(check, node, part, parameter.expected)
        })
    })
}

/// The first field of a place's block: the step's term where it is a
/// name or a token the step names, a part apart, or the name the block
/// bound it to.
enum First {
    Named(Typed),
    Bound(Local),
}

/// A part of a place's block at the type its tuple asks: where the
/// step has a node, where it meets its type there (`checked::checked`),
/// which takes up what the meeting woke; otherwise by the rule alone.
fn fitted(
    check: &mut Tokens<'_, '_>,
    node: Option<Node>,
    part: Typed,
    expected: Expected,
) -> Stopping<Typed> {
    if let Some(node) = node {
        return crate::call::checked::checked(check, node, part, expected);
    }
    crate::call::checked::by_rule(check, part, expected)?
        .answer()
        .ok_or(luminus_rules::Wrong::malformed().into())
}

/// What a block of a place leaves, bound since the scope stood at
/// `depth`: the tokens no use spent, and the second name of each place
/// kept inside it whose type is not known yet, which holds the tokens its
/// own block will leave.
fn left_in_place(check: &mut Tokens<'_, '_>, depth: usize) -> Stopping<Vec<Held>> {
    // A token the block binds is used only inside it, and every use there
    // is on the path to its end: the search reads it so, and not where
    // the step stood, where the path ends before the block's own uses.
    // A token bound before the block is not asked: read so, its path
    // would hold what was written after the step, and a request that
    // waits is answered as where it stands, its moves in front of its
    // statement (`language/tokens.md`, A request that waits).
    let standing = luminus_checker_state::path_index::StandingAt(None);
    let live = luminus_structures::setting::with(check, standing, |check| {
        luminus_checker_asking::unify::live_held_of(&mut check.asking(), |_, position, _| {
            Ok(position >= depth)
        })
    });
    let mut left: Vec<Held> = live?.into_iter().map(|(_, held)| held).collect();
    for position in depth..check.checker.scope.entries().len() {
        let local = check.checker.scope.entries()[position].local;
        let type_ = check.checker.rules.local_type(local);
        if check.tokens.logs.rests.contains(&local)
            && check.checker.rules.converting().waits_on(type_)?.is_some()
        {
            left.push(held_local(&mut check.checker.rules, local)?);
        }
    }
    Ok(left)
}

/// The locals the block of a place binds, since the scope stood at
/// `depth`, that the types of the tokens it leaves name, at any depth, in
/// the order of the scope: the parts a meeting in the block opened, as
/// the entry of a log, which the tuple of what the block leaves holds
/// before its tokens, so that their types are written outside the block
/// (`rest_type_of`). Each is erased: a value that runs is no part.
/// O(the locals of the block times the types named).
fn parts_named(
    check: &mut Tokens<'_, '_>,
    depth: usize,
    left: &[Held],
) -> Stopping<Vec<Local>> {
    let mut types: Vec<Value> = left.iter().map(|held| held.type_).collect();
    let mut parts = Vec::new();
    for position in (depth..check.checker.scope.entries().len()).rev() {
        let local = check.checker.scope.entries()[position].local;
        if left.iter().any(|held| held.local == local) {
            continue;
        }
        let mut named = false;
        for &type_ in &types {
            if check.checker.rules.converting().names_local(type_, local)? {
                named = true;
                break;
            }
        }
        if !named {
            continue;
        }
        let held = check.checker.rules.converting().held_local(local);
        let held = luminus_checker_state::checker::Reading::refused_as_none(held);
        if !matches!(
            luminus_checker_state::waited::Waited::keeping(held)?,
            luminus_checker_state::waited::AnswerOrWait::Answer(Some(luminus_rules::Held::Ghost))
        ) {
            continue;
        }
        types.push(check.checker.rules.local_type(local));
        parts.push(local);
    }
    parts.reverse();
    Ok(parts)
}

/// The tuple type of what a block of a place leaves: the parts its tokens
/// name (`parts_named`), erased, then the tokens, each type written over
/// the binders before it in place of the locals they stand for
/// (`luminus_checker_asking`, `heads.rs`, `Rebinding`). O(the types
/// written).
fn rest_type_of(
    check: &mut Tokens<'_, '_>,
    parts: &[Local],
    left: &[Held],
) -> Stopping<Expected> {
    let mut types: Vec<Value> = Vec::with_capacity(parts.len() + left.len());
    let mut locals: Vec<Option<Local>> = Vec::with_capacity(parts.len() + left.len());
    for &local in parts {
        types.push(check.checker.rules.local_type(local));
        locals.push(Some(local));
    }
    for held in left {
        types.push(held.type_);
        locals.push(None);
    }
    let rebinding = luminus_checker_asking::heads::Rebinding::standing_for(locals);
    let level = luminus_checker_asking::heads::WriterLevel::now(&check.asking());
    let count = parts.len();
    let tuple = luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            let type_ = rebinding.written(check.checker, types[position], level, position)?;
            Ok(luminus_rules::BinderPart {
                name: None,
                mark: (position < count).then_some(luminus_rules::terms::Class::Ghost),
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(luminus_rules::DefaultPart::Written),
        |check, _, local| check.checker.scope.enter(None, local),
    );
    Ok(check.typing().as_expected(&tuple?)?)
}

/// The type of the request left to the defaults of its statement whose
/// claim the place `until` ends, where its call asked its binder again
/// (`request_left_to_defaults`): the type of the binder there. None for a
/// request that was not left to them, and before the call asks it.
/// O(the claims, and the unknowns made after its claim up to its
/// request).
fn asked_again(check: &mut Tokens<'_, '_>, until: Unknown) -> Option<Value> {
    let claim = check
        .tokens
        .claims()
        .iter()
        .rev()
        .find(|claim| claim.until == until)?;
    let (from, at) = (claim.left_from?, claim.at);
    let request = request_left_to_defaults(check.checker, from, at)?;
    check.checker.rules.converting().entry_type(request)
}

/// What a request takes of the token it chose: its part, then, at an
/// address, its content; or the token and what a comparison waits on.
// tidy(waits carried): passes: a move that waits passes up unchanged, which the moves taken up refuse
fn taken_from(check: &mut Tokens<'_, '_>, node: Node, type_: Value, held: Held) -> Stopping<Taken> {
    let asked = read(&mut check.asking(), type_)?.ok_or(luminus_rules::Wrong::malformed())?;
    let position = asked.roles.part.ok_or(luminus_rules::Wrong::malformed())?;
    let address = asked.roles.address.map(|at| asked.arguments[at]);
    let held = match part_taken(check, node, &asked, address, held, position, true)? {
        Taken::Held(held) => held,
        waits @ Taken::Waits { .. } => return Ok(waits),
    };
    match (asked.roles.address, asked.roles.content) {
        (Some(_), Some(content)) => {
            content_taken(check, node, &asked, held, content, (true, false))
        }
        _ => Ok(Taken::Held(held)),
    }
}

/// The tuple type of these types, its binders unnamed.
fn tuple_type_of(check: &mut Tokens<'_, '_>, types: &[Value]) -> Stopping<Expected> {
    let depth = check.checker.scope.entries().len();
    let tuple = luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            Ok(luminus_rules::BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check
                    .checker
                    .rules
                    .writing()
                    .written_typed(types[position])?,
            })
        },
        |_, _, _, _| Ok(luminus_rules::DefaultPart::Written),
        |check, _, local| check.checker.scope.enter(None, local),
    );
    check.checker.scope.leave(depth);
    Ok(check.typing().as_expected(&tuple?)?)
}

/// The claims that hold where the search stands: open, their mark on the
/// path, and not of a walk in work around the search (`walked`).
fn holding(check: &mut Tokens<'_, '_>) -> Vec<Claim> {
    let claims = check.tokens.claims().to_vec();
    claims
        .into_iter()
        .filter(|claim| {
            !check.tokens.in_its_walk(claim.until)
                && !check.checker.rules.entry_given_up(claim.until)
                && check.checker.rules.writer().solution(claim.until).is_none()
                && claim.at.is_none_or(|at| {
                    luminus_checker_state::path_index::on_the_path(check.checker, at)
                })
        })
        .collect()
}

/// The requests left to the defaults of their statement whose claims
/// wait on one of `binders` and still hold (`left_to_a_default`): pressed,
/// each is answered first as the end of its statement answers it, by a
/// token as it stands, which fixes the binder (`stages.rs`, `press`).
/// O(the claims, and for each such the unknowns made after it up to its
/// request).
pub(crate) fn requests_left_to(check: &mut Tokens<'_, '_>, binders: &[Unknown]) -> Vec<Unknown> {
    let claims: Vec<(usize, Option<u32>)> = check
        .tokens
        .claims()
        .iter()
        .filter(|claim| {
            open(&check.checker.rules, claim.until)
                && std::iter::once(&claim.on)
                    .chain(&claim.then)
                    .any(|on| binders.contains(on))
        })
        .filter_map(|claim| Some((claim.left_from?, claim.at)))
        .collect();
    let mut requests = Vec::new();
    for (from, at) in claims {
        if let Some(request) = request_left_to_defaults(check.checker, from, at)
            && open(&check.checker.rules, request)
        {
            requests.push(request);
        }
    }
    requests
}

/// The request of a claim left to the defaults of its statement: the
/// first unknown made from `from` whose moves stand at `at`.
fn request_left_to_defaults(
    check: &mut Checker<'_>,
    from: usize,
    at: Option<u32>,
) -> Option<Unknown> {
    let unknowns = luminus_checker_state::checker::unknowns(check);
    (from..unknowns.made()).find_map(|index| {
        let entry = unknowns.at(index);
        let luminus_checker_state::unknowns::Purpose::Token {
            moves: Some(place), ..
        } = entry.role
        else {
            return None;
        };
        (place.stands_at == at).then_some(entry.unknown)
    })
}

/// What the request that holds the claim ending at `until` waits on: the
/// first of the unknowns it waits on not solved yet, which pressing it
/// can fix; none where each is, and its moves wait for the walk to take
/// them up.
pub(crate) fn claim_waits_on(check: &Tokens<'_, '_>, until: Unknown) -> Option<Unknown> {
    check
        .tokens
        .claims()
        .iter()
        .rev()
        .find(|claim| claim.until == until)
        .and_then(|claim| claim.waits_on(check))
}

/// The unknown whose solution ends the claim on a token in hand, where a
/// claim holds it here.
pub(crate) fn claimed(check: &mut Tokens<'_, '_>, local: Local, path: &[u32]) -> Option<Unknown> {
    holding(check)
        .into_iter()
        .rev()
        .find(|claim| {
            claim
                .token
                .as_ref()
                .is_some_and(|token| token.local == local && token.path == path)
        })
        .map(|claim| claim.until)
}

/// Whether a claim that holds here is on a token at or below `path` in
/// `local`, or in a local that stands for the same one outside (a
/// binder of a join point or a loop): a reading of that place reads
/// what the claim takes, so it presses the claim first
/// (`luminus_checker`, `meeting.rs`, `pressed_where_claimed`).
/// O(the claims).
pub fn claim_holds_in(check: &mut Tokens<'_, '_>, local: Local, path: &[u32]) -> bool {
    let origin = check.checker.scope.origin_of(local);
    holding(check).iter().any(|claim| {
        claim.token.as_ref().is_some_and(|token| {
            check.checker.scope.origin_of(token.local) == origin && token.path.starts_with(path)
        })
    })
}

/// The claim a request waits on: the latest that holds here on what may
/// be a token of its former, at an address not proved apart from the one
/// asked; with the token claimed, where one is. A claim whose type has no
/// head yet may come to any former, and so may the claim of a call whose
/// callee's type is not known (`claim_of_a_call`): what its requests may
/// come to is a token in hand where it stands, so it blocks only a
/// request of a former some token bound before its mark has. A token
/// made since, as the access a `Frozen` gives a read, is no token the
/// claim may take.
pub(crate) fn blocking(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
) -> Stopping<Option<(Unknown, Option<Held>)>> {
    let mut in_hand = None;
    for claim in holding(check).into_iter().rev() {
        let Some(type_) = claim.type_ else {
            let live = match in_hand.take() {
                Some(live) => live,
                None => crate::search::request::candidates(check, asked.key())?.0,
            };
            let stood = live.iter().any(|held| {
                claim.at.is_none_or(|at| {
                    luminus_checker_state::path_index::bound_at(&mut check.checker.rules, held.local)
                        .is_none_or(|(_, bound)| bound < at)
                })
            });
            in_hand = Some(live);
            if !stood {
                continue;
            }
            return Ok(Some((claim.until, claim.token)));
        };
        let Some(theirs) = read(&mut check.asking(), type_)? else {
            if check.checker.rules.converting().waits_on(type_)?.is_some() {
                return Ok(Some((claim.until, claim.token)));
            }
            continue;
        };
        if theirs.head != asked.head {
            continue;
        }
        if let Some(function) = asked.function {
            let same = match theirs.function {
                Some(other) => check.asking().converts_where_it_stands(other, function)?,
                None => false,
            };
            if !same {
                continue;
            }
        }
        if let (Some(at), Some(their_at)) = (asked.roles.address, theirs.roles.address) {
            let (address, their_address) = (asked.arguments[at], theirs.arguments[their_at]);
            if !is_open(&mut check.asking(), address)? {
                let asked_address =
                    luminus_checker_asking::addresses::read(&mut check.asking(), address)?;
                let held_address =
                    luminus_checker_asking::addresses::read(&mut check.asking(), their_address)?;
                // A claim blocks at an address not proved apart
                // (`language/tokens.md`, A request that waits): one whose
                // decision waits is not, and blocks.
                let blocks = ForGood::BlocksUntilProvedApart;
                match crate::search::relation::relation(check, node, &asked_address, &held_address)
                    .answered_for_good(blocks)?
                {
                    Some(crate::search::relation::Relation::Apart) => continue,
                    Some(crate::search::relation::Relation::Other) => {
                        if let Some(Same::Apart) = same_argument(
                            check,
                            node,
                            asked.types[at],
                            their_address,
                            address,
                            true,
                        )
                        .answered_for_good(blocks)?
                        {
                            continue;
                        }
                    }
                    Some(crate::search::relation::Relation::Stopped(spent)) => {
                        return Err(budget(check.checker, node, spent));
                    }
                    Some(_) | None => {}
                }
            }
        }
        return Ok(Some((claim.until, claim.token)));
    }
    Ok(None)
}

/// A request left to the end of its statement whose type waits on a
/// default where the search ran (`luminus_checker`, `call.rs`, `answered_last`), as `state:
/// A.State(instance)` before the default of `A`, claims what its type may
/// come to: a later request it could answer waits for it, so the two are
/// answered in the order of the source, though the later one's statement
/// ends first. It stands where the request stood, and ends when the
/// request is answered.
pub(crate) fn claimed_by_type(
    check: &mut Tokens<'_, '_>,
    type_: Value,
    request: Unknown,
    later: &luminus_rules::Later,
) -> Stopping<()> {
    // Only a type that waits on a default: one a part fixes, as the
    // environment of a lambda (`luminus_checker`, `environment.rs`), is fixed by that part,
    // which the requests inside it are walked in.
    let Some(on) = check.checker.rules.converting().waits_on(type_)? else {
        return Ok(());
    };
    let defaulted = luminus_checker_state::checker::unknowns(check.checker)
        .get(on)
        .is_some_and(|entry| {
            matches!(
                entry.role,
                luminus_checker_state::unknowns::Purpose::Binder {
                    default: Some(_),
                    ..
                } | luminus_checker_state::unknowns::Purpose::Token {
                    default: Some(_),
                    ..
                }
            )
        });
    if !defaulted {
        return Ok(());
    }
    check.tokens.claim(Claim {
        token: None,
        type_: Some(type_),
        at: later.stands_at(),
        until: request,
        on,
        then: Vec::new(),
        reserved: false,
        left_from: None,
    });
    Ok(())
}

/// A call whose callee's type is not known yet holds whatever its
/// requests may come to (`language/tokens.md`, A request that waits): it
/// claims from where it stands, its mark, until it is walked and gives
/// the term its placeholder stands for. A later request on the path
/// presses it, and waits on `on`, what the callee's type waits on, where
/// that is still not fixed, and else on the call's walk; so the requests
/// at one token are answered in the order they are written, whatever
/// order the work takes them in. O(1).
pub fn claim_of_a_call<S>(check: &mut Tokens<'_, '_>, postponed: &Postponed<S>, on: Unknown) {
    check.tokens.claim(Claim {
        token: None,
        type_: None,
        at: postponed.later.stands_at(),
        until: postponed.placeholder,
        on,
        then: Vec::new(),
        reserved: false,
        left_from: None,
    });
}

/// Takes up the walk that fills `placeholder`, the driver's `walk`: what
/// it claimed holds outside it and not inside, where its own requests are
/// asked. The one setter of the walks in work, put back on every path out.
/// O(1) beside `walk`.
pub fn walked<'s, L: crate::view::HoldsTokens<'s>, T>(
    check: &mut L,
    placeholder: Unknown,
    walk: impl FnOnce(&mut L) -> T,
) -> T {
    check.tokens().tokens.walks_in_work().push(placeholder);
    let answer = walk(check);
    check.tokens().tokens.walks_in_work().pop();
    answer
}

/// What a reading of what the path to here leaves, or of what a claim
/// takes, waits on: the first claim that holds on the path whose request
/// waits on an unknown not solved yet, of those that reserved moves where
/// `reserved` says so. The step a place the text names presses
/// (`stages.rs`, `pressed`): where paths meet, LUS2002 for what it waits
/// on where pressing leaves it open, since no later statement fixes it
/// for this path (`luminus_checker`, `meeting.rs`, `pressed`); where a
/// later request reads a claim, that request waits on it (`find_among`).
/// A claim whose request is woken and not taken up yet waits on nothing:
/// its moves are a walk, which the walk takes up.
pub fn claims_wait(check: &mut Tokens<'_, '_>, reserved: bool) -> Stopping<()> {
    for claim in holding(check) {
        if (claim.reserved || !reserved)
            && let Some(on) = claim.waits_on(check)
        {
            return Err(luminus_checker_state::checker::waits(on));
        }
    }
    Ok(())
}

/// A step of the search for tokens that waits on an unknown, kept by
/// this crate (`Tokens::keep_step`) and taken up by the walk in turn with the
/// walks that wait (`luminus_checker`, `steps.rs`, `take_up_alone`).
pub enum TokensStep {
    /// A token of the scope around a lambda, read through its
    /// environment once the type of the environment is solved: the field
    /// of the environment binder, and how a message names the token
    /// (`in_front.rs`, `through`).
    Kept {
        binder: luminus_rules::Local,
        field: u32,
        text: String,
    },
    /// An address of a cell of a some-type walked where an address of a
    /// type that waits is asked: viewed once that type is known
    /// (`checked.rs`, `view_at`).
    View {
        node: Node,
        value: Typed,
        expected: Expected,
        values: Vec<Value>,
    },
    /// The moves of a request for a token whose part the deciders could
    /// not compare yet, written in the statement reserved for them
    /// (`keep_moves`).
    Moves(Box<Moves>),
}

impl TokensStep {
    /// Goes on with the step, where it stood.
    pub fn go_on(self, check: &mut Tokens<'_, '_>) -> Stopping<Typed> {
        match self {
            // The subject of the field is told before the binder is
            // walked, so the use is of that field alone.
            Self::Kept { binder, field, .. } => {
                let subject = check.checker.rules.counting().subject();
                let whole = check.typing().variable(luminus_rules::Fresh::NEW, binder)?;
                let whole = crate::call::checked::inferred_here(&mut check.checker.rules, whole)?;
                Ok(check
                    .typing()
                    .projection(luminus_rules::Fresh::NEW, whole, &subject, field)?)
            }
            Self::View {
                node,
                value,
                expected,
                values,
            } => crate::call::checked::view_at(check, node, value, expected, values),
            Self::Moves(moves) => moves_answered(check, *moves),
        }
    }

    /// What the step still waits on, once what it was kept on is solved:
    /// for the moves of a request left to the defaults of its statement,
    /// the first of the binders its answer reads not fixed yet. Taken up
    /// before, its answer would read that binder open and wait again
    /// inside its place; so it is kept on it instead (`luminus_checker`,
    /// `steps.rs`, `drain_since`). O(those binders).
    pub(crate) fn waits_still(&self, rules: &luminus_rules::Check<'_>) -> Option<Unknown> {
        match self {
            Self::Moves(moves) => moves.then.iter().copied().find(|&on| open(rules, on)),
            Self::Kept { .. } | Self::View { .. } => None,
        }
    }
}

/// Whether an unknown is still open: not solved and not given up.
fn open(rules: &luminus_rules::Check<'_>, unknown: Unknown) -> bool {
    rules.writer().solution(unknown).is_none() && !rules.entry_given_up(unknown)
}

/// A step that waits, with what taking it up reads: the unknown that
/// stands for its term, whose type is the entry's; where it was walked;
/// the statement whose value it stood in, none at the top of a
/// definition; and the place kept for it in front of that one, where
/// code runs (`reserve_place`).
pub struct Postponed<S> {
    pub step: S,
    pub placeholder: Unknown,
    pub later: luminus_rules::Later,
    pub statement: Option<u32>,
    pub place: Option<Place>,
}

impl<S> Postponed<S> {
    /// The same, its step made another.
    pub fn map<T>(self, step: impl FnOnce(S) -> T) -> Postponed<T> {
        Postponed {
            step: step(self.step),
            placeholder: self.placeholder,
            later: self.later,
            statement: self.statement,
            place: self.place,
        }
    }
}

/// The place kept for a step that waits, in front of the statement it
/// stood in (`reserve_place`): the statement reserved, its tuple type,
/// the step's type and the tuple of the tokens its block leaves, and the
/// node of the step, where it has one.
pub struct Place {
    pub reservation: Reservation,
    expected: Expected,
    node: Option<Node>,
    text: String,
}

impl Place {
    /// The tuple type of the statement, the node and how a message names
    /// the step, as `place_written` takes them.
    pub fn written_as(&self) -> (Expected, Option<Node>, &str) {
        (self.expected, self.node, &self.text)
    }
}

/// A step made to wait: the term that stands for it and its type, of
/// `type_` or an unknown where the step finds its type, and what taking
/// it up reads. Where code runs and a statement stands, and `in_front`
/// names the step, a place is kept for it in front of the statement in
/// work (`reserve_place`), and the term is the first name of the place;
/// otherwise the term is the unknown that stands for it, where it
/// stands. A step that ends its path, a call of a loop or an end of a
/// branch, has nothing after it, and writes in front of itself where it
/// is taken up (`luminus_checker`, `taken_up.rs`, `in_its_place`). O(1).
pub fn postponed<S>(
    check: &mut Tokens<'_, '_>,
    (step, in_front): (S, Option<(String, Option<Node>)>),
    type_: Option<Expected>,
    at: At,
) -> Stopping<(Typed, Postponed<S>)> {
    let began = check.checker.rules.counting().began();
    let later = luminus_checker_state::path_index::later(check.checker);
    let asked = match type_ {
        Some(type_) => type_,
        None => {
            let typed = crate::call::checked::unknown_type(check.checker(), at)?;
            check.typing().as_expected(&typed)?
        }
    };
    let stands = in_front.as_ref().and_then(|(_, node)| node.map(at_node));
    let (typed, placeholder, place) = match in_front.filter(|_| reservable(check).is_some()) {
        Some(text) => {
            let expected = place_type(check, asked.type_(), at)?;
            let ([value, _], placeholder, place) =
                reserve_place(check, text, began, (asked.type_(), expected), (at, stands))?;
            // The name stands as the step would have: a part of its own,
            // which the rule that takes it places.
            let name = luminus_rules::Typing::part(check, |check| {
                check.typing().variable(Fresh::NEW, value)
            })?;
            (name, placeholder, Some(place))
        }
        None => {
            check.checker.rules.counting().began_unused(began)?;
            let (placeholder, typed) =
                crate::call::checked::placeholder_at(check.checker, asked, at)?;
            (typed, placeholder, None)
        }
    };
    let statement = check
        .tokens
        .frames
        .last::<crate::in_front::OpenStatement>()
        .map(|open| open.0);
    Ok((
        typed,
        Postponed {
            step,
            placeholder,
            later,
            statement,
            place,
        },
    ))
}

/// The tuple type of a place for a step of the type `first`: `first`,
/// and an unknown type, what the block of the place leaves, of the scope
/// outside the tuple type. O(1) beside the types written.
fn place_type(check: &mut Tokens<'_, '_>, first: Value, at: At) -> Stopping<Expected> {
    let left = crate::call::checked::unknown_type(check.checker(), at)?;
    let left_type = check.typing().value(&left)?;
    check.typing().given_up(left);
    if let Some(left) = check.checker.rules.converting().waits_on(left_type)? {
        luminus_checker_state::checker::unknowns(check.checker)
            .entry_mut(left)
            .role = luminus_checker_state::unknowns::Purpose::Left;
    }
    tuple_type_of(check, &[first, left_type])
}

/// The place kept for a step that waits where code runs: a statement
/// reserved in front of the statement in work (`in_front::reserved_local`),
/// named by `text`, of the tuple type of the step's type `first` and an
/// unknown type, the tokens its block will leave, opened at once into a
/// name for each. The step is taken up there (`place_written`): what it
/// writes in front is the block's, its term the first name, and what the
/// block leaves the second, in scope after the statement as a token the
/// search finds. The answer: the two names, the unknown that stands for
/// the statement's value, and the place. O(1) beside the types written.
fn reserve_place(
    check: &mut Tokens<'_, '_>,
    (text, node): (String, Option<Node>),
    began: luminus_rules::Began,
    (first, expected): (Value, Expected),
    (at, stands): (At, Option<At>),
) -> Stopping<([Local; 2], Unknown, Place)> {
    let (placeholder, typed) = crate::call::checked::placeholder_at(check.checker, expected, at)?;
    luminus_checker_state::checker::unknowns(check.checker)
        .entry_mut(placeholder)
        .role = luminus_checker_state::unknowns::Purpose::Place { of: first };
    let Some((local, reservation)) =
        crate::in_front::reserved_local(check, (text.clone(), node), began, &typed)?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(&[value, rest]) = crate::in_front::opened_names(check, stands, local, 2)?.as_deref()
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    check.tokens.logs.rests.push(rest);
    Ok((
        [value, rest],
        placeholder,
        Place {
            reservation,
            expected,
            node,
            text,
        },
    ))
}

/// Keeps a step of this crate until `on` is solved (`postponed`).
pub(crate) fn postpone(
    check: &mut Tokens<'_, '_>,
    step: TokensStep,
    type_: Option<Expected>,
    on: Unknown,
    at: At,
) -> Stopping<Typed> {
    let in_front = match &step {
        TokensStep::Kept { text, .. } => Some((text.clone(), None)),
        TokensStep::View { .. } | TokensStep::Moves(_) => None,
    };
    let (typed, postponed) = postponed(check, (step, in_front), type_, at)?;
    keep(check, postponed, on, at);
    Ok(typed)
}

/// Keeps a step of this crate on `on`. O(1).
fn keep(check: &mut Tokens<'_, '_>, postponed: Postponed<TokensStep>, on: Unknown, at: At) {
    let place = check.checker.here.place(at);
    let index = check.tokens.keep_step(postponed);
    luminus_checker_state::checker::unknowns(check.checker)
        .wait_walk(on, Waiting::new(Waits::Tokens(index), place));
}

/// The statement in work, where a place may be reserved in front of it
/// for a step of the walk (`in_front::reserved_local`): code runs there,
/// since a part where nothing runs binds nothing in front (`luminus_checker`,
/// `bound_in_front.rs`, `named`), and a sequence stands to take it.
fn reservable(check: &Tokens<'_, '_>) -> Option<luminus_rules::StatementDepth> {
    if check.checker.rules.count_kept().position_here().erased() {
        return None;
    }
    crate::in_front::statement_began(check.tokens)
}

/// The statement in work, where a place may be reserved in front of it
/// for the moves of a request: wherever a move would be bound in front of
/// it as it stands (`address.rs`, `cast_in_front`), a sequence standing to
/// take it and no type around, whose binders stand nowhere in front.
fn reservable_for_moves(check: &Tokens<'_, '_>) -> Option<luminus_rules::StatementDepth> {
    if check.checker.rules.count_kept().position_here().in_type()
        && !crate::in_front::erased_statement_here(check)
    {
        return None;
    }
    crate::in_front::statement_began(check.tokens)
}

/// Keeps the moves of a request until `on` is solved, in the place kept
/// for them in front of the statement in work, which `reservable` gave
/// (`reserve_place`), the token asked first: its two names, the unknown
/// the place's value is, and the event of the log the place stands at.
/// O(1) beside the types written.
// tidy(decides write_in_front): the mark of the moves of a request that waits, taken in front of
// its statement, where they are written once it is answered
fn keep_moves(
    check: &mut Tokens<'_, '_>,
    (statement, first): (luminus_rules::StatementDepth, Option<Value>),
    mut moves: Moves,
    on: Unknown,
    at: At,
) -> Stopping<MovesKept> {
    let first_type = match first {
        Some(first) => first,
        None => {
            let first = crate::call::checked::unknown_type(check.checker(), at)?;
            let first_type = check.typing().value(&first)?;
            check.typing().given_up(first);
            first_type
        }
    };
    let expected = place_type(check, first_type, at)?;
    // The moves stand in front of the statement, as the moves the search
    // writes at once do: their part is marked there.
    let (began, later) = crate::in_front::write_in_front(check, statement, (), |check, ()| {
        let began = check.checker.rules.counting().began();
        (
            began,
            luminus_checker_state::path_index::later(check.checker),
        )
    });
    let mark = later.stands_at();
    let text = format!(
        "the moves of {}",
        luminus_checker_report::written::as_written(check.checker.here.statement(), moves.node)
    );
    let (names, placeholder, place) = reserve_place(
        check,
        (text, None),
        began,
        (first_type, expected),
        (at, Some(at)),
    )?;
    moves.place = Some((placeholder, names[0]));
    let node = moves.node;
    let statement = check
        .tokens
        .frames
        .last::<crate::in_front::OpenStatement>()
        .map(|open| open.0);
    let postponed = Postponed {
        step: TokensStep::Moves(Box::new(moves)),
        placeholder,
        later,
        statement,
        place: Some(Place {
            node: Some(node),
            ..place
        }),
    };
    keep(check, postponed, on, at);
    Ok(MovesKept {
        names,
        until: placeholder,
        mark,
    })
}

/// The moves of a request kept until what it waits on is solved
/// (`keep_moves`): the two names the statement reserved for them opens
/// into, the token and what the moves leave; the unknown their part is;
/// and the event of the log their part stands at.
struct MovesKept {
    names: [luminus_rules::Local; 2],
    until: Unknown,
    mark: Option<u32>,
}

/// What a part walked later will take: of a request that waits
/// (`waiting.rs`), the token it chose, where it chose one, and the type
/// of what it may take, which is that token's, or the request's own where
/// its type waits; of a call whose callee's type is not known yet, no
/// type, whatever its requests may come to (`claim_of_a_call`). Where its
/// moves or its walk stand, the event of the mark of their part; and the
/// unknown they fill, open while the claim holds.
#[derive(Clone)]
pub(crate) struct Claim {
    token: Option<Held>,
    /// None for a call whose callee's type is not known: it may take
    /// what any request may.
    type_: Option<Value>,
    at: Option<u32>,
    until: Unknown,
    /// What the request waits on, whose solution takes it up.
    on: Unknown,
    /// The binders of defaults it waits on after `on`, where it was left
    /// to them (`left_to_a_default`).
    then: Vec<Unknown>,
    /// Whether its moves are reserved in front, so that what its path
    /// leaves holds a name whose type is known only once they are written.
    reserved: bool,
    /// Where it was left to the defaults of its statement
    /// (`left_to_a_default`), how many unknowns were made when it
    /// claimed: its request, made once its call has asked every request,
    /// is the first unknown from there whose moves stand where its moves
    /// do (`request_left_to_defaults`).
    left_from: Option<usize>,
}

impl Claim {
    /// The first of the unknowns the request waits on not solved yet,
    /// `on` then the defaults after it. O(those unknowns).
    fn waits_on(&self, check: &Tokens<'_, '_>) -> Option<Unknown> {
        std::iter::once(self.on)
            .chain(self.then.iter().copied())
            .find(|&on| open(&check.checker.rules, on))
    }
}
