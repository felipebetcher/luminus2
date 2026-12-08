//! What a request is and which candidates answer it: the head of its
//! type and the arguments the search reads by their type, the tokens of
//! the scope by head and by the root of their address, and the comparison
//! of two arguments, by conversion and then by decided equality.
//!
//! The head is keyed as Lean 4 keys its discrimination trees, by the
//! symbol at the head with a local (`.fvar`) and a projection (`.proj`)
//! as keys too, and the candidates of a key are then compared by
//! conversion where Lean asks `isDefEq` (`same_head`).
//!
//! The comparison is VeriFast's and Silicon's: VeriFast compares the
//! arguments of a heap chunk by physical equality, then an SMT query
//! (`assertions.ml`, `definitely_equal`); Silicon by literal equality,
//! then the solver (`ChunkSupporter.scala`, `findChunk`). Both take the
//! first chunk that matches; the search takes the one that answers, and
//! several are LUS4020, so the order of the scope never chooses.
//!
//! Time: O(the candidates times the arguments fixed) comparisons, a
//! decided goal only where conversion does not answer; for a former with
//! an address, only the candidates the address chose compare the rest.

use crate::search::address::OfPieces;
use crate::search::{
    Asked, Bound, Found, Headed, Held, Matched, Spent, Taken, budget, cast_fit, claimed, no_room,
    several, taken,
};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::token_requests::Head;
use luminus_checker_asking::token_requests::{computed, headed, is_open, matching};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_state::waited::{AnswerOrWait, Juncture, Waited};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::ReadsCountKept;
use luminus_rules::{Budget, Value};

/// The tokens of a head in scope, innermost first: those no use on the
/// path to here spent, and those spent with where. `function`, the value
/// of a head that is no former, is what each candidate's converts with.
pub(crate) fn candidates(
    check: &mut Tokens<'_, '_>,
    (head, function): (&Head, Option<Value>),
) -> Stopping<(Vec<Held>, Vec<Spent>)> {
    let tokens = luminus_checker_asking::unify::tokens_here(&mut check.asking(), head)?;
    let tokens = same_head(&mut check.asking(), function, tokens)?;
    sorted(check, tokens)
}

/// The tokens of a head in scope at the roots of the class of an
/// address (`luminus_checker_asking`, `addresses.rs`), innermost first by root: those no use on the
/// path to here spent, and those spent with where.
pub(crate) fn at_class(
    check: &mut Tokens<'_, '_>,
    (head, function): (&Head, Option<Value>),
    address: Value,
) -> Stopping<(Vec<Held>, Vec<Spent>)> {
    let key = luminus_checker_asking::addresses::key(&mut check.asking(), head, Some(address))?;
    let tokens = of_class(&mut check.asking(), key)?
        .into_iter()
        .filter(|token| &token.head == head)
        .collect();
    let tokens = same_head(&mut check.asking(), function, tokens)?;
    sorted(check, tokens)
}

/// The tokens in scope at the roots of the class of a key
/// (`luminus_checker_asking`, `addresses.rs`, The class), innermost first by root: the one reader
/// of the tokens kept by the root of their address, so a name bound in
/// front to an address, as `index` binds one, is read through its
/// equation by whoever asks. O(the links of the class and the tokens of
/// its roots).
// tidy(decides unify_tokens_at): the one reader of the tokens kept by root: those of every root of
// the class
pub(crate) fn of_class(
    check: &mut Asking<'_, '_>,
    key: luminus_checker_asking::addresses::Root,
) -> Stopping<Vec<luminus_checker_asking::unify::Token>> {
    let roots: Vec<luminus_checker_asking::addresses::Root> = match key {
        luminus_checker_asking::addresses::Root::Local(root) => {
            luminus_checker_asking::addresses::class(check, root)?
                .into_iter()
                .map(luminus_checker_asking::addresses::Root::Local)
                .collect()
        }
        other @ (luminus_checker_asking::addresses::Root::PartOfAHead
        | luminus_checker_asking::addresses::Root::Head(_)) => vec![other],
    };
    // A token whose address starts from a part of a loop's head may be at
    // any address: `tokens_at` reads it too, and the search compares it.
    luminus_checker_asking::unify::tokens_at(check, &roots)
}

/// The tokens of one key whose head is the one asked: for a head that is
/// no former, those whose value converts with `function` (`Head`). One
/// conversion of two spines for each.
fn same_head(
    check: &mut Asking<'_, '_>,
    function: Option<Value>,
    tokens: Vec<luminus_checker_asking::unify::Token>,
) -> Stopping<Vec<luminus_checker_asking::unify::Token>> {
    let Some(function) = function else {
        return Ok(tokens);
    };
    let mut kept = Vec::with_capacity(tokens.len());
    for token in tokens {
        let Some(theirs) = headed(check, token.type_)?.and_then(|headed| headed.function) else {
            continue;
        };
        if check.converts_where_it_stands(theirs, function)? {
            kept.push(token);
        }
    }
    Ok(kept)
}

/// Tokens of the scope sorted into those no use on the path to here
/// spent, and those spent with where.
pub(crate) fn sorted(
    check: &mut Tokens<'_, '_>,
    tokens: Vec<luminus_checker_asking::unify::Token>,
) -> Stopping<(Vec<Held>, Vec<Spent>)> {
    let (mut live, mut spent) = (Vec::new(), Vec::new());
    let mut by_path = Vec::new();
    let giving = luminus_checker_state::path_index::giving(check.checker);
    for token in tokens {
        // What a path gives is no candidate while its close runs
        // (`path_index.rs`, `giving`).
        if Some(token.local) == giving {
            continue;
        }
        // A token a request that waits claimed is that request's
        // (`waiting.rs`).
        if claimed(check, token.local, &token.path).is_some() {
            continue;
        }
        // A lambda uses no token of the scope around it: it would capture
        // it (`language/syntax.md`, Lambdas). Its environment reads one
        // (`luminus_checker`, `environment.rs`).
        if check
            .checker
            .rules
            .count_kept()
            .made_outside_lambda(token.local)
            && !crate::in_front::offers(check, token.local, &token.path)
        {
            continue;
        }
        // A local a join point, a label or a loop is handed stands for the
        // one outside, which its body reads no more.
        let origin = check.checker.scope.origin_of(token.local);
        let innermost = check
            .checker
            .scope
            .standing_for(origin)
            .is_none_or(|(_, standing)| standing == token.local);
        if !innermost {
            continue;
        }
        // A field of a record a statement opened is the name the
        // statement gave it, used by that name or by the path.
        if let Some(field) = luminus_checker_asking::unify::named_field(
            &mut check.checker.rules,
            token.local,
            &token.path,
        )? {
            if let Some(place) = luminus_checker_state::path_index::spent_through_field(
                check.checker,
                token.local,
                &token.path,
            )? {
                by_path.push((field, place));
            }
            continue;
        }
        // A record opened into names that its value does not name is
        // read through those names.
        if luminus_checker_asking::unify::read_through_names(
            check.asking().checker,
            token.local,
            &token.path,
        ) {
            continue;
        }
        let held = Held {
            local: token.local,
            path: token.path,
            type_: token.type_,
        };
        match luminus_checker_asking::unify::spent_whole(
            check.asking().checker,
            held.local,
            &held.path,
        )? {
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
            spent.push((live.remove(at), luminus_names::names::Place::of_spot(place)));
        }
    }
    Ok((live, spent))
}

/// The answer of a former with no address: the one candidate each
/// argument of whose type the request fixes is proved the same
/// (`same_argument`), cast to the arguments asked where one is proved
/// so and does not convert; the open ones the token fixes. Several that
/// answer are LUS4020, and none leaves the request missing, with where a
/// token of the former went. O(the candidates times the arguments fixed)
/// comparisons, each a decided goal only where conversion does not
/// answer.
// tidy(waits carried): passes: a move that waits passes up as a deferred request
pub(crate) fn by_arguments(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    live: Vec<Held>,
    spent: &[Spent],
    moves: bool,
) -> Stopping<Found> {
    let (fitting, not_held) = answering(check, node, asked, live)?;
    // A candidate that answers but at a log whose index does not grow from
    // the start the request asks: a log only grows.
    if fitting.is_empty()
        && let Some(not_held) = not_held
    {
        return Err(luminus_checker_asking::log_entries::not_held(
            check.asking().checker,
            at_node(node),
            not_held,
        ));
    }
    // Where the address is open, the candidates that answer are the
    // pieces of one token only where they stand at one address: tokens at
    // two are two answers (`address.rs`, `at_open_address`).
    if let Some(at) = asked.roles.address
        && let [first, rest @ ..] = &fitting[..]
    {
        let address = argument_of(check, first.held.type_, at)?;
        for fit in rest {
            let theirs = argument_of(check, fit.held.type_, at)?;
            if !check.asking().converts_where_it_stands(theirs, address)? {
                return Err(several(
                    check.checker,
                    node,
                    moves,
                    fitting.iter().map(|fit| &fit.held),
                ));
            }
        }
    }
    // A token with a part is taken by part: the pieces that answer but
    // for their part are one token (`address.rs`, `taken`).
    if asked.roles.part.is_some() && !fitting.is_empty() {
        // A piece proved the same by no more than decided equality, or at
        // a log, is cast, a move; several pieces are read by `taken`.
        if !moves
            && fitting
                .iter()
                .any(|fit| !fit.proved.is_empty() || !fit.logged.is_empty())
        {
            return Err(no_room(check.checker, node));
        }
        let mut pieces = Vec::with_capacity(fitting.len());
        for fit in fitting {
            pieces.push(match fit.proved.is_empty() && fit.logged.is_empty() {
                true => fit.held,
                false => cast_fit(check, node, fit, asked)?,
            });
        }
        return Ok(match taken(check, node, asked, None, pieces, moves)? {
            OfPieces::Taken(Taken::Held(held)) => Found::Token(held),
            OfPieces::Taken(Taken::Waits { held, on }) => Found::Deferred { held, on },
            OfPieces::Refuted => Found::Refuted(None),
        });
    }
    match <[Fit; 1]>::try_from(fitting) {
        Ok([fit]) if fit.proved.is_empty() && fit.logged.is_empty() => Ok(Found::Token(fit.held)),
        Ok(_) if !moves => Err(no_room(check.checker, node)),
        Ok([fit]) => Ok(Found::Token(cast_fit(check, node, fit, asked)?)),
        Err(fitting) if fitting.is_empty() => {
            Ok(Found::Missing(spent.first().and_then(|(_, place)| *place)))
        }
        Err(fitting) => Err(several(
            check.checker,
            node,
            moves,
            fitting.iter().map(|fit| &fit.held),
        )),
    }
}

/// A candidate that answers a request: the positions of the arguments
/// proved the same that do not convert, and of those at a log, each with
/// the index it is cast to there, what the request left open there in
/// the place of the entries, and what was taken off.
pub(crate) struct Fit {
    pub(crate) held: Held,
    pub(crate) proved: Vec<usize>,
    pub(crate) logged: Vec<(
        usize,
        Value,
        Value,
        luminus_checker_asking::log_entries::Taken,
    )>,
}

/// A candidate's index at a log, and the start the request asks it to
/// grow from, which it does not hold.
type NotHeld = (Value, Value);

/// The candidates that answer a request, innermost first: those each
/// argument of whose type the request fixes is proved the same, and each
/// it leaves open matches (`matching`); and the first that would answer
/// but at a log whose index does not grow from the start the request
/// asks, with that index and that start.
///
/// Where some candidate converts at every argument fixed, those answer,
/// and one proved the same otherwise, as by a contradiction in scope,
/// names no other, as an address does (`by_address`). So the arguments
/// that do not convert are decided only where no candidate converts:
/// there a decision can change the answer, and elsewhere it would only
/// keep the parts of a loop's head it read (`heads::where_it_stands`),
/// for a candidate that answers nothing.
pub(crate) fn answering(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    live: Vec<Held>,
) -> Stopping<(Vec<Fit>, Option<NotHeld>)> {
    let mut fixed = Vec::with_capacity(asked.arguments.len());
    for &argument in &asked.arguments {
        fixed.push(!is_open(&mut check.asking(), argument)?);
    }
    let mut read = Vec::new();
    'candidates: for held in live {
        let mut logged = Vec::new();
        let mut held_not = None;
        let mut undecided = Vec::new();
        let mut bound = Bound::new();
        // The logs of the former, read only where the request leaves an
        // argument open, which a log may answer.
        let logs = match fixed.iter().all(|fixed| *fixed) {
            true => Vec::new(),
            false => luminus_checker_asking::log_entries::logs_of(&mut check.asking(), held.type_)?,
        };
        for (position, &argument) in asked.arguments.iter().enumerate() {
            // The part chooses no candidate: a token is taken by part.
            if Some(position) == asked.roles.part {
                continue;
            }
            let theirs = argument_of(check, held.type_, position)?;
            if !fixed[position] {
                if let Some(log) = logs.iter().find(|log| log.position == position) {
                    use luminus_checker_asking::log_entries::Answers;
                    match luminus_checker_asking::log_entries::answers(
                        &mut check.asking(),
                        log,
                        (argument, theirs),
                        &mut bound,
                    )? {
                        Answers::Apart => continue 'candidates,
                        Answers::NotHeld(start) => {
                            held_not = Some((theirs, start));
                            continue;
                        }
                        Answers::Found(index, rest, taken) => {
                            logged.push((position, index, rest, taken));
                            continue;
                        }
                        Answers::NoJoin => {}
                    }
                }
                if matching(&mut check.asking(), argument, theirs, &mut bound)? == Matched::No {
                    continue 'candidates;
                }
                continue;
            }
            if !converts_argument(check, theirs, argument)? {
                undecided.push((position, theirs, argument));
            }
        }
        read.push((held, logged, held_not, undecided));
    }
    let converts = read
        .iter()
        .any(|(_, _, held_not, undecided)| held_not.is_none() && undecided.is_empty());
    let mut not_held = None;
    let mut fitting = Vec::new();
    'read: for (held, logged, held_not, undecided) in read {
        if converts && !undecided.is_empty() {
            continue;
        }
        let mut proved = Vec::new();
        for (position, theirs, argument) in undecided {
            // A comparison that waits makes the request wait: whether the
            // candidate answers is not known yet.
            match same_argument(check, node, asked.types[position], theirs, argument, false)? {
                Same::Converts => {}
                Same::Proved(_) => proved.push(position),
                Same::Stopped(spent) => return Err(budget(check.checker, node, spent)),
                Same::Apart | Same::Doubt(_) => continue 'read,
            }
        }
        if let Some(held_not) = held_not {
            not_held.get_or_insert(held_not);
            continue;
        }
        fitting.push(Fit {
            held,
            proved,
            logged,
        });
    }
    // A comparison decided after the door kept a part may convert: those
    // that do answer still.
    if fitting.iter().any(|fit| fit.proved.is_empty()) {
        fitting.retain(|fit| fit.proved.is_empty());
    }
    Ok((fitting, not_held))
}

/// An argument of a token type, by its position.
pub(crate) fn argument_of(
    check: &mut Tokens<'_, '_>,
    type_: Value,
    position: usize,
) -> Stopping<Value> {
    let Some(Headed {
        arguments: Some(arguments),
        ..
    }) = headed(&mut check.asking(), type_)?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    Ok(check
        .checker
        .rules
        .converting()
        .argument_at(arguments, position as u32)?)
}

/// Two arguments compared.
pub(crate) enum Same {
    /// One converts with the other.
    Converts,
    /// Decided equality proves them the same: the proof.
    Proved(Value),
    Apart,
    /// Neither is proved: what the arithmetic found. Where what the
    /// decision read waits on an unknown not solved yet, the answer may
    /// still change, and the comparison waits (`Stop::Waits`).
    Doubt(String),
    /// This budget stopped the decision.
    Stopped(Budget),
}

/// Compares an argument a candidate holds with the one a request fixes,
/// of the type `of`, whatever it is: by conversion, then by decided
/// equality (`language/tokens.md`, The search). Where `apart` asks it, a
/// pair not proved the same is decided apart or left in doubt, as an
/// address is; otherwise it is in doubt. What the decision logs stands
/// nowhere: only its answer is read. The search chooses where it stands,
/// so the two are read there (`heads::where_it_stands`).
pub(crate) fn same_argument(
    check: &mut Tokens<'_, '_>,
    node: Node,
    of: Value,
    theirs: Value,
    asked: Value,
    apart: bool,
) -> Stopping<Same> {
    luminus_checker_asking::heads::where_it_stands(check, |check| {
        compared_same(check, node, of, theirs, asked, (apart, true))
    })
}

/// Whether an argument a candidate holds converts with the one a request
/// fixes, the first step of `same_argument`, read where the search
/// stands.
// tidy(decides converts_with_parts_open): the search asks it inside the door of every candidate
// first, and decides an argument only where none converts (`answering`)
fn converts_argument(check: &mut Tokens<'_, '_>, theirs: Value, asked: Value) -> Stopping<bool> {
    luminus_checker_asking::heads::where_it_stands(check, |check| {
        check.asking().converts_with_parts_open(theirs, asked)
    })
}

/// `same_argument`, with no part of a loop's head kept: where paths meet,
/// a part that differs opens, and where the search stands the door
/// around it keeps what it rested on (`same_argument`).
// tidy(decides converts_with_parts_open): a head's decision (`same_part`); the search asks it
// inside the door (`same_argument`)
fn compared_same(
    check: &mut Tokens<'_, '_>,
    node: Node,
    of: Value,
    theirs: Value,
    asked: Value,
    (apart, in_front): (bool, bool),
) -> Stopping<Same> {
    if check.asking().converts_with_parts_open(theirs, asked)? {
        return Ok(Same::Converts);
    }
    // The search's proof that the two are the same, and the move that
    // casts along it, stand in front of the statement, so an argument
    // that names a binder its call gives last, bound after the statement
    // begins, has no proof there: refused here, where it is asked, and
    // not answered as not proved.
    if in_front && crate::call::names_given_last(&mut check.asking(), asked)? {
        return Err(crate::search::errors::no_room(check.checker, node));
    }
    // Two closed values that compute to a form, as two literals, are
    // values: conversion has told them apart, and no hypothesis, nor a
    // contradiction of the scope, makes them one. A stuck call may be
    // equal to another by a hypothesis, and is decided.
    if computed(&mut check.asking(), theirs)? && computed(&mut check.asking(), asked)? {
        return Ok(Same::Apart);
    }
    luminus_rules::Typing::aside(check, |check| {
        decided(check, node, of, theirs, asked, apart)
    })
}

/// Whether two parts where paths meet are one, as every meeting compares
/// them (`language/syntax.md`, Where paths meet, Parts that differ): by
/// conversion, then by decided equality in the scope where the walk
/// stands. A decision a budget stopped is that budget's error, so no
/// part opens because a limit ran out.
pub fn same_part(
    check: &mut Tokens<'_, '_>,
    node: Node,
    of: Value,
    one: Value,
    other: Value,
) -> Stopping<bool> {
    // A part is kept only where it is proved the same on every path
    // (`language/syntax.md`, Where paths meet, Parts that differ): one
    // whose decision waits on an unknown is not, and opens.
    match Waited::answered_at(
        compared_same(check, node, of, one, other, (false, false)),
        Juncture::PathsMeet,
    )? {
        Some(Same::Converts | Same::Proved(_)) => Ok(true),
        Some(Same::Apart | Same::Doubt(_)) | None => Ok(false),
        Some(Same::Stopped(spent)) => Err(budget(check.checker, node, spent)),
    }
}

/// Two arguments that do not convert, compared by decided equality.
fn decided(
    check: &mut Tokens<'_, '_>,
    node: Node,
    of: Value,
    theirs: Value,
    asked: Value,
    apart: bool,
) -> Stopping<Same> {
    let Some(goal) = luminus_checker_asking::library::equation_goal(
        &mut check.asking(),
        luminus_checker_state::checker::node(node),
        [of, theirs, asked],
    )?
    else {
        return Ok(Same::Doubt(
            "the two are not of one type, and no equation of them can be stated".to_string(),
        ));
    };
    let (why, waited) = match Waited::keeping(prove(check, node, goal))? {
        AnswerOrWait::Answer(Proved::Yes(proof)) => return Ok(Same::Proved(proof)),
        AnswerOrWait::Answer(Proved::Stopped(budget)) => return Ok(Same::Stopped(budget)),
        AnswerOrWait::Answer(Proved::No(why)) => (why, None),
        // Asked whether they are apart, one not proved the same is asked
        // that next: proved apart, the wait does not matter.
        AnswerOrWait::Waits(on) if apart => (String::new(), Some(on)),
        AnswerOrWait::Waits(on) => return Err(luminus_checker_state::checker::waits(on)),
    };
    if !apart {
        return Ok(Same::Doubt(why));
    }
    let Some(not) =
        luminus_checker_asking::library::offered_applied(&mut check.asking(), Role::Not, &[goal])?
    else {
        return Ok(Same::Doubt(why));
    };
    match (prove(check, node, not)?, waited) {
        (Proved::Yes(_), _) => Ok(Same::Apart),
        (Proved::Stopped(budget), _) => Ok(Same::Stopped(budget)),
        (Proved::No(_), Some(on)) => Err(luminus_checker_state::checker::waits(on)),
        (Proved::No(_), None) => Ok(Same::Doubt(why)),
    }
}

/// A goal decided where the search stands.
pub(crate) enum Proved {
    Yes(Value),
    No(String),
    Stopped(Budget),
}

/// Decides a goal quietly, from the hypotheses where the search stands:
/// its proof, or what was found against it. Where what it read waits on
/// an unknown not solved yet, it waits on it (`Stop::Waits`).
// tidy(decides quietly): what the search for tokens asks where it stands
pub(crate) fn prove(check: &mut Tokens<'_, '_>, node: Node, goal: Value) -> Stopping<Proved> {
    use luminus_checker_goals::answer::Quietly;
    let values = |check: &mut Searching<'_, '_>,
                  refutation: luminus_checker_goals::answer::Refutation| {
        refutation.values(check.checker)
    };
    Ok(
        match luminus_checker_search::driver::quietly(
            &mut check.searching(),
            goal,
            Some(at_node(node)),
            None,
            values,
        )? {
            Quietly::Proved(proof) => Proved::Yes(proof),
            Quietly::Stopped(budget) => Proved::Stopped(budget),
            Quietly::Refuted(values) => Proved::No(values),
            Quietly::NoAnswer => Proved::No(String::new()),
        },
    )
}
